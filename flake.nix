{
  description = "cubicaltt: Experimental implementation of a cubical type theory";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b1b875982b17dabde9b4a37f3e229e74913e6db3";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        hlib = pkgs.haskell.lib.compose;
        hpkgs = pkgs.haskell.packages.ghc94;
        pkg = hlib.doJailbreak (hpkgs.callCabal2nix "cubicaltt" ./. { bnfc = hpkgs.BNFC; });
      in
      {
        packages.default = pkg;
        devShells.default = hpkgs.shellFor {
          packages = _: [ pkg ];
          nativeBuildInputs = [ hpkgs.cabal-install ];
        };
      }
    );
}
