import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ClassicalPoints
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam Polynomial
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : Coef J} {G : Main.Ground Δ c} {R R' : Type} [CommRing R] [CommRing R'] {g : G.fam.TT →+* R}
  {w : RamanujanSelberg.Pl G.D.K} {Q Q' : R[X]}

theorem EulerAt.map (h : EulerAt G.fam g w Q) (f : R →+* R') : EulerAt G.fam (f.comp g) w (Q.map f) :=
  let ⟨h, P, n, e, k⟩ := h; ⟨h, P, n, by rw [← Polynomial.map_map, e, Polynomial.map_smul]; rfl, k⟩

variable (hF : Main.FamilyTheorems)
include hF

variable (G) in
theorem seed_origin : G.fam.χ0.IsOrigin := (((hF.f10_1 J G.D G.A c G.φ0 G.seed).2 _ G.fam.can).2 G.fam).1

end ArtinSoluble.L.Multivectors.Germ
