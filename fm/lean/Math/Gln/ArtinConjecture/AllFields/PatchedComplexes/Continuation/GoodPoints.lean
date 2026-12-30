import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ColonsAlongFlatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : EisensteinContinuation₃.Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem isGoodPt_seed (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (s : σ.Seed) (e : ℕ → Bool) : Pa.IsGoodPt a.z e (.id _) (s.φ.comp a.y) := by
  refine a.isGoodPt H e s.φ (EisensteinContinuation₃.Spot.Seed.good H.partI s) ?_
  have := IsLocalHom.of_surjective s.ρ s.onto
  rw [Ideal.comap_comap, show s.ψ.comp σ.π = s.ρ.comp s.φ from RingHom.ext fun b => (s.comm b).symm, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap s.ρ]

end ArtinAllFieldsProofs.ColonsAlongFlatMaps
