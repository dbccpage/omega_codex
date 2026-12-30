import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.MappingConeRank
open CategoryTheory

theorem rankAt_cone_deg {R : Type} [CommRing R] {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (f : Y ⟶ Y') (u : R) (k m : ℕ) (n : ℤ) {a b : ℕ}
    (h : ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ k • 𝟙 Y) (n + 1) a) (h' : ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ m • 𝟙 Y') n b) :
    ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ (m + k) • 𝟙 (CochainComplex.mappingCone f)) n (a + b) := by
  obtain ⟨g, s⟩ : ∃ g : CochainComplex.mappingCone f ⟶ Y⟦(1 : ℤ)⟧, ArtinAllFields.CyclicPatchedModules.IsSplit (CochainComplex.mappingCone.inr f) g :=
    ⟨_, (CochainComplex.mappingCone.triangleRotateShortComplex f).zero, fun n =>
      let s := CochainComplex.mappingCone.triangleRotateShortComplexSplitting f n; ⟨s.r, s.s, s.f_r, s.s_g, s.id⟩⟩
  replace h : ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ k • 𝟙 (Y⟦(1 : ℤ)⟧)) n a :=
    ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff.2 ((ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff.1 h).imp fun _ h => ⟨h.1, ((ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.shift 1).2 h.2).of_eq (by simp)⟩)
  exact ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (ArtinAllFields.OperatorCalculus.RieszCalculus.ghost (x := .id R) (i := n) (r := a) (r' := b) (α := u ^ k • 𝟙 _) (β := u ^ m • 𝟙 _)
    (ArtinAllFields.CyclicPatchedModules.Compression₂.weakKer s) (by simpa using h.precomp g) (by simpa using h'.postcomp (CochainComplex.mappingCone.inr f))) (by simp; module)

end ArtinAllFieldsProofs.MappingConeRank
