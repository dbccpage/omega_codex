import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.WeilElementLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem satakeCongruenceOfAutomorphy_holds : SatakeCongruenceOfAutomorphy := by
  classical
  intro _ p _ C k _ _ w ι P W hP hW σ₀ σ φ hφ t h0 h0W hσ hσW ht
  have hne : φ ≠ 0 := RamanujanSelberg.IsCuspForm.ne hφ
  have hS : ∀ v : RamanujanSelberg.Pl k, v ∉ W.Tower₅.S → v ≠ P.w₁ ∧ v ≠ UnitaryLift.cP P.w₁ := by
    intro v hv
    have h1 : v ∉ W.Tower₅.Sd := fun h => hv (Finset.mem_union_left _ h)
    rw [hW.sd, Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    exact h1
  have hconj : ∀ v : RamanujanSelberg.Pl k, UnitaryTraceFormula.IsConjugatePlace v (UnitaryLift.cP v) := by
    intro v x y hy
    have hyx : (NumberField.IsCMField.ringOfIntegersComplexConj k).toRingEquiv.toRingHom y = x := by
      apply NumberField.RingOfIntegers.coe_injective
      simp [hy]
    show x ∈ v.asIdeal ↔ (NumberField.IsCMField.ringOfIntegersComplexConj k).toRingEquiv.toRingHom y ∈ v.asIdeal
    rw [hyx]
  refine ⟨fun v hv hspl hp a ha i => ?_, fun v hv hg a ha f' hq i hi0 hiN => ?_⟩
  · obtain ⟨h1, h2⟩ := hS v hv
    have hc : UnitaryLift.cP v ≠ v := hspl _ (hconj v)
    have hat : a = AutomorphicTensorProduct.sat (σ v) :=
      (ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hne ha (ht v hv).1).trans ((ht v hv).2 hc)
    subst hat
    have hA := (hσ v hc h1 h2).2 hp i
    have hB := h0 v hc hp i
    have e : (AutomorphicTensorProduct.sat (σ v)).esymm i - (triv C.b v).esymm i =
        ((AutomorphicTensorProduct.sat (σ v)).esymm i - (AutomorphicTensorProduct.sat (σ₀ v)).esymm i) +
          ((AutomorphicTensorProduct.sat (σ₀ v)).esymm i - (trivialSatakeParameters C.b v).esymm i) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [e, map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hA hB)
  · have hW0 : v ∈ P.W₀ := (hP.W₀ v).2 hg
    have hc : UnitaryLift.cP v ≠ v := (hP.pw v (hP.W₀p v hW0).1).1
    have hat : a = AutomorphicTensorProduct.sat (σ v) :=
      (ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hne ha (ht v hv).1).trans ((ht v hv).2 hc)
    subst hat
    have hA := h0W v hW0 f' hq i hi0 hiN
    have hB := hσW v hW0 f' hq i hiN.le
    have h := ArtinGaloisProofs.B3low.norm_eq_one_of hA hB
    rw [map_sub, mul_sub, add_sub_cancel] at h
    exact h

end ArtinAllFieldsProofs.EligibleFormCount.Count
