import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.OpenStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fin_main_atEveryPrime : AuxiliaryFinalStatementAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG c hc B hB
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  let S : Subgroup H0 :=
    { carrier := {σ | ConjCyc c (ρ σ c)}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, MulAut.one_apply]
        exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_refl₂ c
      mul_mem' := fun {σ τ} hσ hτ => by
        simp only [Set.mem_ofPred_eq, map_mul, MulAut.mul_apply] at hσ hτ ⊢
        exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_trans hσ (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_action p hA σ hτ)
      inv_mem' := fun {σ} hσ => by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        have h := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_action p hA σ⁻¹ hσ
        rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.action_inv_apply_apply₂ p σ] at h
        exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_symm₂ h }
  have hSK : ∀ σ : H0, σ ∈ S ↔ ρ σ c ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.procyclicConjugateUnion c := fun σ =>
    AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_iff_mem_procyclicConjugateUnion (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.maxCyc_action p hA σ hc)
  have hcont : Continuous fun σ : H0 => ρ σ c := hA.comp (continuous_id.prodMk continuous_const)
  have hScl : IsClosed (S : Set H0) := by
    have : (S : Set H0) = (fun σ : H0 => ρ σ c) ⁻¹' AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.procyclicConjugateUnion c := by
      ext σ
      exact hSK σ
    rw [this]
    exact (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.isClosed_procyclicConjugateUnion c).preimage hcont
  let Q : ℕ → Prop := fun k =>
    ∃ τ : Fin k → H0, ∀ i j, i ≠ j → ¬ ConjCyc (ρ (τ i) c) (ρ (τ j) c)
  have hQ0 : Q 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  obtain ⟨τ, hτ⟩ : Q (Nat.findGreatest Q B) := Nat.findGreatest_spec (Nat.zero_le B) hQ0
  have hcov : ∀ σ : H0, ∃ i, ConjCyc (ρ (τ i) c) (ρ σ c) := by
    intro σ
    by_contra hno
    push Not at hno
    have hQ1 : Q (Nat.findGreatest Q B + 1) := by
      refine ⟨Fin.cons σ τ, ?_⟩
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h => hno j' (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_symm₂ h)
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hno i'
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hτ i' j' (fun h => hij (by rw [h]))
    have hle : Nat.findGreatest Q B + 1 ≤ B := by
      obtain ⟨τ', hτ'⟩ := hQ1
      exact hB _ τ' hτ'
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hQ1
  have hsurj : Function.Surjective
      (fun i : Fin (Nat.findGreatest Q B) => (QuotientGroup.mk (τ i) : H0 ⧸ S)) := by
    intro q
    refine QuotientGroup.induction_on q fun σ => ?_
    obtain ⟨i, hi⟩ := hcov σ
    refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    show ConjCyc c (ρ ((τ i)⁻¹ * σ) c)
    have h := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conjCyc_action p hA (τ i)⁻¹ hi
    rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.action_inv_apply_apply₂ p] at h
    rw [map_mul, MulAut.mul_apply]
    exact h
  have : Finite (H0 ⧸ S) := Finite.of_surjective _ hsurj
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hSo : IsOpen (S : Set H0) := S.isOpen_of_isClosed_of_finiteIndex hScl
  refine ⟨S.map H0.subtype, ?_, Subgroup.map_subtype_le S, ?_⟩
  · rw [Subgroup.coe_map]
    show IsOpen (Subtype.val '' (S : Set H0))
    exact hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hSo
  · intro σ hσ
    exact (Subgroup.mem_map_iff_mem H0.subtype_injective (x := σ)).mp hσ

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
