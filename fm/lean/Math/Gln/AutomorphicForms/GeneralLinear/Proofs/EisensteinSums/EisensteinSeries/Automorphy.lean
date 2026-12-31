import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Classes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinAutomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.BigCellClasses (out_eq)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

def rm (γ₀ : GL (Fin (i + l)) k) : RationalParabolicCosets k i l → RationalParabolicCosets k i l := Quotient.map (· * γ₀) fun x y h => by
  have h' : QuotientGroup.rightRel (RationalParabolicSubgroup k i l) x y := h
  show QuotientGroup.rightRel (RationalParabolicSubgroup k i l) _ _
  rw [QuotientGroup.rightRel_apply] at h' ⊢
  have : y * γ₀ * (x * γ₀)⁻¹ = y * x⁻¹ := by group
  rw [this]; exact h'
theorem rightMul_rightMul_cancel (γ₀ γ₁ : GL (Fin (i + l)) k) (h : γ₀ * γ₁ = 1) (x : RationalParabolicCosets k i l) : rm γ₁ (rm γ₀ x) = x := by
  induction x using Quotient.inductionOn with
  | h a =>
    show Quotient.mk _ (a * γ₀ * γ₁) = Quotient.mk _ a
    rw [mul_assoc, h, mul_one]
def rmE (γ₀ : GL (Fin (i + l)) k) : RationalParabolicCosets k i l ≃ RationalParabolicCosets k i l := ⟨rm γ₀, rm γ₀⁻¹, rightMul_rightMul_cancel γ₀ γ₀⁻¹ (mul_inv_cancel _), rightMul_rightMul_cancel γ₀⁻¹ γ₀ (inv_mul_cancel _)⟩
theorem exists_parabolic_out_rightMul (γ₀ : GL (Fin (i + l)) k) (x : RationalParabolicCosets k i l) : ∃ q ∈ RationalParabolicSubgroup k i l, (rm γ₀ x).out = q * (x.out * γ₀) := by
  have : rm γ₀ x = Quotient.mk _ (x.out * γ₀) := by
    nth_rewrite 1 [← Quotient.out_eq x]; rfl
  rw [this]; exact out_eq _

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → GodementJacquet.St_ht → EisensteinSumAutomorphic := by
  intro _ hcos _ _ _ ht k _ _ i l f U r' cf hQ sU bU
  have H := ht k (i + l)
  have h1 : ∀ g : G k (i + l), 0 ≤ hh g := fun g => zero_le_one.trans (H.one g).1
  have U0 : ∀ γ, 0 ≤ U γ := fun γ => by
    have a1 := (norm_nonneg _).trans (bU γ 1)
    have a2 : 0 < hh (1 : G k (i + l)) ^ r' := pow_pos (lt_of_lt_of_le one_pos (H.one 1).1) r'
    exact nonneg_of_mul_nonneg_left a1 a2
  have sm : ∀ g, Summable fun γ : RationalParabolicCosets k i l => f (rat γ.out * g) := fun g => Summable.of_norm_bounded (sU.mul_right _) fun γ => bU γ g
  refine ⟨?_, fun g => ?_, fun γ₀ g _ => ?_, fun v a hs => ⟨hs.1, fun κ hκ g => ?_, fun ϖ hϖ j hj g => ?_⟩, fun M hM y g hy => ?_, fun t w hw g => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro h₀
    have ho : IsOpen {h : G k (i + l) | hh h < hh h₀ + 1} := isOpen_lt H.cont continuous_const
    refine (continuousOn_tsum (u := fun γ => U γ * (hh h₀ + 1) ^ r') (fun γ => (cf.comp (continuous_const.mul continuous_id)).continuousOn) (sU.mul_right _) ?_).continuousAt (ho.mem_nhds (by simp))
    intro γ h hh'
    exact (bU γ h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h1 h) (le_of_lt hh') r') (U0 γ))
  · unfold eis
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (sm g).norm).trans ((sm g).norm.tsum_le_tsum (fun γ => bU γ g) (sU.mul_right _))
  · unfold eis
    rw [← (rmE γ₀).tsum_eq fun γ : RationalParabolicCosets k i l => f (rat γ.out * g)]
    refine tsum_congr fun γ => ?_
    obtain ⟨q, hq, e⟩ := exists_parabolic_out_rightMul γ₀ γ
    show _ = f (rat (rm γ₀ γ).out * g)
    rw [e, map_mul, map_mul, mul_assoc, hQ q hq, mul_assoc]
  · unfold eis
    refine tsum_congr fun γ => ?_
    rw [← mul_assoc]; exact hs.2.1 κ hκ _
  · obtain ⟨Uc, _, hbij⟩ := hcos k v (i + l) j ϖ hϖ hj
    have fin : (MulAction.orbit (KO v (i + l)) ((blockScalarDiagonal j ϖ : GL (Fin (i + l)) _) : _ ⧸ KO v (i + l))).Finite := by
      rw [← hbij.image_eq]
      refine Set.Finite.image _ ?_
      refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_univ (α := Finset (Fin (i + l)))) fun I _ => ((Uc I).finite_toSet.image fun u => (I, u))) ?_
      rintro ⟨I, u⟩ hx
      exact Set.mem_biUnion (Set.mem_univ I) ⟨u, hx.2, rfl⟩
    unfold hecke
    rw [finsum_mem_eq_finite_toFinset_sum _ fin]
    unfold eis
    rw [← Summable.tsum_finsetSum fun h _ => sm _, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    have := hs.2.2 ϖ hϖ j hj (rat γ.out * g)
    unfold hecke at this
    rw [finsum_mem_eq_finite_toFinset_sum _ fin] at this
    rw [← this]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc]
  · unfold eis
    refine tsum_congr fun γ => ?_
    rw [← mul_assoc]; exact hM y _ hy
  · unfold eis
    rw [← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [← mul_assoc, ← GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, mul_assoc, hw]

end GeneralLinearForms.Proofs₂.EisensteinAutomorphy
