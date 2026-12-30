import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealPrincipalSeries.Membership

open Matrix MeasureTheory
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace

theorem rk_field {n : ℕ} (hlcR : St_lcR) (hext : St_ext) (hrk : OrthogonalReproducingKernel₂) (c : ℕ → ℕ × ℂ)
    (ν : Measure (GL (Fin n) ℝ)) (hν : IsHaarProbabilityOn (OO n) ν) (Ψ : Mx n ℝ → ℂ) (hΨ : Ψ ∈ PolynomialGaussianFunctions n) :
    ∃ f ∈ PolynomialPrincipalSeries hext n c, CompactMeanIsBorelSum (fun i => realQuasiCharacter₂ (c i)) ν Ψ f := by
  obtain ⟨P0, hP0⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 hΨ
  obtain ⟨W, hW, hB⟩ := poly_left P0
  obtain ⟨d, hd⟩ := deg_bound W
  obtain ⟨Q, hQs, hQ⟩ := hrk n d (fun i => (c i).1) ν hν
  obtain ⟨f, hfV, hfo⟩ := (hext n c).2.2.2 Q hQs
  refine ⟨f, ⟨hfV, Q, hfo⟩, ?_⟩
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool)) := ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (Fintype.card (Fin n → Bool)) → Fin n → ℝˣ,
      ∀ r i, ((t r i : ℝˣ) : ℝ) = if e r i then -1 else 1 :=
    ⟨fun r i => if e r i then -1 else 1, fun r i => by split_ifs with h <;> simp [h]⟩
  have htn : ∀ r i, ‖((t r i : ℝˣ) : ℝ)‖ = 1 := fun r i => by rw [ht]; split_ifs <;> simp
  refine ⟨Fintype.card (Fin n → Bool), fun _ => 1, t, 1, Fintype.card_pos, one_ne_zero,
    fun r => ⟨uni_one, htn r⟩, fun x => ?_⟩
  obtain ⟨B, hBW, eB⟩ := hB x
  have hint : ∀ᵐ κ ∂ν, f κ * Ψ (x * κ.val) = evM Q κ.val * evM B κ.val * (ga (of.symm x : Mx n ℝ) : ℂ) := by
    filter_upwards [hν.ae] with κ hκ
    have hκ' : transposeInverse₃ κ = κ := (hlcR.1 n κ).mp hκ
    rw [hfo κ hκ', show Ψ (x * κ.val) = ev P0 (of.symm (x * of κ.val)) * (ga (of.symm (x * κ.val) : Mx n ℝ) : ℂ)
      from hP0 _, eB κ.val, ga_mul_orthogonal_right hκ' x]
    exact (mul_assoc _ _ _).symm
  rw [integral_congr_ae hint, integral_mul_const, hQ B (hd B hBW), one_mul, Finset.sum_mul]
  refine (Fintype.sum_equiv e _ _ (fun r => ?_)).symm
  dsimp only
  have hprod : (∏ i : Fin n, realQuasiCharacter₂ (c i) (t r i)) = ∏ i : Fin n, (if e r i then -1 else 1 : ℂ) ^ (c i).1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [chi1_eq_pow_of_norm_eq_one _ (htn r i), ht]
    split_ifs <;> simp
  have hdg : transposeInverse₃ (dg (t r)) = dg (t r) := tinv_dg_eq_dg_of_norm_eq_one _ (htn r)
  have hdiag : (dg (t r)).val = diagonal fun i => if e r i then -1 else 1 := by
    show diagonal _ = _
    congr 1
    funext i
    exact ht r i
  rw [hprod, one_mul, show Ψ (x * (dg (t r)).val) = ev P0 (of.symm (x * of (dg (t r)).val)) *
    (ga (of.symm (x * (dg (t r)).val) : Mx n ℝ) : ℂ) from hP0 _, ga_mul_orthogonal_right hdg, mul_assoc]
  congr 2
  rw [← hdiag]
  exact eB _

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.St_r2 → St_lcR → St_ext → OrthogonalReproducingKernel₂ → OrthogonalPolynomialVectorsSpan := by
  intro _ hwl hr1 hr2 hlcR hext hrk n c hBd
  have hQ : Submodule.span ℂ (OrthogonalPolynomialVectors n c) = PolynomialPrincipalSeries hext n c := Submodule.span_eq (PolynomialPrincipalSeries hext n c)
  refine ⟨congrArg SetLike.coe hQ, ?_⟩
  rw [hQ]
  exact { isModerateCharacterFamily₂ := (hext n c).1 hBd
          ind := fun f hf => ind_field hwl hr1 hr2 hlcR hext c f hf
          mem := fun Ψ hΨ F hF hsp => mem_field hwl hr2 hlcR hext c Ψ hΨ F hF hsp
          rk := fun ν hν Ψ hΨ => rk_field hlcR hext hrk c ν hν Ψ hΨ }

end GeneralLinearForms.GodementJacquet.RealPrincipalSeriesVectors
