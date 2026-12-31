import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.ContinuousStatement
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem WF_norm (Q : ℕ) (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring X.k om Q) : ‖x‖ ≤ 1 := by
  unfold TeichmullerWittSubring at hx
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨z, _, rfl⟩ | ⟨y, _, rfl⟩
    · rw [PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one z
    · exact TeichmullerPowerSums.norm_teichmuller_le_one₄ om y
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem eq_zero_of_forall_prime_pow_dvd₃ (hW : KummerReductionSourceData.WRing X om W0) (x : W0) (hx : ∀ κ : ℕ, (p : W0) ^ κ ∣ x) : x = 0 := by
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by push_cast; rfl
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hn : ∀ κ : ℕ, ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ κ := by
    intro κ
    obtain ⟨y, hy⟩ := hx κ
    have hy1 : ‖(y : PadicAlgCl p)‖ ≤ 1 := WF_norm (qq X) _ (hW.1 y.2)
    rw [hy]
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hy1
  have h0 : ‖(x : PadicAlgCl p)‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) hn
  have : (x : PadicAlgCl p) = 0 := norm_le_zero_iff.mp h0
  exact Subtype.ext this

theorem prime_pow_dvd_of_mk_eq_zero (κ : ℕ) (x : W0) (hx : Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) x = 0) :
    (p : W0) ^ κ ∣ x :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

theorem exists_level_ne_smul_of_not_scalar (hW : KummerReductionSourceData.WRing X om W0) (Mv : Model W0 (p : W0) (SiV X))
    (e g : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (he : ∀ κ, e κ * e κ = e κ)
    (b : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (e κ)))
    (M : Matrix.GeneralLinearGroup (Fin 2) W0)
    (hM : ∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Mv κ (e κ) (g κ) (e κ)) =
      (M : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk _))
    (hns : ¬ IsScal M) : ∃ κ, ∀ r : PowerQuotientRing W0 (p : W0) κ, g κ ≠ r • e κ := by
  by_contra hc
  push Not at hc
  apply hns
  have hsc : ∀ κ, ∃ r : PowerQuotientRing W0 (p : W0) κ,
      (M : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk _) = Matrix.scalar (Fin 2) r := by
    intro κ
    obtain ⟨r, hr⟩ := hc κ
    refine ⟨r, ?_⟩
    rw [← hM κ]
    have : IdempotentCornerMaps.cornerMap Mv κ (e κ) (g κ) (e κ) = r • LinearMap.id := by
      ext ⟨x, y, rfl⟩
      simp only [IdempotentCornerMaps.cornerMap, hr, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.codRestrict_apply, Module.End.mul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, SetLike.val_smul]
      have hee : ∀ z, e κ (e κ z) = e κ z := fun z => by rw [← Module.End.mul_apply, he]
      simp only [← Module.End.mul_apply, he]
      simp only [map_smul, hee, SetLike.val_smul]
    rw [this, map_smul, LinearMap.toMatrix_id, Matrix.smul_one_eq_diagonal]
    rfl
  have h01 : ∀ i j : Fin 2, i ≠ j → (M : Matrix (Fin 2) (Fin 2) W0) i j = 0 := by
    intro i j hij
    refine eq_zero_of_forall_prime_pow_dvd₃ hW _ (fun κ => prime_pow_dvd_of_mk_eq_zero κ _ ?_)
    obtain ⟨r, hr⟩ := hsc κ
    have := congrFun (congrFun hr i) j
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij] using this
  have hd : (M : Matrix (Fin 2) (Fin 2) W0) 0 0 = (M : Matrix (Fin 2) (Fin 2) W0) 1 1 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_prime_pow_dvd₃ hW _ (fun κ => prime_pow_dvd_of_mk_eq_zero κ _ ?_)
    obtain ⟨r, hr⟩ := hsc κ
    have h0 := congrFun (congrFun hr 0) 0
    have h1 := congrFun (congrFun hr 1) 1
    simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h0 h1
    rw [map_sub, h0, h1, sub_self]
  refine ⟨(M : Matrix (Fin 2) (Fin 2) W0) 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simpa using h01 0 1 (by decide)
  · simpa using h01 1 0 (by decide)
  · simpa using hd.symm

end

end Hzk
end G
end PadicSections
