import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.Discs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.AnalyticSum
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LimitMatrix

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem norm_det_le_one_of_entries_le_one₃ {q : ℕ} [Fact q.Prime] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ_[q])
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let N : Matrix (Fin n) (Fin n) (PadicComplexInt q) :=
    fun i j => ⟨M i j, (PadicSections.K.padicComplexInt_mem_iff_norm_le q _).2 (hM i j)⟩
  have hN : M = (PadicComplexInt q).subtype.mapMatrix N := by ext i j; rfl
  rw [hN, ← RingHom.map_det]
  exact (PadicSections.K.padicComplexInt_mem_iff_norm_le q _).1 N.det.2

theorem norm_sum_le_one_padicComplex {q : ℕ} [Fact q.Prime] {n : ℕ} (f : Fin n → ℂ_[q])
    (hf : ∀ i, ‖f i‖ ≤ 1) : ‖∑ i, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hf i

theorem norm_sum_lt_one_padicComplex {q : ℕ} [Fact q.Prime] {n : ℕ} (f : Fin n → ℂ_[q])
    (hf : ∀ i, ‖f i‖ < 1) : ‖∑ i, f i‖ < 1 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ f
    exact lt_of_le_of_lt hi (hf i)

theorem norm_prime_mul_padicInt_lt_one {q : ℕ} [Fact q.Prime] (y : ℤ_[q]) :
    ‖PadicIntToPadicComplex₇ ((q : ℤ_[q]) * y)‖ < 1 := by
  rw [PadicSections.K.norm_padicInt_toPadicComplex₂, norm_mul, PadicInt.norm_p]
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have h1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  calc (q : ℝ)⁻¹ * ‖y‖ ≤ (q : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one y) (by positivity)
    _ < 1 := by rw [mul_one]; exact h1

theorem norm_adjugate_transpose_le_one {q : ℕ} [Fact q.Prime] {h : ℕ} (Pe : Matrix (Fin h) (Fin h) ℂ_[q])
    (hP1 : ∀ i j, ‖Pe i j‖ ≤ 1) (j k : Fin h) : ‖adjugate Peᵀ j k‖ ≤ 1 := by
  rw [adjugate_apply]
  refine norm_det_le_one_of_entries_le_one₃ _ fun a b => ?_
  by_cases hab : a = k
  · subst hab
    rw [updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  · rw [updateRow_ne hab, transpose_apply]; exact hP1 b a

theorem exists_norm_sum_mulVec_mul_eq_one_of_modEq {q : ℕ} [Fact q.Prime] {h : ℕ} (Pe : Matrix (Fin h) (Fin h) ℂ_[q])
    (hP1 : ∀ i j, ‖Pe i j‖ ≤ 1) (hPd : ‖Pe.det‖ = 1) (c : Fin h → ℂ_[q])
    (hc1 : ∀ j, ‖c j‖ ≤ 1) (hc : ∃ j, ‖c j‖ = 1) :
    ∃ e1 : Fin h → ℤ_[q], (∃ j, ∀ y : ℤ_[q], e1 j ≠ (q : ℤ_[q]) * y) ∧
      ∀ e : Fin h → ℤ_[q], (∀ j, ∃ y : ℤ_[q], e j - e1 j = (q : ℤ_[q]) * y) →
        ‖∑ j, (Pe *ᵥ PadicIntVectorToPadicComplex e) j * c j‖ = 1 := by
  set w : Fin h → ℂ_[q] := Peᵀ *ᵥ c with hw
  have hw1 : ∀ k, ‖w k‖ ≤ 1 := fun k => by
    simp only [hw, mulVec, dotProduct, transpose_apply]
    refine norm_sum_le_one_padicComplex _ fun j => ?_
    rw [norm_mul]; exact mul_le_one₀ (hP1 j k) (norm_nonneg _) (hc1 j)
  have hex : ∃ k, ‖w k‖ = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ k, ‖w k‖ < 1 := fun k => lt_of_le_of_ne (hw1 k) (hne k)
    obtain ⟨j, hj⟩ := hc
    have hadj : adjugate Peᵀ *ᵥ w = Peᵀ.det • c := by
      rw [hw, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hcj := congrFun hadj j
    rw [Pi.smul_apply, smul_eq_mul, det_transpose] at hcj
    have hlt2 : ‖(adjugate Peᵀ *ᵥ w) j‖ < 1 := by
      simp only [mulVec, dotProduct]
      refine norm_sum_lt_one_padicComplex _ fun k => ?_
      rw [norm_mul]
      calc _ ≤ 1 * ‖w k‖ :=
            mul_le_mul_of_nonneg_right (norm_adjugate_transpose_le_one Pe hP1 j k) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hlt k
    rw [hcj, norm_mul, hPd, one_mul, hj] at hlt2
    exact lt_irrefl _ hlt2
  obtain ⟨k, hk⟩ := hex
  refine ⟨Pi.single k 1, ⟨k, fun y hy => ?_⟩, fun e he => ?_⟩
  · rw [Pi.single_eq_same] at hy
    have := norm_prime_mul_padicInt_lt_one y
    rw [← hy, map_one, norm_one] at this
    exact lt_irrefl _ this
  · choose y hy using he
    have hv : PadicIntVectorToPadicComplex e = Pi.single k (1 : ℂ_[q]) + fun i => PadicIntToPadicComplex₇ ((q : ℤ_[q]) * y i) := by
      funext i
      simp only [PadicIntVectorToPadicComplex, Pi.add_apply]
      rw [← hy i, map_sub, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    have hsum : ∑ j, (Pe *ᵥ PadicIntVectorToPadicComplex e) j * c j = w ⬝ᵥ PadicIntVectorToPadicComplex e := by
      change (Pe *ᵥ PadicIntVectorToPadicComplex e) ⬝ᵥ c = _
      rw [dotProduct_comm, dotProduct_mulVec, hw, mulVec_transpose]
    have hr : ‖w ⬝ᵥ fun i => PadicIntToPadicComplex₇ ((q : ℤ_[q]) * y i)‖ < 1 := by
      simp only [dotProduct]
      refine norm_sum_lt_one_padicComplex _ fun i => ?_
      rw [norm_mul]
      calc _ ≤ 1 * ‖PadicIntToPadicComplex₇ ((q : ℤ_[q]) * y i)‖ :=
            mul_le_mul_of_nonneg_right (hw1 i) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact norm_prime_mul_padicInt_lt_one (y i)
    rw [hsum, hv, dotProduct_add, dotProduct_single, mul_one,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hk]; exact (ne_of_gt hr)), hk]
    exact max_eq_left hr.le

end Y
end PadicSections
