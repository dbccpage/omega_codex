import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.WeierstrassDegree

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def inv_R (L : Subfield K) : Subring K where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨L.one_mem, by rw [norm_one]⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1, (inv_add_le a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem inv_R_mem {L : Subfield K} {x : K} : x ∈ inv_R L ↔ x ∈ L ∧ ‖x‖ ≤ 1 := Iff.rfl

theorem inv_coeffs_sub {L : Subfield K} {f : K[X]} (hf : ∀ k, f.coeff k ∈ inv_R L) :
    (↑f.coeffs : Set K) ⊆ inv_R L := by
  intro x hx
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
  exact hf n

theorem exists_div_monic_integral_subfield {L : Subfield K} {G f : K[X]} (hG : G.Monic) (hGR : ∀ k, G.coeff k ∈ inv_R L)
    (hfR : ∀ k, f.coeff k ∈ inv_R L) : ∃ q r : K[X], (∀ k, q.coeff k ∈ inv_R L) ∧
      (∀ k, r.coeff k ∈ inv_R L) ∧ (∀ k, G.natDegree ≤ k → r.coeff k = 0) ∧ f = q * G + r := by
  set T := inv_R L
  set GR := G.toSubring T (inv_coeffs_sub hGR)
  set fR := f.toSubring T (inv_coeffs_sub hfR)
  have hinj : Function.Injective (Subring.subtype T) := Subtype.val_injective
  have hGm : GR.map (Subring.subtype T) = G := Polynomial.map_toSubring _ _ _
  have hfm : fR.map (Subring.subtype T) = f := Polynomial.map_toSubring _ _ _
  have hGRm : GR.Monic := Polynomial.monic_of_injective hinj (by rw [hGm]; exact hG)
  refine ⟨(fR /ₘ GR).map (Subring.subtype T), (fR %ₘ GR).map (Subring.subtype T), fun k => ?_,
    fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact ((fR /ₘ GR).coeff k).2
  · rw [Polynomial.coeff_map]; exact ((fR %ₘ GR).coeff k).2
  · apply Polynomial.coeff_eq_zero_of_degree_lt
    rw [Polynomial.degree_map_eq_of_injective hinj]
    refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt fR hGRm) ?_
    rw [← Polynomial.degree_map_eq_of_injective hinj, hGm, Polynomial.degree_eq_natDegree hG.ne_zero]
    exact_mod_cast hk
  · have h := congrArg (Polynomial.map (Subring.subtype T)) (Polynomial.modByMonic_add_div fR GR)
    rw [Polynomial.map_add, Polynomial.map_mul, hGm, hfm] at h
    rw [← h]; ring

theorem inv_coeff_mul_le {a b : K[X]} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ k, ‖a.coeff k‖ ≤ A) (hb : ∀ k, ‖b.coeff k‖ ≤ B) (n : ℕ) : ‖(a * b).coeff n‖ ≤ A * B := by
  rw [Polynomial.coeff_mul]
  exact inv_sum_le _ _ (mul_nonneg hA hB) fun x _ => by
    rw [norm_mul]; exact mul_le_mul (ha _) (hb _) (norm_nonneg _) hA

theorem inv_div2 {L : Subfield K} {G f : K[X]} (hG : G.Monic) (hGR : ∀ k, G.coeff k ∈ inv_R L)
    (hfL : ∀ k, f.coeff k ∈ L) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ k, ‖f.coeff k‖ ≤ B) :
    ∃ q r : K[X], (∀ k, q.coeff k ∈ L) ∧ (∀ k, ‖q.coeff k‖ ≤ B) ∧ (∀ k, r.coeff k ∈ L) ∧
      (∀ k, ‖r.coeff k‖ ≤ B) ∧ (∀ k, G.natDegree ≤ k → r.coeff k = 0) ∧ f = q * G + r := by
  by_cases hf0 : f = 0
  · refine ⟨0, 0, fun k => by simp [L.zero_mem], fun k => by simp [hB], fun k => by simp [L.zero_mem],
      fun k => by simp [hB], fun k _ => by simp, by simp [hf0]⟩
  obtain ⟨j, M, hM, hj, hle, -⟩ := inv_top f hf0
  set c := f.coeff j
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hj ▸ hM)
  have hcL : c ∈ L := hfL j
  have hf'R : ∀ k, (C c⁻¹ * f).coeff k ∈ inv_R L := fun k => by
    rw [Polynomial.coeff_C_mul]
    refine ⟨L.mul_mem (L.inv_mem hcL) (hfL k), ?_⟩
    rw [norm_mul, norm_inv, hj]
    exact (inv_mul_le_one₀ hM).2 (hle k)
  obtain ⟨q, r, hq, hr, hrd, he⟩ := exists_div_monic_integral_subfield hG hGR hf'R
  have hMB : M ≤ B := hj ▸ hfB j
  refine ⟨C c * q, C c * r, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul]; exact L.mul_mem hcL (hq k).1
  · rw [Polynomial.coeff_C_mul, norm_mul, hj]
    calc _ ≤ M * 1 := mul_le_mul_of_nonneg_left (hq k).2 hM.le
      _ ≤ B := by rw [mul_one]; exact hMB
  · rw [Polynomial.coeff_C_mul]; exact L.mul_mem hcL (hr k).1
  · rw [Polynomial.coeff_C_mul, norm_mul, hj]
    calc _ ≤ M * 1 := mul_le_mul_of_nonneg_left (hr k).2 hM.le
      _ ≤ B := by rw [mul_one]; exact hMB
  · rw [Polynomial.coeff_C_mul, hrd k hk, mul_zero]
  · have : f = C c * (C c⁻¹ * f) := by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1, one_mul]
    rw [this, he]; ring

def inv_G (g : K[X]) (d : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k ((g.coeff d)⁻¹ * g.coeff k)

theorem inv_G_coeff (g : K[X]) (d n : ℕ) :
    (inv_G g d).coeff n = if n ≤ d then (g.coeff d)⁻¹ * g.coeff n else 0 := by
  classical
  rw [inv_G, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff]

end

end
end AbsoluteGrothendieck.DifferentialModuleFamily
