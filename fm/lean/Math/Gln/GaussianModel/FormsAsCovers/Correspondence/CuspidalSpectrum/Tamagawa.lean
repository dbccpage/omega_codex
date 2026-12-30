import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Close.Spectrum
open NumberField GaussianFoundations.Ideles Finset
open RamanujanBound.Lat hiding level diag
open RamanujanBound.Cusp (LatAt)
open SteinbergForms.Analysis.Standard (moebius sum_heckeValue)
open scoped Classical

open Polynomial in
theorem eq_of_prod {s t : Multiset ℂ} (card : s.card = t.card) (h : ∀ x, (s.map (1 - x * ·)).prod = (t.map (1 - x * ·)).prod) : s = t := by
  rw [← roots_multiset_prod_X_sub_C s, ← roots_multiset_prod_X_sub_C t]
  refine congrArg _ (eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun x (ne : x ≠ 0) => ?_))
  have (s : Multiset ℂ) : Polynomial.eval x (s.map fun a : ℂ => (X - Polynomial.C a : ℂ[X])).prod = x ^ s.card * (s.map fun a : ℂ => (1 : ℂ) - x⁻¹ * a).prod := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, ih, Multiset.card_cons, eval_sub, eval_X, eval_C]
      generalize (Multiset.prod _ : ℂ) = y
      field_simp; ring
  exact (this s).trans (by rw [this, card, h])

open PowerSeries in
theorem prod_mul_geometric (s : Multiset ℂ) (r : ℂ) :
    ((s.map fun a => 1 - Polynomial.C (r * a) * .X).prod : Polynomial ℂ) * rescale r (s.map fun a => PowerSeries.mk (a ^ ·)).prod = 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, (rescale r).map_mul]
    rw [mul_mul_mul_comm, ih, mul_one, mul_comm]
    simpa [rescale_mk, mul_pow] using congrArg (rescale (r * a)) (mk_one_mul_one_sub_eq_one ℂ)

theorem eq_of_inverse {n q : ℕ} (pos : q ≠ 0) {α : Fin (n + 1) → ℂ} {β : Multiset ℂ} (card : β.card = n + 1)
    (h : ∀ m, ∑ j ∈ range (n + 2), moebius q j * RamanujanBound.heckeValue q α j * (if j ≤ m then
      ((√(q : ℝ) : ℝ) : ℂ) ^ ((m - j) * n) * (β.map fun a => PowerSeries.mk (a ^ ·)).prod.coeff (m - j) else 0) = if m = 0 then 1 else 0) :
    β = univ.val.map α := by
  have nz : ((√(q : ℝ) : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by simpa)
  have sum (x : ℂ) := sum_heckeValue q (x * α ·)
  simp only [pow_mul'] at h
  generalize ((√(q : ℝ) : ℝ) : ℂ) ^ n = r at *
  have : (↑(∑ j ∈ range (n + 2), Polynomial.C (moebius q j * RamanujanBound.heckeValue q α j) * .X ^ j : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.rescale r (β.map fun a => PowerSeries.mk (a ^ ·)).prod = 1 := by
    ext m
    rw [PowerSeries.coeff_one, ← h, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, PowerSeries.coeff_C_mul, Polynomial.coe_pow,
      Polynomial.coe_X, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_rescale]
  have same := Polynomial.coe_injective ℂ (left_inv_eq_right_inv (prod_mul_geometric β r) ((mul_comm ..).trans this))
  refine eq_of_prod (by simpa) fun x => ?_
  obtain ⟨x, rfl⟩ : ∃ y, x = r * y := ⟨x / r, by field_simp⟩
  have k (j) : RamanujanBound.esym (x * α ·) j = x ^ j * RamanujanBound.esym α j := .trans (sum_congr rfl fun s m => by
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 m).2]) (mul_sum ..).symm
  rw [Multiset.map_map, prod_map_val]
  simp only [Function.comp, mul_assoc, ← sum]
  convert congrArg (Polynomial.eval x) same using 1
  · rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp; ring)
  · rw [Polynomial.eval_finsetSum]
    exact sum_congr rfl fun j _ => by rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow, RamanujanBound.heckeValue, RamanujanBound.heckeValue, k]; ring

variable {E : Type} [Field E] [NumberField E] {n m : ℕ} {v : Place E} {A B : LatAt n v}

noncomputable def subs (m : ℕ) (B : LatAt n v) : Finset (LatAt n v) := between (B.scale m) B (B.level - m)

theorem mem_sublattices : A ∈ subs m B ↔ A ≤ B ∧ A.level = B.level - m := by
  refine mem_between.trans (and_iff_right_of_imp fun ⟨l, e⟩ => ?_)
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted B A
  rw [level_smul, level_diag] at e
  rw [RamanujanBound.Lat.smul_le_smul, ← RamanujanBound.Lat.diag_zero, diag_le_diag] at l
  rw [← smul_scale, RamanujanBound.Lat.smul_le_smul, ← RamanujanBound.Lat.diag_zero, scale_diag, diag_le_diag]
  intro i
  have := single_le_sum (f := μ) (fun i _ => l i) (mem_univ i)
  simp; omega

theorem mem_sublattices_zero : A ∈ subs 0 B ↔ A = B := by
  rw [mem_sublattices]
  exact ⟨fun h => eq_of_level_le h.1 (by simp [h.2]), by simp +contextual⟩

theorem smul_mem_sublattices_iff (g : GL (Fin n) (v.adicCompletion E)) : g • A ∈ subs m (g • B) ↔ A ∈ subs m B := by
  rw [mem_sublattices, mem_sublattices, RamanujanBound.Lat.smul_le_smul, level_smul g A, level_smul g B, add_sub_assoc, add_right_inj]

theorem sum_eigen {u : LatAt n v → ℂ} {e t : ℕ → ℂ} (ne : u B ≠ 0) (small : ∀ j A, ∑ C ∈ down j A, u C = e j * u A)
    (large : ∀ j A, ∑ C ∈ subs j A, u C = t j * u A) (m) :
    ∑ j ∈ range (n + 1), moebius (pnorm v) j * e j * (if j ≤ m then t (m - j) else 0) = if m = 0 then 1 else 0 := by
  refine mul_right_cancel₀ ne ?_
  trans ∑ A ∈ subs m B, (if A = B then 1 else 0) * u A
  swap
  · simp [mem_sublattices, eq_comm (a := B.level)]
  simp only [← SteinbergForms.Analysis.Standard.sum_down, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, mul_right_comm _ (e j), mul_assoc, ← small, mul_sum]
  refine sum_congr rfl fun C h => ?_
  obtain ⟨-, l, level⟩ := mem_between.1 h
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  split_ifs with le
  · rw [← large]
    refine sum_congr (Finset.ext fun A => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_sublattices]
    exact ⟨fun h => ⟨⟨h.1.trans l, by omega⟩, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  · refine (sum_eq_zero fun A h => ?_).symm
    simp only [mem_filter, mem_sublattices] at h
    have := level_mono h.2
    omega

end FormsAsCovers.Close.Spectrum
