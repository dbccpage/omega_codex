import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.Defs
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SubadditiveDefect

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P) {y z u : Z} {b m R η : ℝ}

theorem fine_pi {J ι : Type*} [Fintype J] {f : J → Z → ι} {k : ℝ} (h : ∀ j, Fine b m (f j)) (c : (Fintype.card J : ℝ) ≤ 2 ^ k) :
    Fine b (m + k) fun z j => f j z :=
  .of_isFine (.pi fun j => (h j).1) ((IsFine.pi fun j => (h j).isFine).mono le_rfl (by rw [rpow_add two_pos, mul_comm]; gcongr))
    fun _ _ a _ b => funext fun j => by rw [eq_of_mem_cellOf (mem_iInter.1 a j), eq_of_mem_cellOf (mem_iInter.1 b j)]

theorem chi_ne_zero (h : z ∈ T.H) : T.χ z ≠ 0 := fun e => by simpa [e, (Z.exp_pos z).ne] using T.norm h

theorem chi_div (h : z ∈ T.H) (k : u ∈ T.H) : T.χ z = T.χ (z * u⁻¹) * T.χ u := by rw [← T.mul _ (mul_mem h (inv_mem k)), inv_mul_cancel_right]

theorem log_chi (h : z ∈ T.H) : log ‖T.χ z‖ = Z.pos z / 2 := by
  have := congrArg log (T.norm h)
  rw [log_pow, Flow.exp, log_exp] at this; push_cast at this; linarith

def primeOf (ω : PrimePlace L) : GaussianInt := Classical.epsilon fun g : GaussianInt => T.χ (P.θ ω) = g

theorem ae_primeOf {p} (h : T.Large p) (m : p.1 % 4 = 1) : ∀ᵐ v ∂placesOver P.D p, P.θ (p, v) ∈ T.H ∧ T.χ (P.θ (p, v)) = primeOf T (p, v) :=
  h.ae.mono fun _ k => ⟨k.1.2 m, Classical.epsilon_spec k.2⟩

structure Remote (c : ℝ) : Prop where
  weight : ∀ r ∈ Icc (1 / 50 : ℝ) (1 / 3), weight (around c r) ∈ Icc (1 / 100) 1
  large : ∀ q ∈ around c 1, T.Large q

theorem eventually_remote : ∀ᶠ c in atTop, Remote T c := ((eventually_around T).and (eventually_large T)).mono fun _ h => ⟨h.1, h.2⟩

namespace Remote
variable {T} {c r : ℝ} (h : Remote T c) (hr : r ∈ Icc (1 / 50) (1 / 3))
include h hr

theorem nonempty : (around c r).Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by have := (h.weight r hr).1; norm_num [e, Generic.weight] at this

theorem good : ∀ q ∈ around c r, T.Large q := fun q i => h.large q (around_subset (by simp; linarith [hr.2]) i)

theorem ae : Over P (around c r) fun ω => P.θ ω ∈ T.H ∧ T.χ (P.θ ω) = primeOf T ω := fun q i => ae_primeOf T (h.good hr q i) (mem_around.1 i).1

end Remote

structure IsCopy (Box : GaussianInt → L.Sub Unit) (R η : ℝ) (N : Z → L.Sub Unit) : Prop where
  box (g) : P.ConstW (Box g)
  constW (z : Z) : P.ConstW (N z)
  gate : ∀ z ∈ T.zone R, ∃ τ ∈ P.Gate, ∀ y ∈ T.zone R, ∀ g : GaussianInt, T.χ z = T.χ y * g → dist (τ • Box g) (N y) ≤ η

structure Standard (Box : GaussianInt → L.Sub Unit) (N : Z → L.Sub Unit) (b m e : ℝ) : Prop extends IsCopy T Box (5 * b) (e ^ 5) N where
  fine : Fine (5 * b) m N
  le : b ∈ Icc e⁻¹ m
  small (g : GaussianInt) : g ≠ 0 → log ‖(g : ℂ)‖ ≤ e⁻¹ → dist (Box g) (Box 1) ≤ e ^ 5

theorem exists_gaussians (l : 1 ≤ b) : ∃ s : Finset GaussianInt, (s.card : ℝ) ≤ 2 ^ (25 * b) ∧ ∀ g : GaussianInt, log ‖(g : ℂ)‖ ≤ 3 * b → g ∈ s := by
  classical
  have one := one_le_exp (by linarith : 0 ≤ 3 * b)
  let n := ⌊exp (3 * b)⌋₊
  have mem {k : ℤ} (h : |(k : ℝ)| ≤ exp (3 * b)) : k ∈ Finset.Icc (-n : ℤ) n := by
    have : k.natAbs ≤ n := Nat.le_floor (by simpa [Nat.cast_natAbs] using h)
    rw [Finset.mem_Icc]; omega
  refine ⟨(Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n).image fun x => ⟨x.1, x.2⟩, (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun g h => ?_⟩
  · have c : (Finset.Icc (-n : ℤ) n).card = 2 * n + 1 := by simp; omega
    have a : (2 * n + 1 : ℝ) ≤ exp (5 * b) := by
      rw [show 5 * b = 2 * b + 3 * b by ring, exp_add]; nlinarith [add_one_le_exp (2 * b), Nat.floor_le (exp_pos (3 * b)).le]
    rw [Finset.card_product, c, rpow_def_of_pos two_pos]; push_cast
    exact (mul_self_le_mul_self (by positivity) a).trans (by rw [← exp_add, exp_le_exp]; nlinarith [log_two_gt_d9])
  · have h := (le_exp_log _).trans (exp_le_exp.2 h)
    exact Finset.mem_image.2 ⟨(g.re, g.im), Finset.mem_product.2 ⟨mem (by simpa using (Complex.abs_re_le_norm _).trans h),
      mem (by simpa using (Complex.abs_im_le_norm _).trans h)⟩, rfl⟩

namespace IsCopy
variable {T} {Box : GaussianInt → L.Sub Unit} {N : Z → L.Sub Unit}

theorem abs_rk (h : IsCopy T Box R η N) (m : z ∈ T.zone R) : |rk (N z) - rk (Box 1)| ≤ η := by
  obtain ⟨τ, -, k⟩ := h.gate z m
  simpa [abs_sub_comm] using (abs_rk_sub_le _ _).trans (k z m 1 (by simp))

theorem abs_rk_box (h : IsCopy T Box R η N) (m : z ∈ T.zone R) {g : GaussianInt} (e : T.χ z = g) : |rk (Box g) - rk (Box 1)| ≤ 2 * η := by
  obtain ⟨τ, -, k⟩ := h.gate z m
  have one : (1 : Z) ∈ T.zone R := ⟨one_mem _, by simpa using (abs_nonneg _).trans m.2⟩
  have := (abs_rk_sub_le _ _).trans (k 1 one g (by rw [← e, ← T.mul _ (one_mem _), one_mul]))
  rw [Aut.rk_smul] at this
  linarith [h.abs_rk one, abs_sub_le (rk (Box g)) (rk (N 1)) (rk (Box 1))]

theorem exists_gates (h : IsCopy T Box (5 * b) η N) (f : Fine (5 * b) m N) (l : 1 ≤ b) : ∃ (ι : Type) (k : Z → ι), Fine b (m + 50 * b) k ∧
    ∀ u ∈ T.zone b, (∃ ϖ : GaussianInt, T.χ u = ϖ) → ∀ i, ∃ τ ∈ P.Gate, ∀ z ∈ T.zone b, k z = i → ∀ y ∈ T.H, |Z.pos y - Z.pos z| ≤ 4 * b →
      ∀ g : GaussianInt, T.χ (z * u) = T.χ y * g → dist (τ • Box g) (N y) ≤ 3 * η := by
  obtain ⟨s, card, mem⟩ := exists_gaussians l
  let σ (j : s × s) : Z := Classical.epsilon fun σ => |Z.pos σ| ≤ 4 * b ∧
    ((∃ σ ∈ T.zone (4 * b), (j.1.1 : ℂ) = T.χ σ * j.2.1) → σ ∈ T.H ∧ (j.1.1 : ℂ) = T.χ σ * j.2.1)
  have spec (j) := @Classical.epsilon_spec Z (fun σ => |Z.pos σ| ≤ 4 * b ∧
    ((∃ σ ∈ T.zone (4 * b), ((j : s × s).1.1 : ℂ) = T.χ σ * j.2.1) → σ ∈ T.H ∧ (j.1.1 : ℂ) = T.χ σ * j.2.1)) (by
      by_cases e : ∃ σ ∈ T.zone (4 * b), (j.1.1 : ℂ) = T.χ σ * j.2.1
      · obtain ⟨σ, a, e⟩ := e; exact ⟨σ, a.2, fun _ => ⟨a.1, e⟩⟩
      · exact ⟨1, by simp; linarith, fun k => (e k).elim⟩)
  refine ⟨_, fun z j => N (z * σ j), fine_pi (fun j => (f.mul_right _).mono (by linarith [show |Z.pos (σ j)| ≤ _ from (spec j).1]) le_rfl) ?_,
    fun u hu ⟨ϖ, e⟩ i => ?_⟩
  · rw [show 50 * b = 25 * b + 25 * b by ring, rpow_add two_pos]; simpa using mul_self_le_mul_self s.card.cast_nonneg card
  by_cases ex : ∃ z ∈ T.zone b, (fun j => N (z * σ j)) = i
  swap; exact ⟨1, one_mem _, fun z a k => (ex ⟨z, a, k⟩).elim⟩
  obtain ⟨z₀, m₀, rfl⟩ := ex
  have zone {z u} (a : z ∈ T.zone b) (k : u ∈ T.H) (p : |Z.pos u| ≤ 4 * b) : z * u ∈ T.zone (5 * b) :=
    ⟨mul_mem a.1 k, by rw [Z.pos_mul]; linarith [abs_add_le (Z.pos z) (Z.pos u), a.2]⟩
  have pu : |Z.pos u| ≤ 4 * b := by linarith [hu.2]
  obtain ⟨τ, t, near⟩ := h.gate _ (zone m₀ hu.1 pu)
  refine ⟨τ, t, fun z mz same y hy py g eq => ?_⟩
  obtain ⟨τ', -, near'⟩ := h.gate _ (zone mz hu.1 pu)
  have d : z⁻¹ * y ∈ T.zone (4 * b) := ⟨mul_mem (inv_mem mz.1) hy, by simpa [Z.pos_mul, neg_add_eq_sub] using py⟩
  have r : (ϖ : ℂ) = T.χ (z⁻¹ * y) * g := mul_left_cancel₀ (chi_ne_zero T mz.1) (by
    rw [← mul_assoc, ← T.mul _ mz.1, mul_inv_cancel_left, ← eq, ← e, T.mul _ mz.1])
  have eg : (g : ℂ) = T.χ (u * (z⁻¹ * y)⁻¹) := mul_left_cancel₀ (chi_ne_zero T d.1) (by rw [← r, ← e, mul_comm, ← chi_div T hu.1 d.1])
  let j : s × s := (⟨ϖ, mem _ (by rw [← e, log_chi T hu.1]; linarith [le_abs_self (Z.pos u)])⟩, ⟨g, mem _ (by
    rw [eg, log_chi T (mul_mem hu.1 (inv_mem d.1)), Z.pos_mul, Z.pos_inv]; linarith [(abs_le.1 hu.2).2, (abs_le.1 d.2).1])⟩)
  obtain ⟨hσ, eσ⟩ : σ j ∈ T.H ∧ (ϖ : ℂ) = T.χ (σ j) * g := (spec j).2 ⟨_, d, r⟩
  have key {z} (a : z ∈ T.H) : T.χ (z * u) = T.χ (z * σ j) * g := by rw [T.mul _ a, T.mul _ a, e, eσ, mul_assoc]
  have a₁ := near _ (zone m₀ hσ (spec j).1) g (key m₀.1)
  have a₂ := near' _ (zone mz hσ (spec j).1) g (key mz.1)
  have a₃ := near' y (by simpa using zone mz d.1 d.2) g eq
  rw [show N (z * σ j) = N (z₀ * σ j) from congrFun same j, dist_comm] at a₂
  linarith [dist_triangle4 (τ • Box g) (N (z₀ * σ j)) (τ' • Box g) (N y)]

end IsCopy
end FiniteCoverTheory.Generic.Prime
