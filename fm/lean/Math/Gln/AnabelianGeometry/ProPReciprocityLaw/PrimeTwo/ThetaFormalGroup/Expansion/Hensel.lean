import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Regular

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
open ProP.Comparison (BoundedBy evalAt evalAt_C evalAt_add evalAt_mul)
open ProP.Comparison.Series (IsBound isBound_norm isBound_boundedBy)
open ProP.Comparison.Model (vanishing mem_vanishing mem_vanishing_one mul_mem_vanishing hasCoeffsIn_of_mul)

variable {R K A κ σ : Type} [CommRing R] [NormedField K] [Algebra R K] [CommRing A] [Algebra R A] {ρ : ℝ}

section polynomials
open MvPolynomial

theorem aeval_mul_of_isHomogeneous {P : MvPolynomial κ R} {n : ℕ} (h : P.IsHomogeneous n) (x : κ → A) (c : A) :
    aeval (fun i => x i * c) P = aeval x P * c ^ n := by
  simp only [aeval_def, eval₂_eq, Finset.sum_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [← h.degree_eq_sum_deg_support hd, mul_assoc]

variable [Fintype κ] [DecidableEq κ]

theorem exists_slopes_hadamard (e : κ → K) (x y : κ → A) (P : MvPolynomial κ R) :
    ∃ G : κ → MvPolynomial (κ ⊕ κ) R, (∀ j, aeval (Sum.elim e e) (G j) = aeval e (pderiv j P)) ∧
      aeval x P - aeval y P = ∑ j, aeval (Sum.elim x y) (G j) * (x j - y j) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨G, h, k⟩ := hP
    obtain ⟨G', h', k'⟩ := hQ
    refine ⟨G + G', by simp [h, h'], ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← k, ← k']
    ring
  | mul_X P i hP =>
    obtain ⟨G, h, k⟩ := hP
    refine ⟨fun j => (if i = j then rename .inr P else 0) + X (.inl i) * G j, fun j => ?_, ?_⟩
    · by_cases hj : i = j <;> simp [hj, h, aeval_rename]
    · simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← k]
      simp [apply_ite (aeval (Sum.elim x y)), aeval_rename]
      ring

theorem exists_remainder {e : κ → K} {x y : κ → A} {P : MvPolynomial κ R} {i : κ}
    (hJ : ∀ j, x j = y j ∨ aeval e (pderiv j P) = if i = j then 1 else 0) :
    ∃ G : κ → MvPolynomial (κ ⊕ κ) R, (∀ j, aeval (Sum.elim e e) (G j) = 0) ∧
      x i - y i - (aeval x P - aeval y P) = ∑ j, aeval (Sum.elim x y) (G j) * (x j - y j) := by
  classical
  obtain ⟨G, h, k⟩ := exists_slopes_hadamard e x y P
  refine ⟨fun j => if x j = y j then 0 else (if i = j then 1 else 0) - G j, fun j => ?_, ?_⟩
  · have := hJ j
    dsimp only
    split_ifs <;> simp_all
  · rw [k, ← Fintype.sum_ite_eq i fun j => x j - y j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs <;> simp [*, sub_mul]

end polynomials

open MvPowerSeries

theorem constantCoeff_aeval (x : κ → MvPowerSeries σ K) (P : MvPolynomial κ R) :
    constantCoeff (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun i => constantCoeff (x i)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, MvPowerSeries.algebraMap_apply]

section bounds
variable (hR : ∀ c, ‖algebraMap R K c‖ ≤ 1)
include hR

section
variable [Algebra K A] [IsScalarTower R K A] {B : ℝ → A → Prop} (hB : IsBound K B) {x y : κ → A}
include hB

theorem bound_aeval (hx : ∀ i, B 1 (x i)) (P : MvPolynomial κ R) : B 1 (P.aeval x) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R K A, Algebra.algebraMap_eq_smul_one]
    exact hB.mono (hB.smul _ hB.one) (by simpa using hR c)
  | add P Q hP hQ => simpa using hB.add hP hQ
  | mul_X P i hP => simpa using hB.mul hP (hx i)

theorem bound_aeval_sub [Fintype κ] (hx : ∀ i, B 1 (x i)) (hy : ∀ i, B 1 (y i)) (hρ : 0 ≤ ρ)
    (h : ∀ i, B ρ (x i - y i)) (P : MvPolynomial κ R) : B ρ (P.aeval x - P.aeval y) := by
  classical
  obtain ⟨G, -, k⟩ := exists_slopes_hadamard (0 : κ → K) x y P
  exact k ▸ hB.sum hρ fun j _ => one_mul ρ ▸ hB.mul (bound_aeval hR hB (Sum.rec hx hy) _) (h j)

end

variable [IsUltrametricDist K]

theorem evalAt_aeval [CompleteSpace K] [Fintype σ] {x : κ → MvPowerSeries σ K} (hx : ∀ i, BoundedBy 1 (x i))
    {a : σ → K} (ha : ‖a‖ < 1) (P : MvPolynomial κ R) :
    evalAt a (P.aeval x) = P.aeval fun i => evalAt a (x i) := by
  have conv (P : MvPolynomial κ R) := (bound_aeval hR isBound_boundedBy hx P).isConvergent
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPowerSeries.algebraMap_apply, evalAt_C]
  | add P Q hP hQ => simp [evalAt_add (conv P) (conv Q) ha, hP, hQ]
  | mul_X P i hP => simp [evalAt_mul (conv P) (hx i).isConvergent ha, hP]

variable [Fintype κ]

theorem norm_aeval_sub_lt {x y : κ → K} (hy : ∀ i, ‖y i‖ ≤ 1) (h : ∀ i, ‖x i - y i‖ < 1) (P : MvPolynomial κ R) :
    ‖P.aeval x - P.aeval y‖ < 1 :=
  (bound_aeval_sub hR (isBound_norm K K) (x := x) (fun i => by simpa using (isBound_norm K K).add (h i).le (hy i)) hy
    (norm_nonneg _) (norm_le_pi_norm (x - y)) P).trans_lt ((pi_norm_lt_iff one_pos).2 h)

variable [DecidableEq κ] {P : κ → MvPolynomial κ R} {e : κ → K}

theorem eq_of_aeval_eq {x y : κ → K} (he : ∀ i, ‖e i‖ ≤ 1) (hx : ∀ i, ‖x i - e i‖ < 1) (hy : ∀ i, ‖y i - e i‖ < 1)
    (hJ : ∀ i j, x j = y j ∨ ((P i).pderiv j).aeval e = if i = j then 1 else 0)
    (h : ∀ i, (P i).aeval x = (P i).aeval y) : x = y := by
  by_contra ne
  have pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 ne
  refine ((pi_norm_lt_iff pos).2 fun i => ?_).false
  obtain ⟨G, h0, k⟩ := exists_remainder (hJ i)
  rw [h, sub_self, sub_zero] at k
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨i, Finset.mem_univ i⟩
    fun j => (G j).aeval (Sum.elim x y) * (x j - y j)
  have small := norm_aeval_sub_lt hR (x := Sum.elim x y) (y := Sum.elim e e) (Sum.rec he he) (Sum.rec hx hy) (G j)
  rw [h0, sub_zero] at small
  rw [← k] at hj
  exact (hj.trans (norm_mul_le_of_le le_rfl (norm_le_pi_norm (x - y) j))).trans_lt (mul_lt_of_lt_one_left pos small)

theorem boundedBy_sub_of_aeval {x y : κ → MvPowerSeries σ K} (hx : ∀ i, constantCoeff (x i) = e i)
    (hy : ∀ i, constantCoeff (y i) = e i) (hb : ∀ i, BoundedBy 1 (y i)) (hρ : ρ ≤ 1)
    (hJ : ∀ i j, x j = y j ∨ ((P i).pderiv j).aeval e = if i = j then 1 else 0)
    (hPx : ∀ i, (P i).aeval x = 0) (hPy : ∀ i, BoundedBy ρ ((P i).aeval y)) (i) : BoundedBy ρ (x i - y i) := by
  have h0 : 0 ≤ ρ := isBound_boundedBy.nonneg (hPy i)
  intro d
  induction hn : d.degree using Nat.strong_induction_on generalizing i d with | _ n ih =>
  obtain ⟨z, hz⟩ : ∃ z : κ → MvPowerSeries σ K, ∀ j d,
      coeff d (z j) = if d.degree < n then coeff d (x j) else coeff d (y j) := ⟨fun _ _ => _, fun _ _ => rfl⟩
  have near (j) : BoundedBy ρ (z j - y j) := fun d => by
    rw [map_sub, hz]
    split_ifs with h
    exacts [ih _ h j d rfl, by simpa using h0]
  have error := (bound_aeval_sub hR isBound_boundedBy (x := z)
    (fun j => by simpa using (isBound_boundedBy.mono (near j) hρ).add (hb j)) hb h0 near (P i)).add (hPy i)
  obtain ⟨G, hG, k⟩ := exists_remainder (x := x) (y := z) fun j => (hJ i j).imp_left fun h => by ext; simp [hz, h]
  have origin : (fun j => constantCoeff (Sum.elim x z j)) = Sum.elim e e :=
    funext (Sum.rec hx fun j => by simpa [hx, hy] using hz j 0)
  have mem : x i - z i - ((P i).aeval x - (P i).aeval z) ∈ vanishing σ K (1 + n) := k ▸ sum_mem fun j _ =>
    mul_mem_vanishing (mem_vanishing_one.2 (by rw [constantCoeff_aeval, origin, hG]))
      (mem_vanishing.2 fun d hd => by simp [hz, hd])
  have eq := mem_vanishing.1 mem d (by omega)
  rw [map_sub, sub_eq_zero, map_sub, hz, ite_eq_right hn.not_lt, hPx] at eq
  simpa [eq] using error d

end bounds

variable [IsUltrametricDist K] {f h : MvPowerSeries σ K}

theorem boundedBy_inv (hf : BoundedBy 1 f) (h1 : constantCoeff f = 1) : BoundedBy 1 f⁻¹ :=
  hasCoeffsIn_of_mul (R := (NormedField.valuation (K := K)).integer) (q := f)
    (by rw [MvPowerSeries.inv_mul_cancel _ (by simp [h1])]; exact isBound_boundedBy.one) hf h1

def IsSmall (f : MvPowerSeries σ K) : Prop := ∃ ρ < 1, BoundedBy ρ f

namespace IsSmall

theorem uniform [Fintype κ] {f : κ → MvPowerSeries σ K} (hf : ∀ i, IsSmall (f i)) :
    ∃ ρ < 1, 0 ≤ ρ ∧ ∀ i, BoundedBy ρ (f i) := by
  choose ρ lt hρ using hf
  have abs (i) := Real.norm_of_nonneg (isBound_boundedBy.nonneg (hρ i))
  exact ⟨‖ρ‖, (pi_norm_lt_iff one_pos).2 fun i => (abs i).trans_lt (lt i), norm_nonneg _,
    fun i => isBound_boundedBy.mono (hρ i) ((abs i).ge.trans (norm_le_pi_norm ρ i))⟩

theorem sub : IsSmall f → IsSmall h → IsSmall (f - h)
  | ⟨_, a, hf⟩, ⟨_, b, hh⟩ => ⟨_, max_lt a b,
    (isBound_boundedBy.mono hf (le_max_left ..)).sub (isBound_boundedBy.mono hh (le_max_right ..))⟩

theorem mul : IsSmall f → BoundedBy 1 h → IsSmall (f * h)
  | ⟨_, a, hf⟩, hh => ⟨_, by rwa [mul_one], hf.mul hh⟩

theorem of_mul (hh : BoundedBy 1 h) (h1 : constantCoeff h = 1) (hf : IsSmall (f * h)) : IsSmall f := by
  have := hf.mul (boundedBy_inv hh h1)
  rwa [mul_assoc, MvPowerSeries.mul_inv_cancel _ (by simp [h1]), mul_one] at this

end IsSmall
end MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
