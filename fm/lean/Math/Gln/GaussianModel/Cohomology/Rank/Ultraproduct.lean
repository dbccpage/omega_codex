import Gln.GaussianModel.Cohomology.Rank.Completion
import Gln.GaussianModel.Cohomology.Rank.Main

noncomputable section
namespace GaussianCohomology
open Filter Topology Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace IsMatrixRank
variable {A : Type} [Ring A] {r r' : ∀ (ι κ : Type) [Fintype ι] [Fintype κ], Matrix ι κ A → ℝ} (h : IsMatrixRank r)
include h

theorem pivot (b : Matrix ι κ A) {z : Matrix κ ι A} (e : z * b * z = z) : r _ _ b = r _ _ z + r _ _ (b - b * z * b) := by
  classical
  have e' : b * z * b * z = b * z := by simpa [Matrix.mul_assoc] using congr(b * $e)
  rw [← h.blocks]
  refine le_antisymm ?_ ?_
  · simpa [fromCols_mul_fromBlocks, fromCols_mul_fromRows] using h.mul_le (fromCols b 1) (fromBlocks z 0 0 (b - b * z * b)) (fromRows b 1)
  · have := h.mul_le (fromRows z (1 - b * z)) b (fromCols z (1 - z * b))
    rw [fromRows_mul, fromRows_mul_fromCols] at this
    simpa [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e, e'] using this

theorem single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (x : A) : r _ _ (.single i j x) = r _ _ (.single () () x) :=
  le_antisymm (by simpa using h.mul_le (.single i () 1) (.single () () x) (.single () j 1))
    (by simpa only [single_mul_single_same, one_mul, mul_one] using h.mul_le (.single () i 1) (.single i j x) (.single j () 1))

theorem eq_of_regular [RegularRing A] (h' : IsMatrixRank r') (e : ∀ b, r Unit Unit b = r' Unit Unit b) (b : Matrix ι κ A) : r ι κ b = r' ι κ b := by
  classical
  suffices ∀ s : Finset ι, (∀ i ∉ s, ∀ j, b i j = 0) → r ι κ b = r' ι κ b from this .univ (by simp)
  intro s
  induction s using Finset.cons_induction generalizing b with
  | empty =>
    have o {r} (h : IsMatrixRank (A := A) r) : r ι κ 0 = 0 := by simpa using h.pivot (0 : Matrix κ ι A) (z := 0)
    intro z; rw [show b = 0 by ext; simp [z], o h, o h']
  | cons i s _ rows =>
    suffices ∀ t : Finset κ, (∀ j ∉ t, b i j = 0) → (∀ i' ∉ s.cons i ‹_›, ∀ j, b i' j = 0) → r ι κ b = r' ι κ b from this .univ (by simp)
    intro t
    induction t using Finset.cons_induction generalizing b with
    | empty => exact fun u v => rows b (by grind)
    | cons j t _ cols =>
      intro u v
      obtain ⟨y, p, q⟩ : ∃ y, b i j * y * b i j = b i j ∧ y * b i j * y = y := let ⟨y, p⟩ := RegularRing.regular (b i j)
        ⟨y * b i j * y, by simp [← mul_assoc, p], by linear_combination (norm := noncomm_ring) y * p * (y * b i j * y + y)⟩
      have z : Matrix.single j i y * b * Matrix.single j i y = Matrix.single j i y := by simp [q]
      have w (a c) : (b - b * Matrix.single j i y * b) a c = b a c - b a j * y * b i c := by simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
      rw [h.pivot b z, h'.pivot b z, h.single, h'.single, e, cols _ (fun c n => ?_) fun a n c => by rw [w]; simp [v a n]]
      rw [w]; by_cases k : c = j
      · simp [k, p]
      · simp [u c (by simp [k, n])]

end IsMatrixRank

variable {I : Type} (U : Ultrafilter I) {R : I → Type} [∀ i, Ring (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]

theorem Neumann.tendsto_limUnder {f : I → ℝ} {c : ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ c) : Tendsto f U (𝓝 (limUnder U f)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' (U.map f) (mem_map.2 (univ_mem' h))).imp fun _ => And.right)

theorem tendsto_mrank {S : Type} [Ring S] [Norm S] [Neumann S] (φ : (∀ i, R i) →+* S) (h : ∀ x, Tendsto (fun i => ‖x i‖) U (𝓝 ‖φ x‖))
    (A : ∀ i, Matrix ι κ (R i)) : Tendsto (fun i => mrank (A i)) U (𝓝 (mrank (.of fun a b => φ (A · a b)))) := by
  have t {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix ι κ (∀ i, R i)) :=
    Neumann.tendsto_limUnder U fun i => ⟨mrank_nonneg _, mrank_le_height (b.map (Pi.evalRingHom R i))⟩
  have r (i) := isMatrixRank_mrank.comap (Pi.evalRingHom R i)
  have l : IsMatrixRank fun _ _ _ _ b => limUnder U fun i => mrank (b.map (Pi.evalRingHom R i)) :=
    ⟨fun a b c => le_of_tendsto_of_tendsto' (t _) (t _) fun i => (r i).mul_le a b c, fun a b => (((t a).add (t b)).congr fun i => ((r i).blocks a b).symm).limUnder_eq⟩
  have := t (.of fun a b i => A i a b)
  rwa [l.eq_of_regular (isMatrixRank_mrank.comap φ) fun b => by simp only [mrank_unique]; exact (h _).limUnder_eq] at this

namespace Neumann

theorem tendsto_limNorm (x : ∀ i, R i) : Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U fun i => ‖x i‖)) := tendsto_limUnder U fun _ => ⟨nonneg _, le_one _⟩

variable (R) in
def preUltra : PreNeumann (∀ i, R i) where
  rank x := limUnder U fun i => ‖x i‖
  zero := Tendsto.limUnder_eq (by simp)
  one := Tendsto.limUnder_eq (by simp)
  add_le x y := le_of_tendsto_of_tendsto' (tendsto_limNorm U _) ((tendsto_limNorm U x).add (tendsto_limNorm U y)) fun _ => add_le ..
  mul_le_left _ _ := le_of_tendsto_of_tendsto' (tendsto_limNorm U _) (tendsto_limNorm U _) fun _ => mul_le_left ..
  mul_le_right _ _ := le_of_tendsto_of_tendsto' (tendsto_limNorm U _) (tendsto_limNorm U _) fun _ => mul_le_right ..
  frobenius _ _ _ := have t := tendsto_limNorm U (R := R); le_of_tendsto_of_tendsto' ((t _).add (t _)) ((t _).add (t _)) fun _ => frobenius ..
  regular x _ p := (RegularRing.regular x).imp fun _ e => (Tendsto.limUnder_eq (by simp [e])).trans_lt p
  prime x y _ p := by
    choose θ h using fun i => exists_norm_mul (x i) (y i)
    exact ⟨θ, le_add_of_le_of_nonneg (le_of_tendsto_of_tendsto' ((tendsto_limNorm U x).mul (tendsto_limNorm U y)) (tendsto_limNorm U _) h) p.le⟩

variable (R) in
abbrev Ultra : Type := (preUltra U R).Completion

namespace Ultra

def mk : (∀ i, R i) →+* Ultra U R := (preUltra U R).of

def alg (k : Type) [CommRing k] [∀ i, Algebra k (R i)] : (∀ i, R i) →ₐ[k] Ultra U R := (preUltra U R).alg k

@[simp] theorem coe_alg (k : Type) [CommRing k] [∀ i, Algebra k (R i)] : ⇑(alg U (R := R) k) = mk U := rfl

theorem tendsto_norm (x : ∀ i, R i) : Tendsto (fun i => ‖x i‖) U (𝓝 ‖mk U x‖) := by rw [mk, PreNeumann.norm_of]; exact tendsto_limNorm U x

theorem mk_eq_mk {x y : ∀ i, R i} : mk U x = mk U y ↔ Tendsto (fun i => ‖x i - y i‖) U (𝓝 0) :=
  (preUltra U R).of_eq_of.trans ⟨fun h => h ▸ tendsto_limNorm U (x - y), Tendsto.limUnder_eq⟩

theorem mk_congr {x y : ∀ i, R i} (h : ∀ᶠ i in U, x i = y i) : mk U x = mk U y :=
  (mk_eq_mk U).2 (tendsto_const_nhds.congr' (h.mono (by simp +contextual)))

theorem mk_surjective : Function.Surjective (mk U (R := R)) := fun z => by
  choose x h using fun n : ℕ => show ∃ x, ‖z - mk U x‖ < 2⁻¹ ^ n from (preUltra U R).dense z _ (by positivity)
  let s (n i) := x 0 i + ∑ m ∈ .range n, if ‖x (m + 1) i - x m i‖ ≤ 2 * 2⁻¹ ^ m then x (m + 1) i - x m i else 0
  have e (n) : ∀ᶠ i in U, s n i = x n i := by
    induction n with
    | zero => simp [s]
    | succ n k =>
      filter_upwards [k, (tendsto_norm U (x (n + 1) - x n)).eventually_le_const (u := 2 * 2⁻¹ ^ n) (by
        have := h (n + 1); rw [sub_rev, pow_succ] at this; rw [map_sub]; linarith [triangle (mk U (x (n + 1))) z (mk U (x n)), h n, nonneg (z - mk U (x n))])]
        with i (a : _ + _ = _) (b : ‖x (n + 1) i - x n i‖ ≤ _)
      simp only [s, Finset.sum_range_succ, ← add_assoc, a, b, ↓reduceIte, add_sub_cancel]
  have lim (i) : ∃ y, ∀ n, ‖s n i - y‖ ≤ 2 * 2⁻¹ ^ n / (1 - 2⁻¹) := by
    have d (n) : ‖s n i - s (n + 1) i‖ ≤ 2 * 2⁻¹ ^ n := by
      simp only [s, Finset.sum_range_succ, ← add_assoc, sub_add_cancel_left, Neumann.norm_neg]; split_ifs with k; exacts [k, by simp]
    let _ := normed (R i); have := completeSpace (R i)
    exact (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := (s · i)) _ _ two_inv_lt_one d)).imp fun _ =>
      dist_le_of_le_geometric_of_tendsto (f := (s · i)) _ _ two_inv_lt_one d
  choose y l using lim
  refine ⟨y, (sub_eq_zero.1 (eq_zero ((nonneg _).antisymm' (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => 5 * 2⁻¹ ^ n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) two_inv_lt_one).const_mul (5 : ℝ)) fun n => ?_)))).symm⟩
  have := le_of_tendsto' (tendsto_norm U (s n - y)) (l · n)
  rw [map_sub, mk_congr U (e n), le_div_iff₀ (by norm_num)] at this; linarith [triangle z (mk U (x n)) (mk U y), h n]

end Ultra
end Neumann
end GaussianCohomology
