import Gln.GaussianModel.FiniteCovers.Averages.Calculus

noncomputable section
namespace FiniteCoverTheory.Averages
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Finset Function

variable {L : Lin} [World L] {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] {ϖ : P → A → ℝ}

theorem sum_exchange (l : P) (F : (P → A) → A → ℝ) : ∑ c : P → A, (∏ l, ϖ l (c l)) * ∑ a, ϖ l a * F c a =
    ∑ c : P → A, (∏ l, ϖ l (c l)) * ∑ a, ϖ l a * F (update c l a) (c l) := by
  simp only [mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun x => (update x.1 l x.2, x.1 l)) (Involutive.bijective fun _ => by simp) _ _ fun ⟨c, a⟩ => ?_
  simp only [Fintype.prod_eq_mul_prod_compl l, update_self, update_idem, update_eq_self]
  rw [prod_congr (f := fun i => ϖ i (update c l a i)) (g := fun i => ϖ i (c i)) rfl (by simp +contextual)]; ring

theorem random {G : P → A → L.SubspaceFlag → ℝ} {H : L.SubspaceFlag → ℝ} {Y' : (P → A) → L.SubspaceFlag} {Y : L.SubspaceFlag} {ε : P → ℝ} (p : ∀ l a, 0 ≤ ϖ l a) (s : ∀ l, ∑ a, ϖ l a = 1)
    (h' : ∀ c, IsAverage (fun y => ∑ l, G l (c l) y - H y) (Y' c)) (h : IsAverage (fun y => ∑ l, ∑ a, ϖ l a * G l a y - H y) Y)
    (n : ∀ l, A → 0 ≤ ε l) (four : ∀ l a b y y', G l a y - G l b y - G l a y' + G l b y' ≤ ε l * d2 y y') :
    ∑ c : P → A, (∏ l, ϖ l (c l)) * ‖Y' c‖ ^ 2 - ‖Y‖ ^ 2 ∈ Set.Icc (∑ c : P → A, (∏ l, ϖ l (c l)) * d2 (Y' c) Y ^ 2) (∑ l, ε l ^ 2) := by
  have one : ∑ c : P → A, ∏ l, ϖ l (c l) = 1 := by simp [← Fintype.prod_sum, s]
  have mono {f g : (P → A) → ℝ} (l : ∀ c, f c ≤ g c) : ∑ c, (∏ l, ϖ l (c l)) * f c ≤ ∑ c, (∏ l, ϖ l (c l)) * g c :=
    sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (l c) (prod_nonneg fun _ _ => p ..)
  have swap (f : (P → A) → P → ℝ) : ∑ c : P → A, (∏ l, ϖ l (c l)) * ∑ l, f c l = ∑ l, ∑ c : P → A, (∏ l, ϖ l (c l)) * f c l := by
    simp only [mul_sum]; exact sum_comm
  constructor
  · have e (l) := sum_exchange (ϖ := ϖ) l fun c _ => G l (c l) Y
    simp only [← sum_mul, s, update_self, one, one_mul] at e
    have := mono fun c => h.le_rise (h' c)
    simp only [sub_sub_sub_cancel_right, two_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, one, d2_comm Y] at this
    simp only [swap, e] at this; linarith
  · have a := mono (f := fun c => ‖Y' c‖ ^ 2 - ‖Y‖ ^ 2) (g := fun c => ∑ l, 2 * ∑ a, ϖ l a * (G l (c l) (Y' c) - G l a (Y' c))) fun c => by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, s, one_mul, ← mul_sum]; linarith [(h' c).le_rise h, sq_nonneg (d2 (Y' c) Y)]
    refine le_trans (by simp [mul_sub, ← sum_mul, one]) (a.trans ((swap _).trans_le (sum_le_sum fun l _ => ?_)))
    simp only [two_mul, mul_add, sum_add_distrib]
    nth_rw 2 [sum_exchange]
    simp only [← sum_add_distrib, ← mul_add, update_self]
    refine (mono (g := fun _ => ∑ a, ϖ l a * ε l ^ 2) fun c => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (p ..)).trans (by simp [← sum_mul, s, one])
    have e (y) : ∑ i, G i (update c l a i) y = ∑ i, G i (c i) y + (G l a y - G l (c l) y) := by
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Fintype.sum_eq_single l (by simp +contextual), update_self]
    have f := four l (c l) a (Y' c) (Y' (update c l a))
    nlinarith [(h' c).d2_le (h' (update c l a)) (n l a) (by simp only [e]; linarith), n l a]

end FiniteCoverTheory.Averages

namespace GaussianFoundations.SlidingFunctions.Frobenius
open FiniteCoverTheory GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Filter Real Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
  (T : Frobenius D Z) (W : Loads Z ι) {m : ι → Z → L.SubspaceFlag}

theorem mixed_random (h : ∀ i, BddFlags (m i)) (t z) (V : (P → A) → Loads Z ι) {ϖ : P → A → ℝ} {k : P → A → ι → Z → ℝ} {ε : P → ℝ}
    (p : ∀ l a, 0 ≤ ϖ l a) (s : ∀ l, ∑ a, ϖ l a = 1) (j : ∀ l a i, Confined (k l a i)) (index : ∀ c, (V c).index = W.index)
    (price : ∀ c, (V c).price = W.price) (v : ∀ c, ∀ i ∈ W.index, ∀ ζ, (V c).κ i ζ = ∑ l, k l (c l) i ζ)
    (w : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ = ∑ l, ∑ a, ϖ l a * k l a i ζ)
    (e : ∀ l a b, ∑ i ∈ W.index, T.total (fun ζ => |k l a i ζ - k l b i ζ| * ‖m i ζ‖) z ≤ ε l) :
    ∑ c : P → A, (∏ l, ϖ l (c l)) * ‖T.mixed (V c) m t z‖ ^ 2 - ‖T.mixed W m t z‖ ^ 2 ∈
      Icc (∑ c : P → A, (∏ l, ϖ l (c l)) * d2 (T.mixed (V c) m t z) (T.mixed W m t z) ^ 2) (∑ l, ε l ^ 2) := by
  refine Averages.random (G := fun l a y => ∑ i ∈ W.index, T.respond (k l a i) (m i) t z y) (H := fun y => W.price * y.height.toReal / exp (Z.pos z - t))
    p s (fun c => ?_) ?_ (fun l a => (Finset.sum_nonneg fun _ _ => T.total_nonneg (by simp) z).trans (e l a a)) fun l a b y y' => ?_
  · convert T.isAverage (V c) h t z with y
    rw [gain, index, price, Finset.sum_comm]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i x => by rw [funext (v c i x), T.respond_sum _ (fun _ => j ..) (h i)])
  · convert T.isAverage W h t z with y
    simp only [Finset.mul_sum, Finset.sum_comm (t := W.index)]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i x => ?_)
    have J (l a) := (j l a i).mul_left (.const (ϖ l a))
    rw [funext (w i x), T.respond_sum _ (fun l => Averages.confined_sum (J l)) (h i)]
    simp only [T.respond_sum _ (J _) (h i), respond_const_mul]
  · have := d2_nonneg y y'
    grw [← e l a b, Finset.sum_mul]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le_of_abs_le (T.respond_loads (j ..) (j ..) (h i) ..)

end GaussianFoundations.SlidingFunctions.Frobenius
