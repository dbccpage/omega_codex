import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.FiniteCovers.Shadows.Products.SheafChainRamp

noncomputable section
namespace FiniteCoverTheory.Shadows.Probe
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Probe L Z)

def total (U : Set Z) (s t : ℝ) (F : L.Sheaf Unit) : ℝ := ∫ v in P.ζ ⁻¹' U, P.layerCorank s t F v ∂P.μ

structure IsChain (S : Set Site) (N : ℕ → L.Sheaf Unit) : Prop where
  anti : Antitone N
  zero : N 0 = ideal P.J
  lies (j) : Lies S (N j)

def _root_.FiniteCoverTheory.Shadows.sumStep {α : Type*} [Lattice α] [OrderBot α] (a b : ℕ) (N M : ℕ → α) (u : ℕ) : α :=
  {p ∈ range (a + 1) ×ˢ range (b + 1) | u ≤ p.1 + p.2}.sup fun p => N p.1 ⊓ M p.2

open Products GaussianFoundations.Motives in
private theorem exists_parts {U : Set Z} {t δ : ℝ} (u : MeasurableSet U) (pos : 0 < t) (small : 0 < δ) : ∃ (n : ℕ) (V : Fin n → L.Div),
    (∀ l, 0 ≤ V l) ∧ (∀ {c : ℝ}, 0 ≤ c → ∀ {l T}, l ∉ T → ddeg (c • V l ⊓ ∑ i ∈ T, c • V i) = 0) ∧ (∀ l, ddeg (V l) ≤ δ) ∧
      ∑ l, ddeg (V l) = t * P.μ.real (P.ζ ⁻¹' U) ∧ ∀ k F, ∑ l, layer P.J (V l) k F = t * P.total U (1 + k * t) t F := by
  obtain ⟨n, f, mf, fine⟩ := P.fine (div_pos small pos)
  have m l := u.inter (mf (measurableSet_singleton l))
  choose V p e using fun l => P.part (m l)
  have q l := multiple_nonneg pos.le (p l)
  have o l : ∀ᵐ v, order (t • V l) v = t * (P.ζ ⁻¹' (U ∩ f ⁻¹' {l})).indicator (order P.J) v := by
    filter_upwards [e l, order_smul (p l) pos.le] with v a b; rw [b, a]
  have d l : ddeg (t • V l) = t * P.μ.real (P.ζ ⁻¹' (U ∩ f ⁻¹' {l})) := by
    rw [map_smul, ← integral_order (p l), integral_congr_ae (e l), ← integral_indicator_one (P.measurable (m l)), integral_weight]
    simp only [← Set.indicator_mul_right _ (order P.J), Pi.one_apply, mul_one, smul_eq_mul]
  have sum v : ∑ l, (P.ζ ⁻¹' (U ∩ f ⁻¹' {l})).indicator (order P.J) v = (P.ζ ⁻¹' U).indicator (order P.J) v := by
    classical by_cases h : P.ζ v ∈ U <;> simp [Set.indicator_apply, h]
  refine ⟨n, (t • V ·), q, fun {c} c0 l T new => ?_, fun l => ?_, ?_, fun k F => ?_⟩
  · have r := le_inf (multiple_nonneg c0 (q l)) (Finset.sum_nonneg (s := T) fun i _ => multiple_nonneg c0 (q i))
    rw [← integral_order r]; apply integral_eq_zero_of_ae
    filter_upwards [ae_all_iff.2 o, ae_all_iff.2 fun l => ae_hasOrder (q l), ae_hasOrder r] with v o h k
    refine le_antisymm ?_ k.nonneg
    rw [k.unique (((h l).smul c0).inf (.sum fun i _ => (h i).smul c0))]
    by_cases z : f (P.ζ v) = l
    · exact min_le_of_right_le (sum_eq_zero fun i m => by rw [o, Set.indicator_of_notMem (by grind)]; simp).le
    · exact min_le_of_left_le (by rw [o, Set.indicator_of_notMem (by grind)]; simp)
  · rw [d, ← le_div_iff₀' pos]; exact (measureReal_mono fun _ h => h.2).trans (fine l)
  · simp only [← integral_order (q _)]
    rw [← integral_finsetSum _ fun _ _ => integrable_order _, ← integral_indicator_one (P.measurable u), integral_weight, ← integral_const_mul]
    refine integral_congr_ae ((ae_all_iff.2 o).mono fun v o => ?_)
    simp only [o, ← mul_sum, sum, ← Set.indicator_mul_right _ (order P.J), Pi.one_apply, mul_one]
  · unfold Products.layer total
    rw [← integral_finsetSum, ← integral_indicator (P.measurable u), integral_weight, ← integral_const_mul]
    swap; exact fun _ _ => (integrable_order _).sub ((integrable_len _).sub (integrable_len _))
    refine integral_congr_ae ((ae_all_iff.2 o).mono fun v o => ?_)
    simp only [o]
    rw [sum_eq_single (f (P.ζ v)) (fun l _ h => by rw [Set.indicator_of_notMem (by grind)]; simp) (by simp)]
    by_cases h : P.ζ v ∈ U
    · rw [Set.indicator_of_mem (by grind), Set.indicator_of_mem (by grind), layerCorank_eq]
      obtain z | z := eq_or_ne (order P.J v) 0
      · simp [z]
      · rw [show (1 + k * t + t) * order P.J v = order P.J v + (k + 1) * (t * order P.J v) by ring,
          show (1 + k * t) * order P.J v = order P.J v + k * (t * order P.J v) by ring, ← mul_assoc t, mul_sub, mul_div_cancel₀ _ (mul_ne_zero pos.ne' z)]
        simp
    · simp [h]

open Products in
theorem products {U : Set Z} {S : Set Site} {N M : ℕ → L.Sheaf Unit} {Y : L.Sub Unit} {t R s c e : ℝ} (a b : ℕ) (u : MeasurableSet U)
    (n : P.IsChain S N) (m : P.IsChain Sᶜ M) (pos : 0 < t) (price : 1 ≤ R) (y : Bdl Y) (flat : ∀ X, On S X → rk (Y ⊓ X) ≤ rk Y * rk X + s)
    (h : ∀ X, Bdl X → c * rk X - e ≤
      ∑ j ∈ Icc 1 b, (P.total U (1 + (a + b) * t) t (M j) - P.total U 1 t (M j ⊔ sheaf X)) + R * ht X / t) :
    c * rk Y - e - a * s * P.μ.real (P.ζ ⁻¹' U) ≤ (1 - rk Y) * ∑ j ∈ Icc 1 a, P.total U 1 t (N j) + ∑ j ∈ Icc 1 b, P.total U 1 t (M j) -
      ∑ j ∈ Icc 1 (a + b), P.total U (1 + (a + b) * t) t (sumStep a b N M j ⊔ sheaf Y) + R * ht Y / t := by
  refine le_of_forall_pos_le_add fun ε small => ?_
  have r := one_pos.trans_le price
  obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt (a := (R⁻¹ * t * ε / 2) ^ 2) (by positivity) (b ^ 2 * (t * P.μ.real (P.ζ ⁻¹' U)))
  obtain ⟨_, V, v, apart, fine, mass, sum⟩ := P.exists_parts u pos d0
  have lat {S N} (n : P.IsChain S N) (a : ℕ) : Lattices P.J V a S fun l => sheafChainRamp (V l) a N :=
    ⟨P.nonneg, v, apart, a.cast_nonneg, fun l => ideal_add_smul_le_ramp P.nonneg (v l) n.zero, fun _ => sheafChainRamp_le_ideal n.anti n.zero, fun _ => lies_ramp_of_forall n.lies⟩
  have le {S N} (n : P.IsChain S N) i : N i ≤ ideal P.J := n.zero ▸ n.anti (Nat.zero_le i)
  have up {N : ℕ → _} (z : N 0 = ideal P.J) a G : ∑ l, Sheaf.len (ideal P.J) (sheafChainRamp (V l) a N ⊔ G) ≤ t * ∑ j ∈ Icc 1 a, P.total U 1 t (N j ⊔ G) := by
    refine (sum_le_sum fun l _ => len_ramp_sup_le_sum_layer P.nonneg (v l) z a G).trans_eq ?_
    rw [sum_comm]; simp [sum, mul_sum]
  have down {N : ℕ → _} (anti : Antitone N) (z : N 0 = ideal P.J) {k} (l : k ≤ a + b) G :
      t * ∑ j ∈ Icc 1 k, P.total U (1 + (a + b) * t) t (N j ⊔ G) ≤ ∑ l, Sheaf.len (ideal P.J) (sheafChainRamp (V l) k N ⊔ G) := by
    refine (sum_le_sum fun i _ => sum_layer_le_len_ramp_sup P.nonneg (v i) anti z (n := a + b) (mod_cast l) G).trans_eq' ?_
    rw [sum_comm]; simp [sum, mul_sum]
  have top {S N} (n : P.IsChain S N) a : ∑ l, loss P.J (sheafChainRamp (V l) a N) ⊤ ≤ t * ∑ j ∈ Icc 1 a, P.total U 1 t (N j) := by
    simpa [loss_top_eq P.nonneg (sheafChainRamp_le_ideal n.anti n.zero)] using up n.zero a ⊥
  have scale (x y z : ℝ) : x ≤ y + R * z / t ↔ R⁻¹ * t * x ≤ z + R⁻¹ * (t * y) := by
    rw [← mul_le_mul_iff_right₀ (show 0 < R⁻¹ * t by positivity)]; congr! 1; field_simp; ring
  have key := (lat n a).le_loss_mul (lat m b) (p := R⁻¹) (w := R⁻¹ * t * c) (e := R⁻¹ * t * e) (η := R⁻¹ * t * ε / 2) (by positivity)
    (inv_le_one_of_one_le₀ price) (by positivity) (by
      refine le_trans ?_ d.le
      rw [← mass, mul_assoc, sum_mul, mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [mul_pow, sq (ddeg _)]; gcongr; exacts [Divisors.degree_nonneg _ _ (v l), fine l]) y flat fun X x => by
      have i := down m.anti m.zero (Nat.le_add_left b a) ⊥
      have j := (scale ..).1 (h X x)
      simp only [loss_eq P.nonneg (sheafChainRamp_le_ideal m.anti m.zero) x rfl]
      simp only [loss_top_eq P.nonneg (sheafChainRamp_le_ideal m.anti m.zero), sum_sub_distrib, sup_bot_eq] at i j ⊢
      linarith [mul_le_mul_of_nonneg_left (add_le_add i (up m.zero b (sheaf X))) (inv_nonneg.2 r.le)]
  have anti : Antitone (sumStep a b N M) := fun i j l => sup_mono (monotone_filter_right _ fun _ _ => l.trans)
  have mem i (hi : i ≤ a) j (hj : j ≤ b) : N i ⊓ M j ≤ sumStep a b N M (i + j) := le_sup_of_le (b := (i, j)) (by simp; omega) le_rfl
  have zero : sumStep a b N M 0 = ideal P.J :=
    le_antisymm (Finset.sup_le fun _ _ => inf_le_left.trans (le n _)) (by simpa [n.zero, m.zero] using mem 0 a.zero_le 0 b.zero_le)
  have mul l : loss (P.J + P.J) (sheafChainRamp (V l) a N * sheafChainRamp (V l) b M) Y ≤
      loss P.J (sheafChainRamp (V l) a N) ⊤ + loss P.J (sheafChainRamp (V l) b M) ⊤ - Sheaf.len (ideal P.J) (sheafChainRamp (V l) (a + b) (sumStep a b N M) ⊔ sheaf Y) := by
    have q := (lat n a).mul (lat m b)
    have i := len_anti_right (F := ideal (P.J + P.J)) (sup_le_sup_right (ramp_mul_ramp_le (v l) n.lies m.lies (le n) (le m) mem) (ideal P.J * sheaf Y))
      (by simp [sat_eq_top (q.lo l)])
    nth_rw 1 [ideal_add P.nonneg P.nonneg] at i
    rw [← Apart.mul_sup Apart.ideal_left Apart.ideal_left, len_mul_right Apart.ideal_left Apart.ideal_left
      (by simp [sat_eq_top (ideal_add_smul_le_ramp P.nonneg (v l) zero)]), sat_ideal] at i
    rw [loss_eq (G := ideal P.J * sheaf Y) q.base (q.hi l) y
      (by rw [mul_sheaf Apart.ideal_left, inf_comm (ideal _), inf_assoc, inf_eq_right.2 (ideal_anti (le_add_of_nonneg_right P.nonneg))])]
    simp only [loss_top, height_mul (Lies.apart_compl (lies_ramp_of_forall n.lies) (lies_ramp_of_forall m.lies)), sat_eq_top ((lat n a).lo l), sat_eq_top ((lat m b).lo l),
      rk_top, Nat.card_unique, Nat.cast_one, map_add] at i ⊢
    linarith
  have mul := sum_le_sum (s := univ) fun l _ => mul l
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, mass] at key mul
  rw [add_right_comm, scale]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add mul (down anti zero le_rfl (sheaf Y)))
    (add_le_add (top m b) (mul_le_mul_of_nonneg_left (top n a) (sub_nonneg.2 (rk_le_one Y))))) (inv_nonneg.2 r.le)]

end FiniteCoverTheory.Shadows.Probe
