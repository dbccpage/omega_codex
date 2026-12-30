import Gln.GaussianModel.FiniteCovers.Shadows.Products.SlopeAdditivity
import Gln.GaussianModel.Foundations.Motives.Ramps.Sheaf

noncomputable section
namespace FiniteCoverTheory.Shadows.Products
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Finset
variable {L : Lin} [World L] {J V : L.Div} {k k' : ℝ} {a b : ℕ}

theorem multiple_nonneg (k0 : 0 ≤ k) (h : 0 ≤ V) : 0 ≤ k • V := fun p => mul_nonneg k0 (h p)

theorem sum_reverse (f : ℕ → ℝ) : ∑ j ∈ Icc 1 b, f j = ∑ k ∈ range b, f (b - k) := by
  refine sum_nbij' (b - ·) (b - ·) ?_ ?_ ?_ ?_ fun i h => congrArg f ?_ <;> grind

variable [Sheaves L] {S : Set Site} {F G : L.Sheaf Unit} {N M : ℕ → L.Sheaf Unit} {X : L.Sub Unit}

theorem loss_eq (j : 0 ≤ J) (l : F ≤ ideal J) (x : Bdl X) (e : G ⊓ ideal J = sheaf X ⊓ ideal J) :
    loss J F X = loss J F ⊤ - len (ideal J) (F ⊔ G) := by
  have h := height_sup_add_inf F (sheaf X ⊓ ideal J)
  rw [height_twist j x, inf_left_comm, inf_eq_left.2 l] at h
  rw [loss_top, len_eq, inf_comm, sup_inf_assoc_of_le _ l, e, height_ideal j, loss]; linarith

theorem loss_top_eq (j : 0 ≤ J) (l : F ≤ ideal J) : loss J F ⊤ = len (ideal J) F := by rw [loss_top, len_of_ge l, height_ideal j]

def sheafChainRamp (V : L.Div) (b : ℕ) (M : ℕ → L.Sheaf Unit) : L.Sheaf Unit := (range (b + 1)).sup fun k => ideal ((k : ℝ) • V) * M (b - k)

theorem ideal_mul_le_sheafChainRamp {k : ℕ} (l : k ≤ b) : ideal ((k : ℝ) • V) * M (b - k) ≤ sheafChainRamp V b M := le_sup_of_le (mem_range_succ_iff.2 l) le_rfl

theorem ideal_add_smul_le_ramp (j : 0 ≤ J) (v : 0 ≤ V) (z : M 0 = ideal J) : ideal (J + (b : ℝ) • V) ≤ sheafChainRamp V b M := by
  refine le_trans ?_ (ideal_mul_le_sheafChainRamp le_rfl)
  rw [Nat.sub_self, z, mul_comm, ideal_add j (multiple_nonneg b.cast_nonneg v)]

theorem sheafChainRamp_le_ideal (anti : Antitone M) (z : M 0 = ideal J) : sheafChainRamp V b M ≤ ideal J :=
  Finset.sup_le fun _ _ => (smul_le_self ..).trans (z ▸ anti (Nat.zero_le _))

theorem lies_ramp_of_forall (h : ∀ j, Lies S (M j)) : Lies S (sheafChainRamp V b M) := (Lies S).finsetSup fun _ _ => Lies.mul (lies_ideal _) (h _)

theorem ramp_mul_ramp_le (v : 0 ≤ V) {Q : ℕ → L.Sheaf Unit} (n : ∀ i, Lies S (N i)) (m : ∀ i, Lies Sᶜ (M i)) (ln : ∀ i, N i ≤ ideal J) (lm : ∀ i, M i ≤ ideal J)
    (h : ∀ i ≤ a, ∀ j ≤ b, N i ⊓ M j ≤ Q (i + j)) : sheafChainRamp V a N * sheafChainRamp V b M ≤ ideal J * sheafChainRamp V (a + b) Q := by
  refine RampLaws.sup_mul_sup_le (fun _ => Lies.mul (lies_ideal _) (n _)) (fun _ => Lies.mul (lies_ideal _) (m _)) fun i hi j hj => ?_
  rw [mem_range_succ_iff] at hi hj
  refine le_trans ?_ (Apart.mul_le_mul_right Apart.ideal_left (ideal_mul_le_sheafChainRamp (add_le_add hi hj)))
  rw [mul_mul_mul_comm, mul_left_comm (ideal J), Nat.cast_add, add_smul, ← ideal_add (multiple_nonneg i.cast_nonneg v) (multiple_nonneg j.cast_nonneg v),
    show a + b - (i + j) = a - i + (b - j) by omega]
  refine Apart.mul_le_mul_right Apart.ideal_left (le_trans ?_ (Apart.mul_le_mul_right Apart.ideal_left (h _ (Nat.sub_le ..) _ (Nat.sub_le ..))))
  rw [Apart.mul_inf Apart.ideal_left Apart.ideal_left, mul_comm (ideal J)]
  exact le_inf (Apart.mul_le_mul_right Apart.ideal_right (lm _)) (Apart.mul_le_mul_left Apart.ideal_left (ln _))

variable [Places L]

def layer (J V : L.Div) (k : ℝ) (F : L.Sheaf Unit) : ℝ :=
  ∫ v, (order V v - (lenTo F v (order J v + (k + 1) * order V v) - lenTo F v (order J v + k * order V v)))

theorem integrable_len (k : ℝ) : Integrable fun v => lenTo F v (order J v + k * order V v) :=
  integrable_lenTo F ((integrable_order J).add ((integrable_order V).const_mul k))

theorem layer_le (p : 0 ≤ k) (p' : 0 ≤ k')
    (h : ∀ᵐ v, ∀ y ∈ Set.Ioo 0 (order V v), tail F v (order J v + k * order V v + y) ≤ tail G v (order J v + k' * order V v + y)) :
    layer J V k F ≤ layer J V k' G := by
  have i {F : L.Sheaf Unit} {v x w} : IntervalIntegrable (fun y => tail F v (x + y)) volume 0 w :=
    Antitone.intervalIntegrable fun _ _ l => antitone_tail F v (by linarith)
  have e {k : ℝ} (p : 0 ≤ k) (F : L.Sheaf Unit) v : order V v - (lenTo F v (order J v + (k + 1) * order V v) - lenTo F v (order J v + k * order V v)) =
      ∫ y in 0..order V v, tail F v (order J v + k * order V v + y) := by
    have l := le_add_of_nonneg_right (a := order J v + k * order V v) (order_nonneg V v)
    rw [add_one_mul, ← add_assoc, lenTo_sub _ _ (add_nonneg (order_nonneg ..) (mul_nonneg p (order_nonneg ..))) l, ← intervalIntegral.integral_of_le l,
      intervalIntegral.integral_sub (by simp) (antitone_tail F v).intervalIntegrable]
    simp
  refine integral_mono_ae ((integrable_order V).sub ((integrable_len _).sub (integrable_len _)))
    ((integrable_order V).sub ((integrable_len _).sub (integrable_len _))) (h.mono fun v h => ?_)
  simpa only [e p, e p'] using intervalIntegral.integral_mono_on_of_le_Ioo (order_nonneg V v) i i h

variable (j : 0 ≤ J) (v : 0 ≤ V)
include j v

theorem len_eq_sum (l : ideal (J + (b : ℝ) • V) ≤ F) : len (ideal J) F = ∑ k ∈ range b, layer J V k F := by
  have e (k : ℕ) : ∫ v, lenTo F v (order J v + k * order V v) = len F (ideal (J + (k : ℝ) • V)) := by
    have p := multiple_nonneg k.cast_nonneg v
    refine (lenMod_congr ?_ F).trans (by simpa using lenMod_order (add_nonneg j p) F)
    filter_upwards [order_add j p, order_smul v k.cast_nonneg] with w h h'
    rw [h, h']
  have d (k : ℕ) : layer J V k F = ddeg V - (len F (ideal (J + ((k + 1 : ℕ) : ℝ) • V)) - len F (ideal (J + (k : ℝ) • V))) := by
    rw [← e, ← e, ← integral_sub (integrable_len _) (integrable_len _), ← integral_order v, Nat.cast_succ]
    exact integral_sub (integrable_order V) ((integrable_len _).sub (integrable_len _))
  rw [sum_congr rfl fun k _ => d k, sum_sub_distrib, sum_range_sub fun k : ℕ => len F (ideal (J + (k : ℝ) • V)), len_of_ge l,
    height_ideal (add_nonneg j (multiple_nonneg b.cast_nonneg v)), len_swap, height_ideal j]
  simp; ring

theorem len_ramp_sup_le_sum_layer (z : M 0 = ideal J) (b) (G : L.Sheaf Unit) : len (ideal J) (sheafChainRamp V b M ⊔ G) ≤ ∑ i ∈ Icc 1 b, layer J V 0 (M i ⊔ G) := by
  rw [len_eq_sum j v (le_sup_of_le_left (ideal_add_smul_le_ramp j v z)), sum_reverse]
  refine sum_le_sum fun k m => layer_le k.cast_nonneg le_rfl ((ae_hasOrder v).mono fun w o y h => ?_)
  have l : ideal ((k : ℝ) • V) • (M (b - k) ⊔ G) ≤ sheafChainRamp V b M ⊔ G := by
    rw [Apart.smul_sup Apart.ideal_left Apart.ideal_left]
    exact sup_le_sup (ideal_mul_le_sheafChainRamp (mem_range.1 m).le) (smul_le_self ..)
  have o := o.smul k.cast_nonneg
  refine (tail_anti l ..).trans_eq ?_
  rw [o.tail_smul _ (by linarith [order_nonneg J w, o.nonneg, h.1]), ite_eq_right (by linarith [order_nonneg J w, h.1])]
  congr 1; ring

theorem sum_layer_le_len_ramp_sup (anti : Antitone M) (z : M 0 = ideal J) {n : ℝ} (le : b ≤ n) (G : L.Sheaf Unit) :
    ∑ i ∈ Icc 1 b, layer J V n (M i ⊔ G) ≤ len (ideal J) (sheafChainRamp V b M ⊔ G) := by
  rw [len_eq_sum j v (le_sup_of_le_left (ideal_add_smul_le_ramp j v z)), sum_reverse]
  refine sum_le_sum fun k m => layer_le (b.cast_nonneg.trans le) k.cast_nonneg ?_
  filter_upwards [ae_hasOrder j, ae_hasOrder v] with w o o' y h
  have l : sheafChainRamp V b M ⊔ G ≤ M (b - k) ⊔ G ⊔ ideal (J + (k + 1 : ℝ) • V) := by
    refine sup_le (Finset.sup_le fun i _ => ?_) (le_sup_of_le_left le_sup_right)
    obtain c | c := le_or_gt i k
    · exact le_sup_of_le_left (le_sup_of_le_left ((smul_le_self ..).trans (anti (by omega))))
    · rw [ideal_add j (multiple_nonneg (by positivity) v), mul_comm]
      exact le_sup_of_le_right ((Apart.mul_le_mul_left Apart.ideal_right (z ▸ anti (Nat.zero_le _))).trans
        (Apart.mul_le_mul_right Apart.ideal_left (RampLaws.ideal_smul_anti v (mod_cast c))))
  refine le_trans ?_ (tail_anti l ..)
  rw [tail_sup Apart.ideal_right, (o.add (o'.smul (c := k + 1) (by positivity))).tail_ideal (by linarith [o.nonneg, (o'.smul k.cast_nonneg).nonneg, h.1]),
    ite_eq_left (by linarith [h.2]), mul_one]
  exact antitone_tail _ _ (by linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (mem_range.1 m).le).trans le) o'.nonneg])

end FiniteCoverTheory.Shadows.Products
