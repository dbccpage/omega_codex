import Gln.GaussianModel.FiniteCovers.Probes.Defs
import Gln.GaussianModel.FiniteCovers.Square.GoodPrimes
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Layers

noncomputable section
namespace FiniteCoverTheory.Probes.Layers
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs GaussianFoundations.Crossings MeasureTheory Set Filter Real
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {w r : ℕ} {a d h u x y z ξ ℓ : ℝ} {p : Nat.Primes} {v : L.Place}

theorem open_strip (n : 0 ≤ h) (ξ ℓ) : IsOpenProfile (strip h ξ ℓ : Z → ℝ) := isOpenProfile_band n
theorem strip_apply (z : Z) : strip h ξ ℓ z = if ξ < Z.pos z ∧ Z.pos z < ξ + ℓ then h else 0 := intervalSlab_apply
theorem mass_strip (n : 0 ≤ ℓ) : mass (strip h ξ ℓ : Z → ℝ) = h * ℓ := (mass_intervalSlab (by simpa)).trans (by ring)
theorem strip_add : (strip (x + y) ξ ℓ : Z → ℝ) = strip x ξ ℓ + strip y ξ ℓ := by ext; simp only [Pi.add_apply, strip_apply]; grind

theorem rk_strip (n : 0 ≤ h) (l : 0 ≤ ℓ) (m : h * ℓ < w) : rk (P.K w (strip h ξ ℓ)) = 1 - h * (ℓ / w) :=
  (P.M.rk_K (open_strip n ξ ℓ) (by rwa [mass_strip l])).trans (by rw [mass_strip l, mul_div_assoc])

theorem strip_anti (n : 0 ≤ x) (l : x ≤ y) : P.K w (strip y ξ ℓ) ≤ P.K w (strip x ξ ℓ) :=
  P.K_anti w (open_strip n ξ ℓ).profile (open_strip (n.trans l) ξ ℓ).profile fun z => by simp only [strip_apply]; grind

theorem bdl_K_strip (n : 0 ≤ h) : Bdl (P.K w (strip h ξ ℓ)) := P.isBundle_K w (square_finite_band _ n)

theorem exists_ht_strip : ∃ A ≥ 0, ∀ ⦃w : ℕ⦄ ⦃h ℓ : ℝ⦄ (ξ), 0 ≤ h → ℓ ∈ Icc 0 1 → h * ℓ < w → ht (P.K w (strip h ξ ℓ)) ≤ (h + h ^ 2) * (A * exp ξ) := by
  have o (ξ ℓ) := open_strip (Z := Z) zero_le_one ξ ℓ
  have b (ξ) := bdl_K_strip P (w := 2) (ξ := ξ) (ℓ := 1) zero_le_one
  have pos := ht_nonneg (b 0)
  refine ⟨4 * ht (P.K 2 (strip 1 0 1)), by positivity, fun w h ℓ ξ n l m => ?_⟩
  have unit (ξ) : ht (P.K 2 (strip 1 ξ 1)) = exp ξ * ht (P.K 2 (strip 1 0 1)) := by
    have := (P.M.ht_K_shift (w := 2) (o 0 1) (by simp [mass_strip, -zero_add]) (P.energy_ne_top.2 (square_finite_band _ zero_le_one)) (Z.real ξ)).2
    rw [show Z.shift (Z.real ξ) (strip 1 0 1) = strip 1 ξ 1 from shift_band_eq.trans (by simp [intervalSlab, add_comm])] at this
    simpa [Flow.exp] using this
  have f : P.Fin (strip 1 ξ ℓ) := square_finite_band _ zero_le_one
  have c := comass_nonneg f.profile; have e : 0 ≤ P.E (strip 1 ξ ℓ) := P.c.square.energy.nonneg f
  have k := ht_sup_le (b ξ) (b (ξ + ℓ - 1))
  rw [← P.K_inf two_pos (o _ _).profile (o _ _).profile (by
    have := mass_sup_add_inf (o ξ 1).profile (o (ξ + ℓ - 1) 1).profile
    simp only [mass_strip zero_le_one] at this; push_cast; linarith [mass_nonneg ((o ξ 1).inf (o (ξ + ℓ - 1) 1)).profile]),
    show (strip 1 ξ 1 ⊓ strip 1 (ξ + ℓ - 1) 1 : Z → ℝ) = strip 1 ξ ℓ by ext; simp only [Pi.inf_apply, strip_apply]; grind, unit ξ, unit (_ - _)] at k
  grw [show ξ + ℓ - 1 ≤ ξ by linarith [l.2]] at k
  have two := P.ht_K two_pos f (by rw [mass_strip l.1]; push_cast; linarith [l.2])
  rw [mass_strip l.1, Nat.cast_two] at two
  grw [← show comass (strip 1 ξ ℓ : Z → ℝ) + P.E (strip 1 ξ ℓ) ≤ 4 * ht (P.K 2 (strip 1 0 1)) * exp ξ by nlinarith [l.2]]
  have w0 : 0 < w := mod_cast (mul_nonneg n l.1).trans_lt m
  have w1 : (1 : ℝ) ≤ w := mod_cast w0
  have t := P.ht_K (ψ := strip h ξ ℓ) w0 (square_finite_band _ n) (by rwa [mass_strip l.1])
  rw [mass_strip l.1] at t
  conv_rhs at t => rw [show (strip h ξ ℓ : Z → ℝ) = h • strip 1 ξ ℓ by ext; simp [strip_apply], Plane.E, (f.smul n).2, comass_smul]
  refine le_of_mul_le_mul_left (t.trans_le ?_) (one_pos.trans_le w1)
  have := l.1
  have : 0 ≤ (h * ℓ * h + w * h ^ 2) * comass (strip 1 ξ ℓ : Z → ℝ) + w * h * P.E (strip 1 ξ ℓ) := by positivity
  linear_combination this + h ^ 2 * P.E (strip 1 ξ ℓ) * w1

structure Good (p : Nat.Primes) (v : L.Place) : Prop extends P.At p v where
  regular : RegularPlace v
  level_eq {r : ℕ} : r ≠ 0 → (P.c.κ v).real (level Z (r * log p)) = log p * P.c.ord p v

theorem ae_good (g : p ∈ P.good) : ∀ᵐ v ∂placesOver P.D p, Good P p v := by
  filter_upwards [P.ae_at g, ae_liesOver P.D p, (Integers.placesOver_ac P.D p).ae_le
    (ae_all_iff.2 fun j => ae_all_iff.2 (level_eq (j := j) P.c p))] with v a b c using ⟨a, b.regular, c _⟩

namespace Good
variable {P} (t : Good P p v)
include t

theorem real_Ioo (n : 0 < r) : (P.c.κ v).real (Z.pos ⁻¹' Ioo (r * log p - log p / 2) (r * log p + log p / 2)) = log p * P.D.ord p v := by
  refine (measureReal_congr (t.isOver.ae_mem.mono fun z k => propext ?_)).trans (t.ord_eq ▸ t.level_eq n.ne')
  have := t.isOver.length.short _ (div_mem k (t.stab_eq ▸ Subgroup.npow_mem_zpowers _ r))
  rw [Z.pos_div, Z.pos_pow, P.pos_θ] at this
  have := Crossings.log_pos p
  change _ ∧ _ ↔ _ = _; grind

theorem red_le (n : 0 ≤ u) (lt : u < y) (l : 0 ≤ ℓ) (m : y * ℓ < w) :
    letI red := redAt v ((y - u) * exp ξ * log p * P.D.ord p v)
    red (P.K w (strip y ξ ℓ)) ≤ red (P.K w (strip u (ξ + r * log p) ℓ)) := by
  have := sub_pos.2 lt; have := Crossings.log_pos p; have := t.ord_pos
  refine ReductionLE.le (t.crossing r (open_strip (n.trans lt.le) _ _) (open_strip n _ _) (by rwa [mass_strip l]) (by positivity) fun z => ?_) t.regular
    (by positivity)
  simp only [strip_apply, Z.pos_mul, Z.pos_pow, P.M.pos_frob, add_right_comm _ _ ℓ, add_lt_add_iff_right]
  split_ifs with i
  · intro; grw [Flow.exp, ← i.1]; simp
  · simp

theorem length_le (n : 0 < r) (pu : 0 ≤ u) (py : 0 ≤ y) (l : ℓ ∈ Icc 0 (1 / 4)) (m : mass (strip y ξ ℓ ⊔ strip u (ξ + r * log p) ℓ : Z → ℝ) < w)
    (big : exp ℓ * (y + u) < z) (pa : 0 < a) :
    a * (u * (ℓ / w) - exc (redAt v a (P.K w (strip y ξ ℓ))) (redAt v a (P.K w (strip u (ξ + r * log p) ℓ)))) ≤
      z * exp ξ * log p * P.D.ord p v * (u * (ℓ / w)) := by
  have f := (open_strip (Z := Z) py ξ ℓ).profile; have g := (open_strip (Z := Z) pu (ξ + r * log p) ℓ).profile
  have lp := log_two_gt_d9.trans_le (log_le_log two_pos (two_le p)); have := Crossings.log_pos p; have := t.ord_pos
  have w0 := (mass_nonneg (f.sup g)).trans_lt m; have e := P.width (w := w) (mod_cast w0)
  have : 0 < z := big.trans_le' (by positivity)
  have zero : P.c.crossTail (strip u (ξ + r * log p) ℓ) (strip y ξ ℓ) v (z * exp ξ * log p * P.D.ord p v) = 0 := by
    refine .trans ?_ (bound_disc (δ := ℓ / 2) (t := ξ + ℓ / 2) (r := log p / 2) (s := r * log p) (x := z / exp (ℓ / 2)) t.isOver.toIsLimit py pu
      (by linarith [l.2]) (by nlinarith [show (1 : ℝ) ≤ r from mod_cast n]) (by rwa [lt_div_iff₀' (exp_pos _), ← mul_assoc, ← exp_add, add_halves]))
    rw [t.real_Ioo n, crossTail_comm g f, exp_add]
    change P.c.crossTail (intervalSlab Z _ _ _) (intervalSlab Z _ _ _) _ _ = P.c.crossTail (intervalSlab Z _ _ _) (intervalSlab Z _ _ _) _ _
    congr 1 <;> [(congr 1 <;> ring); (congr 1 <;> ring); field_simp]
  have c := crossTo_eq (P.F w) g f (by rw [e, sup_comm]; exact m.le) pa.le v
  have k : crossTo P.c (strip u (ξ + r * log p) ℓ) (strip y ξ ℓ) v a ≤ z * exp ξ * log p * P.D.ord p v * mass (strip u (ξ + r * log p) ℓ : Z → ℝ) := by
    obtain i | i := le_total a (z * exp ξ * log p * P.D.ord p v)
    · exact c.trans_le ((sub_le_self _ (mul_nonneg (e ▸ w0.le) (excessUpToDepth_nonneg ..))).trans (mul_le_mul_of_nonneg_right i (mass_nonneg g)))
    · exact (crossLen_eq g f (crossTail_of_le g f zero i)).ge.trans (crossLen_le g f (by positivity) zero)
  rw [c, e, mass_strip l.1, SlidingFunctions.Curves.excTo_eq_locDist _ _ _ pa.le, t.regular.locDist_eq pa, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq] at k
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (k.trans_eq (by field_simp))) w0
  field_simp; ring

theorem step (X : L.Sub Unit) (n : 0 < r) (l : ℓ ∈ Icc 0 (1 / 4)) (px : 0 ≤ x) (pu : 0 ≤ u) (ua : u < a) (ay : a ≤ y) (yh : y ≤ h)
    (m : (x + y + u) * ℓ < w) (big : exp ℓ * (y + u) < z) :
    letI red (d) := redAt v ((d - u) * exp ξ * log p * P.D.ord p v)
    letI K (x) := P.K w (strip x ξ ℓ)
    letI c (x) := (h - u) * exc (red h (K x)) (red h X ⊔ red h (P.K w (strip u (ξ + r * log p) ℓ)))
    c x + (y - u) * (exc (red a (X ⊓ K x)) (red a (K (x + a))) - (a - u) * (ℓ / w)) ≤ c (x + y) + z * (u * (ℓ / w)) := by
  have f := open_strip (Z := Z) px ξ ℓ; have g := open_strip (Z := Z) pu (ξ + r * log p) ℓ
  have := Crossings.log_pos p; have := t.ord_pos
  have pos {c} (k : u < c) : 0 < (c - u) * exp ξ * log p * P.D.ord p v := by have := sub_pos.2 k; positivity
  have fit {c} (k : c ≤ x + y + u) : c * ℓ < w := (mul_le_mul_of_nonneg_right k l.1).trans_lt m
  have rank {c ξ} (n : 0 ≤ c) (k : c ≤ x + y + u) := rk_strip P (ξ := ξ) n l.1 (fit k)
  have wide {c} (n : 0 ≤ c) (k : c ≤ y) : mass (strip x ξ ℓ : Z → ℝ) + mass (strip c ξ ℓ ⊔ strip u (ξ + r * log p) ℓ : Z → ℝ) < w := by
    have := mass_sup_add_inf (open_strip n ξ ℓ).profile g.profile; simp only [mass_strip l.1] at this ⊢
    linarith [mass_nonneg ((open_strip n ξ ℓ).inf g).profile, fit (c := x + c + u) (by linarith)]
  set B := P.K w (strip x ξ ℓ + strip u (ξ + r * log p) ℓ)
  have rB : rk B = 1 - (x + u) * (ℓ / w) := by
    have e := mass_add f.profile g.profile; simp only [mass_strip l.1, ← add_mul] at e
    exact (P.M.rk_K (f.add g) (e.trans_lt (fit (by linarith)))).trans (by rw [e, mul_div_assoc])
  have same {c d} (n : 0 ≤ c) (k : c ≤ y) (q : 0 < d) : exc (redAt v d (P.K w (strip (x + c) ξ ℓ))) (redAt v d B) =
      exc (redAt v d (P.K w (strip c ξ ℓ))) (redAt v d (P.K w (strip u (ξ + r * log p) ℓ))) := by
    have e : Integers.locDist v d (P.K w _) B = Integers.locDist v d (P.K w _) (P.K w _) := t.locDist_add (open_strip n ξ ℓ) g f (wide n k) q
    simp only [← strip_add, t.regular.locDist_eq q, dist_eq_two_mul_excess, Spec.rk_eq] at e
    rw [rB, rank, rank, rank] at e <;> linarith
  have cross {c} (q : u < c) (k : c ≤ y) : ReductionLE v ((c - u) * exp ξ * log p * P.D.ord p v) (P.K w (strip (x + c) ξ ℓ)) B := by
    rw [t.regular.reductionLE_iff_redAt_le (pos q), ← excess_eq_zero₂, same (by linarith) k (pos q), excess_eq_zero₂]
    exact t.red_le pu q l.1 (fit (by linarith))
  have uy := ua.trans_le ay; have py := pu.trans uy.le
  have key := SlidingFunctions.Cells.layer_step (X := X ⊓ P.K w (strip x ξ ℓ)) (Δ := (h - u) * exp ξ * log p * P.D.ord p v)
    (W := redAt v _ X ⊔ redAt v _ (P.K w (strip u (ξ + r * log p) ℓ))) t.regular (pos ua) (by gcongr) (by gcongr) inf_le_right
    (P.K_anti w f.profile (f.add g).profile (le_add_of_nonneg_right g.nonneg)) (strip_anti P px (le_add_of_nonneg_right py)) (cross ua ay)
    (cross uy le_rfl) (le_sup_of_le_left ((redAt _ _).mono inf_le_left))
    (le_sup_of_le_right ((redAt _ _).mono (P.K_anti w g.profile (f.add g).profile (le_add_of_nonneg_left f.nonneg))))
  have c := t.length_le (ξ := ξ) (w := w) n pu py l (by linarith [wide py le_rfl, mass_nonneg f.profile]) big (pos (uy.trans_le yh))
  rw [← same py le_rfl (pos (uy.trans_le yh)), exc, Spec.rk_eq, rB] at c
  rw [rB, rank px (by linarith), rank (c := x + a) (by linarith) (by linarith)] at key
  refine le_of_mul_le_mul_left (a := exp ξ * log p * P.D.ord p v) ?_ (by positivity)
  linear_combination key + c

end Good
end FiniteCoverTheory.Probes.Layers
