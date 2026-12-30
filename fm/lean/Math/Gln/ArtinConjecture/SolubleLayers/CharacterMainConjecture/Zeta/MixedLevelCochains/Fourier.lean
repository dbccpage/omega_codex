import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Congruences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.NoebelingProjectivity

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField Filter Module HeckeSeries₂
open scoped BigOperators
variable {K Y : Type} [Field K] [NumberField K] [Zero Y] {V Mx : Set (Pl K)} {c x : K} {p N : ℕ} [hp : Fact p.Prime]
  {φ : K × UnitsAt V → Y}

theorem periodicBoundedSupport_of_isTest (h : IsTest V Mx N φ) : KoszulCochains.IsPeriodicBoundedSupport V Mx N Vᶜ φ := by
  obtain ⟨M, h0, h1, h2, h3⟩ := h
  obtain ⟨m, hm⟩ : IsUnit (M : K) := .mk0 _ (mod_cast h0.ne')
  simp only [Near, ← hm, KoszulCochains.val_eq m] at h1 h2 h3
  refine ⟨⟨KoszulCochains.lv m, fun ⟨⟨x, y⟩, x', y'⟩ r => r.2.elim (h2 _ _ _ _ r.1) ?_⟩, 0 - KoszulCochains.lv m,
    fun z h => KoszulCochains.le_mul.1 fun v hv => by simpa using h1 _ _ h v hv⟩
  rintro ⟨t, ht, rfl : y = y' * _⟩
  exact (h3 x y' t ht).trans (h2 _ _ _ _ r.1 (by simp))

theorem finite_range (h : IsTest V Mx N φ) : (Set.range φ).Finite := by
  obtain ⟨M, h0, h1, h2, -⟩ := h
  obtain ⟨Q, _, f, -, hf⟩ := exists_code_nat Vᶜ (mul_pos h0 h0).ne'
  obtain ⟨R, _, g, -, hg⟩ := exists_code_nat V h0.ne'
  simp only [Near, sub_zero, Nat.cast_one] at h1
  refine ((finite_of_code (fun z : K × UnitsAt V => (f (M * z.1), g z.2.1)) fun a ha b hb e => ?_).insert 0).subset
    (Function.range_subset_insert_image_support φ)
  have := hf (h1 _ _ ha) (h1 _ _ hb) (congrArg Prod.fst e)
  rw [← mul_sub, Nat.cast_mul, dividesAt_mul_left_iff (mod_cast h0.ne')] at this
  exact h2 _ _ _ _ this (hg (.unit _) (.unit _) (congrArg Prod.snd e))

theorem eventually_test (h : IsTest V Mx N φ) (W) : ∀ᶠ j : ℕ in atTop, IsTest V W j.factorial φ := by
  obtain ⟨M, h0, h1, h2, -⟩ := h
  exact eventually_atTop.2 ⟨M ^ finrank ℚ K, fun j hj => ⟨M, h0, h1, h2, fun x y z _ => h2 _ _ _ _ (by simp [Near])
    (one_eq.1 (QuotientGroup.mk_mul_of_mem y (pow_mem h0.ne' (Nat.factorial_dvd_factorial hj) z)))⟩⟩

theorem exists_add (ne : V.Nonempty) (y : UnitsAt V) (h : ∀ v ∈ V, v.valuation K x < 1) : ∃ z : UnitsAt V, z.1 = y.1 + x := by
  have (v : Pl K) (m : v ∈ V) : v.valuation K (y.1 + x) = 1 :=
    (Valuation.map_add_eq_of_lt_left _ ((h v m).trans_eq (y.2 v m).symm)).trans (y.2 v m)
  exact ⟨⟨.mk0 (y.1 + x) fun e => by simpa [e] using this _ ne.some_mem, this⟩, rfl⟩

theorem mixed_period (hV : V.Finite) (ne : V.Nonempty) (lt : ∀ v ∈ V, v.valuation K p < 1) (N0 : N ≠ 0) (h : IsTest V Mx N φ) :
    ∃ M : K, M ≠ 0 ∧ ∀ x y, ∀ z ∈ one V (N * (N * p)), DividesAt (V \ Mx) M (z.1 - 1) → φ (x, y * z) = φ (x, y) := by
  obtain ⟨M, h0, -, h2, h3⟩ := h
  have n0 : (N : K) ≠ 0 := mod_cast N0
  refine ⟨N * M, by simp [N0, h0.ne'], fun x y z z1 z2 => ?_⟩
  have (j : ℕ) : ∃ w : UnitsAt V, φ (x, y * w) = φ (x, y * z) ∧ DividesAt V ((z.1 - 1) * p ^ j) (w.1 - 1) := by
    induction j with
    | zero => exact ⟨z, rfl, by simp [DividesAt.rfl]⟩
    | succ j ih =>
      obtain ⟨w, e, d⟩ := ih
      obtain ⟨a, ha⟩ : (N : K) ∣ w.1 - 1 := n0.isUnit.dvd
      rw [ha] at d
      have d' := (DividesAt.rfl.dividesAt_mul_right (by simpa using DividesAt.nat (V := V) (p ^ j))).trans d
      have a1 := (dividesAt_mul_left_iff n0).1 (DividesAt.trans z1 d')
      have a2 := (DividesAt.rfl.dividesAt_mul_left (.nat N)).trans a1
      obtain ⟨t, ht : (t.1 : K) = 1 + a⟩ := exists_add ne 1 fun v m => (a2 v m).trans_lt (lt v m)
      have bin (n : ℕ) : DividesAt V (a * a) (t.1 ^ n - 1 - n * a) := by
        induction n with
        | zero => simp
        | succ n ih => convert (ih.dividesAt_mul_right (.unit t)).add (DividesAt.rfl.dividesAt_mul_right (.nat n)) using 1; rw [ht]; push_cast; ring
      refine ⟨w / t ^ N, ?_, (QuotientGroup.eq_iff_div_mem (N := one V _)).1 (one_eq.2 ?_).symm⟩
      · rw [← h3 x _ t, mul_assoc, div_mul_cancel, e]
        rw [Near, ht, add_sub_cancel_left]
        exact (dividesAt_mul_left_iff n0).1 (z2.trans fun v m => d' v m.1)
      · convert ((d.mul (.rfl (c := (p : K)))).trans (mul_right_comm (N : K) p a ▸ a1.mul .rfl)).trans (bin N) using 1
        · ring
        · simp [← ha]
  obtain ⟨j, hj⟩ := exists_dividesAt_pow hV lt (c := (M : K)) (mod_cast h0.ne')
  obtain ⟨w, e, d⟩ := this j
  exact e ▸ h2 _ _ _ _ (by simp [Near]) (one_eq.1 (QuotientGroup.mk_mul_of_mem (s := one V M) y
    ((hj.dividesAt_mul_left (((DividesAt.nat N).dividesAt_mul_right ((DividesAt.nat N).dividesAt_mul_right (.nat p))).trans z1)).trans d)))

def ft (f : UnitsAt V → ℂ) (x : K) : ℂ := mean fun y => f y * psi V (x / y.1)

variable {f g : UnitsAt V → ℂ}

theorem fourier_const_mul (r : ℂ) : ft (fun y => r * f y) x = r * ft f x := by simp only [ft, mul_assoc, mean_const_mul]

theorem fourier_eq_zero_of_forall_eq_zero (h : ∀ y, f y = 0) : ft f x = 0 := by simpa [funext h] using fourier_const_mul (f := f) (x := x) 0

theorem fourier_one_zero : ft (fun _ : UnitsAt V => 1) 0 = 1 :=
  (mean_eq (1 : _ →* Unit) (fun _ => ⟨1, rfl⟩) (fun _ => 1) (by simp [psi_eq_one])).trans (by simp)

variable (hV : V.Finite)
include hV

theorem periods_inf_le_periods_mul_psi (h : DividesAt V 1 (x * c)) : periods f ⊓ one V c ≤ periods fun y => f y * psi V (x / y.1) := fun z hz y => by
  refine congrArg₂ (· * ·) (hz.1 y) ?_
  have := h.trans (DividesAt.rfl.mul (dividesAt_inv_sub_inv_iff.2 (one_eq.1 (QuotientGroup.mk_mul_of_mem y hz.2))))
  rw [← mul_one (psi V (x / y.1)), ← psi_eq_one fun v m => (this v m).trans (map_one _).le, ← psi_add hV]
  congr 1; ring

theorem finiteIndex_periods_mul_psi (h : (periods f).FiniteIndex) (x : K) : (periods fun y => f y * psi V (x / y.1)).FiniteIndex := by
  obtain ⟨D, ne, i⟩ := exists_den fun _ : Unit => x
  have := finiteIndex V (c := (D : K)) (mod_cast ne)
  exact Subgroup.finiteIndex_of_le (periods_inf_le_periods_mul_psi hV (c := (D : K)) (mul_comm _ x ▸ .int (i ())))

theorem fourier_finset_sum {ι : Type} (s : Finset ι) {f : ι → UnitsAt V → ℂ} (h : ∀ i, (periods (f i)).FiniteIndex) (x : K) :
    ft (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, ft (f i) x := by
  obtain ⟨H, _, le⟩ : ∃ H : Subgroup (UnitsAt V), H.FiniteIndex ∧ ∀ i ∈ s, H ≤ periods fun y => f i y * psi V (x / y.1) :=
    ⟨_, Subgroup.finiteIndex_iInf' (s := s) _ fun i _ => finiteIndex_periods_mul_psi hV (h i) x, fun i hi => iInf₂_le i hi⟩
  have := H.fintypeQuotientOfFiniteIndex
  simp only [ft, Finset.sum_mul]
  rw [mean_eq_quot (H := H) (f := fun y => ∑ i ∈ s, f i y * psi V (x / y.1))
    fun z hz y => Finset.sum_congr rfl fun i hi => le i hi hz y, Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun i hi => (mean_eq_quot (le i hi)).symm

theorem fourier_add_of_finiteIndex (h : (periods f).FiniteIndex) (k : (periods g).FiniteIndex) : ft (fun y => f y + g y) x = ft f x + ft g x := by
  simpa using fourier_finset_sum hV .univ (f := ![f, g]) (Fin.forall_fin_two.2 ⟨h, k⟩) x

theorem norm_fourier_le (h : (periods f).FiniteIndex) {r : ℝ} (b : ∀ y, ‖f y‖ ≤ r) : ‖ft f x‖ ≤ r :=
  have := finiteIndex_periods_mul_psi hV h x
  norm_mean_le (f := fun y => f y * psi V (x / y.1)) le_rfl (by simpa using b)

theorem fourier_unit_mul (h : (periods f).FiniteIndex) (a : UnitsAt V) : ft f (a.1 * x) = ft (fun y => f (a * y)) x := by
  have (F : UnitsAt V → ℂ) (_ : (periods F).FiniteIndex) : mean F = 1 * mean fun y => F (a * y) :=
    mean_change le_rfl (fun z hz y => by simpa only [mul_assoc] using hz (a * y)) (a * ·) (by simp) 1 (by simp)
  simpa [ft, mul_div_mul_left] using this _ (finiteIndex_periods_mul_psi hV h (a.1 * x))

theorem dividesAt_of_fourier_ne_zero (ne : V.Nonempty) (lt : ∀ v ∈ V, v.valuation K p < 1) (hc : c ≠ 0) (d : DividesAt V p c) (h : one V c ≤ periods f)
    (hx : ft f x ≠ 0) : DividesAt V 1 (x * (p ^ finrank ℚ K * c)) := by
  obtain ⟨D, D0, i⟩ := exists_den fun _ : Unit => x * c
  have := finiteIndex V (c := D * c) (by simp [D0, hc])
  have le := (le_inf (le_trans (b := one V c) (a := one V (D * c)) (fun _ => (DividesAt.rfl.dividesAt_mul_left (.nat D)).trans) h) le_rfl).trans
    (periods_inf_le_periods_mul_psi hV (x := x) (mul_left_comm _ x c ▸ .int (i ())))
  obtain ⟨a, a1, a2⟩ := exists_part hV (x * c)
  have := codifferent_bounded (x := a) lt fun t => by
    choose s hs using fun y => exists_add ne y⁻¹ (x := c * t) fun v m => (d.dividesAt_mul_right (.int t.2) v m).trans_lt (lt v m)
    have e : ft f x = psi V (x * c * t) * ft f x := mean_change le le (fun y => (s y)⁻¹)
      (fun a b => by simp [one_eq, hs, dividesAt_inv_sub_inv_iff]) _ fun y => by
        have : ((s y : UnitsAt V) : _ ⧸ one V c) = ↑y⁻¹ := one_eq.2 (by rw [hs, add_sub_cancel_left]; exact DividesAt.rfl.dividesAt_mul_right (.int t.2))
        rw [mul_left_comm, ← psi_add hV, ← apply_out h, QuotientGroup.mk_inv, this, QuotientGroup.mk_inv, inv_inv, apply_out h]
        congr 2; simp [hs]; ring
    rw [eq_comm, mul_eq_right₀ hx, psi_eq (t := a * t) (fun v m => by rw [← sub_mul, map_mul]; exact mul_le_one' (a1 v m) (val_int v t))
      (fun v m => by rw [map_mul]; exact mul_le_one' (a2 v m) (val_int v t)), Complex.exp_eq_one_iff] at e
    obtain ⟨n, e⟩ := e
    rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero] at e
    rw [show Algebra.trace ℚ K (a * t) = n from mod_cast e]
    exact isIntegral_algebraMap
  convert this.add (DividesAt.dividesAt_mul_right (x := x * c - a) (fun v m => by rw [Valuation.map_sub_swap, map_one]; exact a1 v m)
    (.nat (p ^ finrank ℚ K))) using 1
  push_cast; ring

end ArtinSoluble.C.Zeta.MixedLevelCochains
