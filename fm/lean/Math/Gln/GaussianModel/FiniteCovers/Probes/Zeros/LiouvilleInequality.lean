import Gln.GaussianModel.FiniteCovers.Probes.Zeros.Sums
import Gln.GaussianModel.FiniteCovers.Probes.Average

noncomputable section
namespace FiniteCoverTheory.Probes.Zeros
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {T : Finset Nat.Primes} {q : Nat.Primes} {d : Nat.Primes → ℝ}

def loss (X Y : L.Sub Unit) (v : L.Place) (a : ℝ) : ℝ := rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)

theorem loss_le {X X' : L.Sub Unit} (l : X ≤ X') (Y v a) : loss X' Y v a ≤ loss X Y v a + loss X' (X ⊔ Y) v a := by
  have k := (redAt v a).sup_le X Y
  have := excess_sup_right_le (redAt v a (X ⊔ Y)) (redAt v a X ⊔ redAt v a Y) (redAt v a X')
  rw [excess_of_ge₂ k, excess_of_ge₂ (sup_le_sup_right k _), sup_comm _ (redAt v a X'), sup_comm _ (redAt v a X'), ← sup_assoc, sup_eq_left.2 ((redAt v a).mono l)] at this
  simp only [loss, ← sup_assoc, sup_eq_left.2 l]; linarith [(redAt v a).rk_eq (X ⊔ Y)]

theorem ladder {D : PrimeDivisors L Nat.Primes} {X : ℝ → L.Sub Unit} {Y : L.Sub Unit} {R A E m : ℝ} (mono : Monotone X) (bx : ∀ x, Bdl (X x) ∧ ht (X x) ≤ R)
    (x0 : X 0 ≤ Y) (y : Bdl Y) (m0 : 0 ≤ m) (e : 0 < E) (nq : q ∉ T) (d0 : ∀ p, 0 ≤ d p)
    (zero : ∀ x, 0 < A - x → ∀ᵐ v ∂placesOver D q, redAt v ((A - x) * E * D.ord q v) (X x) ≤ redAt v _ Y) (n : ℕ) :
    Upper D T (fun p v => d p * loss (X (n * m)) Y v (d p * (log p / p) * D.ord p v))
      (n * R + ht Y - ht (X (n * m) ⊔ Y) - E * ((A - m - n * m) * exc (X (n * m)) Y + ∫ x in 0..n * m, exc (X x) Y)) := by
  induction n with
  | zero => simpa [loss, x0, excess_eq_zero₂.2 x0, (redAt _ _).mono x0] using Upper.const D T 0
  | succ n i =>
    rw [Nat.cast_succ, add_one_mul _ m]
    generalize n * m = x at *
    have l := mono (le_add_of_nonneg_right (a := x) m0)
    have z := Bdl.sup (bx x).1 y
    have s : X (x + m) ⊔ (X x ⊔ Y) = X (x + m) ⊔ Y := by rw [← sup_assoc, sup_eq_left.2 l]
    have r : Monotone fun x => exc (X x) Y := fun _ _ l => excess_mono₃ (mono l) le_rfl
    refine (i.add (Upper.cost_liouville_inequality_one_more_prime (Δ := (A - (x + m)) * E) (cost_lengthBound_sup (bx (x + m)).1 z) nq d0 (sub_nonneg.2 (excess_mono₃ l (le_refl Y))) fun p => ?_)).of_le ?_
      fun p _ v => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (loss_le l ..) (d0 p)
    · filter_upwards [zero _ (pos_of_mul_pos_left p e.le)] with v k
      rw [s, sup_eq_right.2 (k.trans ((redAt ..).mono le_sup_right))]; simp [exc]
    have := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right m0) r.intervalIntegrable (intervalIntegrable_const (c := exc (X (x + m)) Y)) fun _ l => r l.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [s, ← intervalIntegral.integral_add_adjacent_intervals (b := x) (c := x + m) r.intervalIntegrable r.intervalIntegrable]
    linarith [(bx (x + m)).2, ht_nonneg (Bdl.inf (bx (x + m)).1 z), mul_le_mul_of_nonneg_left this e.le]

variable {Z : Flow} {P : Plane L Z} {M : Marking P} {w : ℕ} {β : Z → ℝ} {ξ η Q R e : ℝ} (pr : M.Probed w β ξ η Q R)
include pr

theorem two_le_width : (2 : ℝ) ≤ w := by linarith [pr.width.1, mass_nonneg M.profile.profile]

theorem width_pos : 0 < w := Nat.cast_pos.1 (two_pos.trans_le (two_le_width pr))

theorem two_le : 2 ≤ Q := (two_le_width pr).trans pr.width.2

theorem upper_step (high : R * Q ^ 6 ≤ exp ξ) (g : q ∈ P.good) (nq : q ∉ T) (d0 : ∀ p, 0 ≤ d p) {Y : Jets (P.K w β)} (y : Bdl Y.1) (e0 : 0 ≤ e)
    (cheap : ht Y.1 ≤ comass β * (1 - rk Y + e)) :
    Upper P.D T (fun p v => letI a := d p * exp ξ * (log p / p) * P.D.ord p v
      d p * (cork (redAt v a (M.poly w) ⊔ redAt v a Y.1) / cork (P.K w β) - 2 * η)) ((M.on w β).meanOn Y - M.mean + (6 + log q) * w * (η + e)) := by
  obtain ⟨S, bs, hs, ds⟩ := pr.cost
  have w2 := two_le_width pr
  have w0 := width_pos pr
  have Q2 := two_le pr
  have b := pr.probe
  have μ := b.pos
  have η0 := b.η_pos
  have R1 := pr.one_le
  have F := b.fibred w0
  have k0 : 0 < cork (P.K w β) := by rw [F.jetCorank_eq_mass_div₂]; positivity
  have ηQ := pr.le_mass.trans b.mass_le
  have small : Q⁻¹ ^ 3 ≤ cork (P.K w β) * η := calc
    _ = Q⁻¹ / Q * Q⁻¹ := by ring
    _ ≤ _ := by rw [F.jetCorank_eq_mass_div₂]; gcongr; exacts [pr.le_mass, pr.width.2]
  replace ds := (ds.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num))).trans small
  have V (x : ℝ) : M.V w (mass β - x) ≤ M.poly w ⊓ P.mult w q (w - x) ⊔ P.K w β := pr.free.V_le q (by linarith)
  have sc : (M.on w β).LawSupportedIn (Icc (mass β - w) (mass β)) := (M.on_lawSupportedIn_Icc w β).mono (Icc_subset_Icc (by linarith [pr.free.width]) μ.le)
  have low (x : ℝ) : cork (P.K w β) * (cork Y - η - cork (M.on w β (mass β - x) ⊔ Y)) ≤ exc (S ⊓ P.mult w q (w - x)) Y.1 := by
    have a : (M.on w β (mass β - x) ⊔ Y).1 ≤ M.poly w ⊓ P.mult w q (w - x) ⊔ Y.1 :=
      sup_le (sup_le ((V x).trans (sup_le_sup_left Y.ge _)) (le_sup_of_le_right Y.ge)) le_sup_right
    rw [mul_sub, mul_sub, corank_mul_corank, corank_mul_corank]
    linarith [jetCorank_anti a, excess_eq_corank_sub (M.poly w ⊓ P.mult w q (w - x)) Y.1, excess_triangle₄ (M.poly w ⊓ P.mult w q (w - x)) (S ⊓ P.mult w q (w - x)) Y.1,
      excess_inf_right_le (M.poly w) S (P.mult w q (w - x)), excess_le_dist₂ (M.poly w) S]
  have full : M.poly w ⊔ Y.1 = ⊤ := top_unique <| (congrArg Jets.val (lawSupportedIn_Icc_iff.1 sc).1).ge.trans <|
    sup_le ((V w).trans (sup_le_sup inf_le_left Y.ge)) (le_sup_of_le_right Y.ge)
  obtain ⟨n, n0, m, nQ⟩ : ∃ n : ℕ, (0 : ℝ) < n ∧ w / n ≤ η ∧ n ≤ Q ^ 3 := by
    have p : 0 < w / η := by positivity
    have l := Nat.le_ceil (w / η)
    have : w / η ≤ Q / Q⁻¹ := by gcongr; exact pr.width.2
    rw [div_inv_eq_mul] at this
    exact ⟨_, p.trans_le l, (div_le_comm₀ η0 (p.trans_le l)).1 l, by nlinarith [Nat.ceil_lt_add_one p.le, mul_le_mul Q2 Q2 two_pos.le (by linarith)]⟩
  have c (s) := P.neutral_of_const (P.const_mult w q s)
  have U := ladder (D := P.D) (d := fun p => d p * exp ξ) (X := fun x => S ⊓ P.mult w q (w - x)) (R := R) (A := w - η * log q) (m := w / n)
    (fun _ _ l => inf_le_inf_left _ (P.mult_anti w q (by linarith))) (fun x => ⟨Bdl.inf bs (c _).1, (ht_inf_neutral bs (c _)).trans hs⟩)
    (by simp [show P.mult w q w = ⊥ by simpa [w0.ne'] using P.rk_mult w0 q ⟨w.cast_nonneg, le_rfl⟩]) y (by positivity) (exp_pos ξ) nq
    (fun p => mul_nonneg (d0 p) (exp_pos ξ).le) (fun x l => by
      rw [sub_right_comm] at l ⊢
      filter_upwards [P.ae_at g, ae_liesOver P.D q] with v t o
      exact ((redAt ..).mono inf_le_right).trans ((b.redAt_mult_le t o.regular w0 l).trans ((redAt ..).mono Y.ge))) n
  simp only [mul_div_cancel₀ _ n0.ne', sub_self, P.mult_of_nonpos w q le_rfl, inf_top_eq] at U
  refine (U.mul (c := (exp ξ * cork (P.K w β))⁻¹) (by positivity)).of_le ?_ fun p _ v => ?_
  · have i : Antitone fun x => cork (M.on w β (mass β - x) ⊔ Y) := (monotone_corank_sup ..).comp_antitone fun _ _ l => sub_le_sub_left l _
    have I := intervalIntegral.integral_mono (μ := volume) w.cast_nonneg ((intervalIntegrable_const.sub i.intervalIntegrable).const_mul _)
      (Monotone.intervalIntegrable fun _ _ l => excess_mono₃ (inf_le_inf_left _ (P.mult_anti w q (sub_le_sub_left l _))) le_rfl) low
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const i.intervalIntegrable,
      intervalIntegral.integral_comp_sub_left fun t => cork (M.on w β t ⊔ Y), sub_zero, integral_corank_sup sc (by linarith [b.mass_lt w0]) μ.le,
      pr.free.mean_on μ, intervalIntegral.integral_const, smul_eq_mul, cork.eq_1 Y, F.rk_jets_top μ] at I
    have a₁ : n * R ≤ exp ξ * (cork (P.K w β) * η) := calc
      _ ≤ R * Q ^ 6 * Q⁻¹ ^ 3 := by field_simp; exact nQ
      _ ≤ _ := by gcongr
    have a₂ : ht Y.1 ≤ exp ξ * cork (P.K w β) * (w * (1 - rk Y + 2 * η + 2 * e)) := calc
      _ ≤ (1 + 2 * η) * exp ξ * mass β * (1 - rk Y + e) := cheap.trans (mul_le_mul_of_nonneg_right b.comass_le (by linarith [Y.rk_le_one]))
      _ = exp ξ * cork (P.K w β) * (w * ((1 + 2 * η) * (1 - rk Y + e))) := by rw [F.jetCorank_eq_mass_div₂]; field_simp
      _ ≤ _ := by gcongr; nlinarith [rk_nonneg Y, b.η_le]
    have lq := log_pos q
    have a₃ : exp ξ * ((η * log q + w / n) * exc S Y.1) ≤ exp ξ * ((η * log q + η) * cork (P.K w β)) := by
      gcongr; exacts [exc_nonneg .., (exc_le_jetCorank ..).trans (jetCorank_anti Y.ge)]
    have a₄ : η + w * (2 * η + 2 * e) + (η * log q + η) + w * η + mass β * (1 - rk Y) ≤ (6 + log q) * w * (η + e) := by
      have : 0 ≤ (w - 1) * η * (3 + log q) + w * e * (4 + log q) + mass β * rk Y := by
        have := rk_nonneg Y; have : (0 : ℝ) ≤ w - 1 := by linarith
        positivity
      linarith [b.mass_le]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [ht_nonneg (Bdl.sup bs y), mul_le_mul_of_nonneg_left I (exp_pos ξ).le, mul_le_mul_of_nonneg_left a₄ (mul_pos (exp_pos ξ) k0).le]
  generalize d p * exp ξ * (log p / p) * P.D.ord p v = a
  have : cork (P.K w β) * (cork (redAt v a (M.poly w) ⊔ redAt v a Y.1) / cork (P.K w β) - 2 * η) ≤ loss S Y.1 v a := by
    rw [mul_sub, mul_div_cancel₀ _ k0.ne', cork, loss, show rk (⊤ : (Loc v a).Sub Unit) = rk (M.poly w ⊔ Y.1) by simp [full]]
    linarith [rk_le_rk_add_excess (M.poly w ⊔ Y.1) (S ⊔ Y.1), excess_sup_right_le (M.poly w) S Y.1, dist_eq_excess_add_excess (M.poly w) S, mul_pos k0 η0,
      rk_le_rk_add_excess (redAt v a S ⊔ redAt v a Y.1) (redAt v a (M.poly w) ⊔ redAt v a Y.1),
      (excess_sup_right_le _ _ (redAt v a Y.1)).trans ((redAt v a).excess_spec_le S (M.poly w))]
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left this (mul_nonneg (d0 p) (exp_pos ξ).le)]

end FiniteCoverTheory.Probes.Zeros
