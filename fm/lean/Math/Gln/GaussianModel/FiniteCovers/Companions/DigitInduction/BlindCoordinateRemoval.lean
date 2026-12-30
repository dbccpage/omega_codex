import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.InductionStep
import Gln.GaussianModel.FiniteCovers.Companions.Boxes.CompositumAverages
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.UnshiftedMarks

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Real
open FiniteCoverTheory.Rigid hiding push
open Integers (window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ)
open GaussianFoundations.SlidingFunctions.Box

theorem spread_le {Y : Z → L.SubspaceFlag} {h h' ξ P η : ℝ} (m : ℕ) (b : BddFlags Y) (ph : 0 < h) (thin : h ≤ h' * exp P) (q : 0 ≤ η)
    (l : ∀ p : Nat.Primes, P ≤ log p → ∀ i : ℕ, ∫ z in unitBand Z (ξ + log p),
      ∫ v, rampDist v (D.thick h' (Z.pos z) (p, v)) (Y z) (Y (z * T.θ (p, v) ^ i)) ∂placesOver D p ≤ η) :
    ∫ z in unitBand Z ξ, ∫ ω, spread T Y m h z ω ∂window D 1 P ≤ 4 * (m * η) := by
  rw [mean_swap (by fun_prop)]
  refine (window_le (a := m * η) (by fun_prop) fun p mem => ?_).trans (by grw [mass_le])
  have far : P ≤ log p := (Integers.mem_primesIn.1 mem).1
  have ph' : 0 < h' := pos_of_mul_pos_left (ph.trans_le thin) (exp_nonneg _)
  refine mean_le (fun v => ∑ i ∈ .range m, ∫ z in unitBand Z (ξ + log p), rampDist v (D.thick h' (Z.pos z) (p, v)) (Y z) (Y (z * T.θ (p, v) ^ i)))
    ?_ ?_ (k := FiniteCoverTheory.Averages.bddReal_sum fun _ => by fun_prop)
  · filter_upwards [ae_ord_pos D p] with v o
    unfold spread; rw [integral_finsetSum _ fun _ _ => BddReal.integrable (by fun_prop)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← T.pos_θ (p, v), ← mean_translate]; refine mean_mono (.of_forall fun z => ?_)
    rw [pow_succ', mul_assoc]; refine rampDist_mono _ _ _ (thick_pos o ph _) ?_
    have := Integers.log_prime_pos p
    unfold PrimeDivisors.thick; grw [thin, far, Z.pos_mul, T.pos_θ, exp_add]; exact le_of_eq (by ring)
  · rw [integral_finsetSum _ fun _ _ => BddReal.integrable (by fun_prop)]
    exact (Finset.sum_le_sum fun i _ => (mean_swap (by fun_prop)).trans_le (l p far i)).trans (by simp)

def IsBoundedEntropyReading (G : ℕ) (y : L.SubspaceFlag) : Prop := ∃ (α : Type) (k : State ℓ → α) (e : ℕ), Reads k e ∧ e ≤ G ∧ B.R.flag k = y

theorem eventually_primes {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ ξ in atTop, ∀ p : Nat.Primes, ξ ≤ log p → Q p :=
  let ⟨P, bad⟩ := ((eventually_cofinite.1 h).image fun p : Nat.Primes => log p).bddAbove
  (eventually_gt_atTop P).mono fun _ l p k => by_contra fun n => (bad ⟨p, n, rfl⟩).not_gt (l.trans_le k)

theorem root_le {n : ℕ} (one : (1 : ℝ) ≤ n) : (n : ℝ) ^ (4⁻¹ : ℝ) ≤ √n := sqrt_eq_rpow _ ▸ rpow_le_rpow_of_exponent_le one (by norm_num)

variable [Values T] [LieValues T]

theorem blind_integral_mid_coordinate_flag_le (k A K m G : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N], N ≤ n → ∀ price ≤ (n : ℝ) ^ A, ∀ h ∈ Set.Icc ((n : ℝ) ^ A)⁻¹ (n ^ A),
    ∀ δ ≥ ((n : ℝ) ^ K)⁻¹, ∀ (d : ℕ) (ϱ : ℕ → L.SubspaceFlag), ϱ 0 = 0 → (∀ j ≤ d, IsBoundedEntropyReading B G (ϱ j)) →
    (∀ j : Fin d, ∃ O ⊆ unitBand Z √n, MeasurableSet O ∧ ((n : ℝ) ^ K)⁻¹ ≤ volume.real O ∧ ∀ z ∈ O, ∀ᵐ ω ∂window D 1 √n,
      mid T (B.Y price N k n) (ϱ (j + 1)) h z ω ≤ mid T (B.Y price N k n) (ϱ j) h z ω + δ + n ^ K * spread T (B.Y price N k n) m h z ω) →
    ∀ ξ ≥ √n, ∀ P ≥ √n, ∫ z in unitBand Z ξ, ∫ ω, mid T (B.Y price N k n) (ϱ d) h z ω ∂window D 1 P ≤ (8 * d + 2) * δ := by
  obtain ⟨Z', _, q, -, fine⟩ := B.exists_fine k
  obtain ⟨C, thin⟩ := T.mixed_thin q (3 * K + 1)
  filter_upwards [fine, Rigid.Ladder.eventually_index (K := A + A + 2) (by simp) (3 * K + 1)
    ((T.mixed_midpoint q (3 * K + 1)).and (thin.and (eventually_cast_ge (G ^ 2 * gauss4)))), eventually_cast_ge 1, eventually_cast_ge (4 * m),
    tendsto_root.eventually (eventually_primes (Packets.inertia_small T (q.hom.continuous.tendsto' 1 1 (map_one q.hom) (Linear.lie Z').choose_spec.1))),
    Moderate.le_exp (f := fun n => (n ^ (A + A + 2)) ^ C * n ^ A) (by moderate) one_pos, eventually_far one_pos one_half_pos]
    with n fine ⟨⟨even, thin, moment⟩, far, small⟩ one large good le high N _ lN price lp h lh δ lδ d ϱ zero reading step ξ lξ P lP
  replace far := far.trans (root_le one)
  have ph : 0 < h := lh.1.trans_lt' (by positivity)
  have pδ : 0 < δ := lt_of_lt_of_le (by positivity) lδ
  have index : (n : ℝ) ^ A ≤ (n ^ (A + A + 2) : ℕ) := by push_cast; exact pow_le_pow_right₀ one (by omega)
  replace fine := fine N lN (n ^ (A + A + 2)) price (Nat.pow_le_pow_right (mod_cast one) (by omega)) (lp.trans index)
  have b : BddFlags (B.Y price N k n) := B.bddFlags_Y measurable_id
  have law : ∀ j ≤ d, ∃ a, ∀ ξ ≥ √n, ∀ P ≥ √n, ∫ z in unitBand Z ξ, |(∫ ω, mid T (B.Y price N k n) (ϱ j) h z ω ∂window D 1 P) - a| ≤
      δ * ((n : ℝ) ^ K)⁻¹ := fun j l => by
    obtain ⟨_, f, e, r, le, eq⟩ := reading j l
    refine eq ▸ (even _ _ _ fine 0 _ (B.R.neutral_flag r) (B.R.mean_flag r) ?_ h ⟨?_, ?_⟩).imp fun a k ξ lξ P lP => ?_
    · simp only [MomentLE, B.R.law_flag r, Boxes.lintegral_gauss4, NNReal.coe_natCast]; grw [← moment, le]; exact Boxes.gauss4_nonneg
    · exact ((inv_anti₀ (by positivity) index).trans lh.1).trans (le_mul_of_one_le_left ph.le (le_max_left ..))
    · grw [unitLoads_price, max_le (one_le_pow₀ one) lp, lh.2, ← pow_add]; push_cast; exact pow_le_pow_right₀ one (by omega)
    · have := (k ξ (far.trans lξ) P (far.trans lP)).trans small
      simp only [sub_zero] at this; refine this.trans ?_
      grw [lδ, ← mul_inv, ← pow_add]; exact inv_pow_le_inv_pow_of_le one (by omega)
  have rest : n ^ K * ∫ z in unitBand Z √n, ∫ ω, spread T (B.Y price N k n) m h z ω ∂window D 1 √n ≤ δ * ((n : ℝ) ^ K)⁻¹ := by
    grw [spread_le (h' := (((n ^ (A + A + 2) : ℕ) : ℝ) ^ C)⁻¹) (η := ((n : ℝ) ^ (3 * K + 1))⁻¹) m b ph ?_ (by positivity) fun p l i => ?_, lδ,
      ← mul_assoc (4 : ℝ), large]
    · exact le_of_eq (by field_simp; ring)
    · push_cast; grw [lh.2, le_inv_mul_iff₀ (by positivity)]; simpa only [one_mul, sqrt_eq_rpow] using le _ high
    · simpa only [sub_zero, Box.Y] using (thin _ _ _ fine 0 _ (le_add_of_le_of_nonneg far (Integers.log_prime_pos p).le) p (fun u m =>
        ((Linear.lie Z').choose_spec.2 ((T.inertia p).map q.hom.toMonoidHom) (Set.image_subset_iff.2 (good p l))).le ⟨u, m, rfl⟩) i).trans small
  generalize B.Y price N k n = Y at *
  choose! a law using law
  have less : δ * ((n : ℝ) ^ K)⁻¹ ≤ δ := mul_le_of_le_one_right pδ.le (inv_le_one_of_one_le₀ (one_le_pow₀ one))
  have key : ∀ j ≤ d, a j ≤ (8 * j + 1) * δ := by
    intro j; induction j with
    | zero =>
      have e (z ω) : mid T Y 0 h z ω = 0 := abs_nonpos_iff.1 ((abs_midRampPairing_le ..).trans (by simp))
      exact fun l => le_of_abs_le (by simpa [zero, e] using (law 0 l ξ lξ P lP).trans less)
    | succ j ih =>
      intro l
      obtain ⟨O, sub, ms, vol, s⟩ := step ⟨j, l⟩
      refine (Rigid.Ladder.le_of_test (a := a j) (e := 4 * δ) (x := 2 * δ) (v := ((n : ℝ) ^ K)⁻¹)
        (f := fun z => (∫ ω, mid T Y (ϱ j) h z ω ∂window D 1 √n) + n ^ K * ∫ ω, spread T Y m h z ω ∂window D 1 √n) (by fun_prop) (by fun_prop)
        (by positivity) (by positivity) ?_ ((law _ l _ le_rfl _ le_rfl).trans (by gcongr; linarith)) ms
        (by rwa [measureReal_restrict_apply ms, Set.inter_eq_left.2 sub]) fun z m => mean_le _ (s z m) ?_).trans (by push_cast; linarith [ih (by omega)])
      · refine mean_le (fun z => |(∫ ω, mid T Y (ϱ j) h z ω ∂window D 1 √n) - a j| + n ^ K * ∫ ω, spread T Y m h z ω ∂window D 1 √n)
          (.of_forall fun z => ?_) (by linear; linarith [law j (by omega) _ le_rfl _ le_rfl])
        grw [add_sub_right_comm, abs_add_le, abs_mul, abs_pow, Nat.abs_cast,
          abs_of_nonneg (a := ∫ ω, spread T Y m h z ω ∂window D 1 √n) (integral_nonneg (spread_nonneg T m z))]
      · linear; grw [mass_le]; linarith
  exact mean_le (fun z => |(∫ ω, mid T Y (ϱ d) h z ω ∂window D 1 P) - a d| + a d) (.of_forall fun _ => sub_le_iff_le_add.1 (le_abs_self _))
    (by linear; linarith [law d le_rfl ξ lξ P lP, key d le_rfl])

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
