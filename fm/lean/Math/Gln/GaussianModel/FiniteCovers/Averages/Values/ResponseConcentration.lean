import Gln.GaussianModel.FiniteCovers.Averages.Values.PairingHomogeneity
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.ReducedFlags.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Invariance.Main

noncomputable section
namespace FiniteCoverTheory.LieCells
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver window log_prime_pos)
open GaussianFoundations.SlidingFunctions.Cells hiding Stage
open GaussianFoundations.SlidingFunctions.Cells.Value (IsTest abs_response_sub_le)
open GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Motives.Marks (midTerm shares)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {h ε : ℝ}

theorem responds_all {A : SlidingFunctions.Cells.Stage D Z} {M N y₀ ξ P} (s : Tests A M N y₀) (m : h ∈ Icc M⁻¹ M) (low : M⁻¹ ≤ exp ξ) (f : A.R ^ 20 ≤ exp P) :
    Nearly (onBand Z ξ) M⁻¹ fun z => Z.pos z ∈ A.free → ∀ y, IsTest A.S M y → ∃ a,
      Nearly (window D 1 P) M⁻¹ fun ω => |response ω.2 (D.thick h (Z.pos z - A.t) ω) y (A.Y (z * A.C.frob ω)) - a| ≤ 3 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  have p := (inv_pos.2 s.pos).trans_le m.1
  let V (y : L.SubspaceFlag) (z) := inputs (fun k => y (τ k)) (fun k => y (τ k)) X fun k => A.K (part N (τ k) * (2 * N * h)) z
  have w : A.Allows (2 * N * h) ξ P := ⟨s.thick m, s.low.trans low, f⟩
  let U (y : L.SubspaceFlag) (z ω) : _ → A.Red (2 * N * h) z ω := inputs (fun k => redAt _ _ (y (τ k))) (fun k => redAt _ _ (y (τ k)))
    (fun k => redAt _ _ (A.Y (z * A.C.frob ω) (τ k))) fun k => twistAt _ _ (part N (τ k) * D.thick (2 * N * h) (Z.pos z - A.t) ω)
  have rows (i) : Nearly (onBand Z ξ) (5 * A.ε) fun z => Z.pos z ∈ A.free → ∀ y, IsTest A.S M y → A.Matches (2 * N * h) z P (V y z i) (U y z · i) := by
    have e : 0 ≤ 5 * A.ε := by linarith [A.ε_pos]
    obtain ⟨_ | _ | _ | _, k⟩ := i
    iterate 2 exact .of_forall (fun z _ _ t => w.constant (t.lies _) (t.neutral _) z) e
    · exact ((x k).matches w).imp fun z l m _ _ => by simpa [U, V] using l m 1 (one_mem _)
    · exact .of_forall (fun z _ _ _ => twist w _ _ z) e
  refine (s.all fun i m => (nearly_all rows (midTerm i)).le (by linarith [s.size m])).mono_ae le_rfl (w.ae.mono fun z w l free y t =>
    ⟨combine N fun i => shares (A.K (2 * N * h) z) (V y z) (midTerm i), ?_⟩)
  simp only [← midRampPairing_self]
  exact (s.all fun i m => (same w ((l i m).imp fun _ k => k free y t) (s.size m).1).le (by linarith [s.size m])).mono_ae le_rfl (Marks.ae_lies.mono fun ω o k =>
    s.combine_le (s.read_mid (b := D.thick (2 * N * h) (Z.pos z - A.t) ω) g t.isTestLawSupportedInIcc t.mean t.isTestLawSupportedInIcc t.mean (s.lawSupportedIn_Y _) (A.mean_Y _) _
      (Marks.thick_pos o p _) (by simp [PrimeDivisors.thick, mul_assoc])) fun i m => (abs_sub_comm ..).trans_le ((k i m).trans (by linarith [s.size m])))

variable [Averaging L] {T : SlidingFunctions.Tower D Z} {q : Onto Z Z'}

variable (T) in
def Settled (m : Z → L.SubspaceFlag) (S : Set Site) (B h ε t P : ℝ) (z : Z) : Prop := ∀ y, IsConstant S B y → ∃ r,
  Nearly (window D 1 P) ε fun ω => |response ω.2 (D.thick h (Z.pos z - t) ω) y (T.avg m t (z * T.θ ω)) - r| ≤ ε

variable (T) in
theorem exists_cut {B ξ₀ r δ G : ℝ} {m : Z → L.SubspaceFlag} (k : IsMarking B ξ₀ m) (st : IsAlmostTranslationInvariantOn q r δ m) (pr : 0 ≤ r) (bound : ∀ ζ, ‖m ζ‖ ≤ G) (a b : ℝ) :
    ∃ m', IsMarking B ξ₀ m' ∧ IsAlmostTranslationInvariantOn q r (δ + 4 * r * G) m' ∧ (∀ ζ, -Z.pos ζ ∈ Icc a b → m' ζ = 0) ∧
      ∀ t z, d2 (T.avg m' t z) (T.avg m t z) ≤ G * (weights D).real {ω | log ω.1 ∈ Icc (Z.pos z + -b) (Z.pos z + -a)} := by
  have zero : m (Z.real (|ξ₀| + 1)) = 0 := not_not.1 (mt k.support (by simp; grind))
  have pG := (Flag.norm_nonneg _).trans (bound 1)
  let m' ζ := if -Z.pos ζ ∈ Icc a b then 0 else m ζ
  have all {P : L.SubspaceFlag → Prop} (h : ∀ ζ, P (m ζ)) (ζ) : P (m' ζ) := by simp only [m']; split_ifs; exacts [zero ▸ h _, h ζ]
  have k' : IsMarking B ξ₀ m' := ⟨SqMeasurable.ite (Z.measurable_pos.neg measurableSet_Icc) (.const 0) k.measurable,
    all (P := (·.In (Neutral ·))) k.neutral, all (P := (·.mean = 0)) k.mean_eq, all (P := (·.MomentLE B)) k.moment, fun n => k.support fun z => n (by simp [m', z])⟩
  obtain ⟨e, ie, le, st⟩ := st
  have i (c : ℝ) : Integrable (constIndicatorProfile G (Z.pos ⁻¹' Icc (-c - r) (-c + r))) :=
    (integrableOn_const (Z.isCompact_setOf_pos_mem_Icc _ _).measure_ne_top).integrable_indicator (Z.measurable_pos measurableSet_Icc)
  have v (c : ℝ) : ∫ ζ, constIndicatorProfile G (Z.pos ⁻¹' Icc (-c - r) (-c + r)) ζ = (r + r) * G := (Motives.Values.mass_constIndicatorProfile_preimage G measurableSet_Icc).trans (by simp [pr])
  refine ⟨m', k', ⟨_, ie.add ((i a).add (i b)), ?_, fun ζ u l => ?_⟩, fun _ => (ite_eq_left ·), fun t z => (T.d2_avg_le k'.marked k.marked t z).trans
    (T.total_le_weights (fun ζ => ?_) (fun ζ => ?_) z)⟩
  · rw [integral_add' ie ((i a).add (i b)), integral_add' (i a) (i b), v, v]; linarith
  · have x := (Z'.abs_pos_sub_le ..).trans l; have y := st ζ u l; have := d2_nonneg (m (ζ * u)) (m ζ); have c := bound ζ; have d := bound (ζ * u)
    rw [q.pos_hom, Z'.pos_one, sub_zero, abs_le] at x
    rw [← d2_zero] at c d; rw [d2_comm] at c
    simp only [m', Pi.add_apply, constIndicatorProfile, indicator, mem_preimage, mem_Icc, Z.pos_mul]
    clear * - x y this c d pG; have := d2_self (0 : L.SubspaceFlag); split_ifs <;> grind
  · simp only [m']; split_ifs <;> simp [d2_comm (0 : L.SubspaceFlag), abs_of_nonneg, bound, pG]
  · simp only [m']; split_ifs with i; exacts [fun _ => ⟨by linarith [i.2], by linarith [i.1]⟩, by simp]

variable [Linear Z'] {C : FullCurve D Z'} (curve : IsCurveOf T.toFrobenius q Neutral C) (B ξ₀ x : ℝ) (ph : 0 < h) (pε : 0 < ε)
include curve ph pε

theorem settled_of_free : ∃ δ > 0, ∀ᶠ j : ℕ in atTop, ∀ m a b, IsMarking B ξ₀ m → IsAlmostTranslationInvariantOn q (exp (-j)) δ m → (∀ ζ, -Z.pos ζ ∈ Icc a b → m ζ = 0) →
    ∀ (t) (S : Set Site), S.Countable → ∀ P ≥ log j ^ 2, Nearly (onBand Z x) ε fun z => Z.pos z ∈ Icc a b → Settled T m S B h ε t P z := by
  obtain ⟨G, one, BG, bound⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop B).and (eventually_ge_atTop ((|B| + 1) * (8 * |ξ₀| + 4))))).exists
  obtain ⟨n, n4, nB, small⟩ := ((eventually_ge_atTop 4).and ((eventually_ge_atTop B).and (eventually_ge_atTop ((5 + 2 * G) / ε)))).exists
  obtain ⟨N, N4, NB, Nn⟩ := ((eventually_ge_atTop 4).and ((eventually_ge_atTop B).and (eventually_ge_atTop (8 * (2 * |ξ₀| + 1) * n ^ 3)))).exists
  obtain ⟨w, wide⟩ := exists_nat_ge (4 * (N ^ 3 * (8 * |ξ₀| + 4)))
  obtain ⟨M, big⟩ := (eventually_ge_atTop (n ⊔ n ^ 3 ⊔ N ^ 3 * (8 * |ξ₀| + 4) ⊔ h ⊔ h⁻¹ ⊔ (exp x)⁻¹)).exists
  simp only [sup_le_iff] at big
  obtain ⟨⟨⟨⟨⟨nM, nM'⟩, bM⟩, hM⟩, hM'⟩, low⟩ := big
  have pn : 0 < n⁻¹ := by positivity
  have Mn : M⁻¹ ≤ n⁻¹ := by gcongr
  have sizes : Sizes M ⌈288 * M ^ 4⌉₊ := ⟨by linarith, Nat.le_ceil _⟩
  have := sizes.pos'
  rw [div_le_comm₀ pε (by positivity), div_eq_mul_inv] at small
  refine ⟨n⁻¹ ^ 3 / 8, by positivity, ?_⟩
  filter_upwards [curve.exists_steady_background, Build.eventually_sizes (ε := min ((⌈288 * M ^ 4⌉₊ : ℝ) ^ 34)⁻¹ (1 / 10000)) N4 (abs_nonneg ξ₀) le_rfl wide
    ⟨by positivity, min_le_right ..⟩, eventually_log_ge 2000] with j probes ok jK m a b marking steady hole t S cS P f
  obtain ⟨κ, all⟩ := probes (η := n⁻¹ ^ 3) ok (Build.marking_mono marking NB (le_abs_self _)) marking.neutral steady hole
    (by grw [← Nn]; field_simp; norm_num) cS
  obtain ⟨A, o, ⟨eb, -, eε, eR, free⟩, -⟩ := all t
  clear probes all
  have far : A.R ^ 20 ≤ exp P := by rw [← log_le_iff_le_exp (pow_pos A.R_pos _), eR, log_pow, log_pow]; push_cast; nlinarith only [f, jK]
  have key := responds_all (A := A) (y₀ := 0) ⟨sizes, o.levels, eb.trans_le bM, eε.trans_le (min_le_left ..), (isLat_class _).zero, (isLat_class _).zero, by simp,
    lawSupportedIn_comp _ (.const 0) measurableSet_Icc (by simp [sizes.pos.le])⟩ ⟨inv_le_of_inv_le₀ ph hM', hM⟩ (inv_le_of_inv_le₀ (exp_pos _) low) far
  have pG : 0 ≤ G * n⁻¹ := by positivity
  refine ((key.onto q).and (o.translates marking.marked pn ((A.le_pow 20).trans far) _)).mono (by linarith) fun z ⟨u, v⟩ i y k => ?_
  obtain ⟨φ, f, -, s, mean, d⟩ := Marks.exists_truncation (by simp) n4 k.mean_eq (k.moment.mono nB)
  refine (u (free (q.pos_hom z ▸ i)) _ ⟨k.neutral.comp (isLat_class _) f, fun t => On.mono (k.on.comp (isLat_class _) f t) o.subset, mean,
    (lawSupportedIn_comp _ f measurableSet_Icc s).mono (by gcongr)⟩).imp fun r u => (u.and v).mono (by linarith) fun ω ⟨u, v⟩ => ?_
  rw [q.pos_hom, o.t_eq] at u
  have := abs_response_sub_le (G := G + 1) ω.2 (D.thick h (Z.pos z - t) ω) d v (by linarith [(k.moment.mono BG).norm_le one]) (by
    linarith [(le_of_abs_le (abs_norm_sub_le ..)).trans v, norm_avg_le_of_marking T marking t (z * T.θ ω), inv_le_one_of_one_le₀ (a := n) (by linarith)])
  rw [abs_le] at u this ⊢; constructor <;> linarith

theorem response_concentration : ∀ᶠ j : ℕ in atTop, ∀ m, IsMarking B ξ₀ m → IsAlmostTranslationInvariantOn q (exp (-j)) (exp (-√j)) m → ∀ (t) (S : Set Site), S.Countable →
    ∀ P ≥ log j ^ 2, Nearly (onBand Z x) ε (Settled T m S B h ε t P) := by
  obtain ⟨G, one, BG⟩ := exists_ge_ge 1 B
  obtain ⟨n, n₁, big⟩ := ((eventually_cast_ge 1).and (eventually_cast_ge (4 * G ^ 2 / ε))).exists
  have pn : (0 : ℝ) < n := by linarith
  obtain ⟨δ, pδ, free⟩ := settled_of_free curve B ξ₀ x ph (ε := ε / 2 / n) (by positivity)
  obtain ⟨K, -, weight⟩ := weights_interval D
  obtain ⟨F, error⟩ := eventually_atTop.1 ((tendsto_error K 0).eventually_le_const (u := 1 / (n : ℝ)) (by positivity))
  filter_upwards [free, eventually_log_ge 1, eventually_log_ge (F + 1), (((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sqrt_atTop).add
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul 4).mul_const G)).eventually_le_const (u := δ) (by simpa)).natCast_atTop]
    with j free j₁ jF small m marking steady t S cS P f
  choose m' marking' steady' hole near using fun k : ℕ =>
    exists_cut T marking steady (exp_nonneg _) (fun ζ => ((marking.moment ζ).mono BG).norm_le one) (x + k / n) (x + (k + 1) / n)
  refine (Nearly.all (.range n) fun k _ => free _ _ _ (marking' k) ((steady' k).imp fun _ e => ⟨e.1, e.2.1.trans small, e.2.2⟩) (hole k) t S cS P f).mono_ae
    (by rw [Finset.card_range]; field_simp; norm_num) (ae_restrict_of_forall_mem (band_measurableSet Z x) fun z ⟨a, b⟩ all y c => ?_)
  have half : ε / 2 / n ≤ ε / 2 := div_le_self (by positivity) n₁
  obtain ⟨k, lt, u, v⟩ : ∃ k < n, (k : ℝ) / n ≤ Z.pos z - x ∧ Z.pos z - x ≤ (k + 1) / n :=
    have p := mul_nonneg (sub_nonneg.2 a) pn.le
    ⟨_, (Nat.floor_lt p).2 (mul_lt_of_lt_one_left pn (by linarith)), (div_le_iff₀ pn).2 (Nat.floor_le p), (le_div_iff₀ pn).2 (Nat.lt_floor_add_one _).le⟩
  refine (all k (by simpa) ⟨by linarith, by linarith⟩ y c).imp fun r w => w.mono_ae (by linarith) (Marks.ae_window fun p i => .of_forall fun v w => ?_)
  have d : d2 (T.avg (m' k) t (z * T.θ (p, v))) (T.avg m t (z * T.θ (p, v))) ≤ G * (1 / n + 1 / n) := by
    have e := add_div (k : ℝ) 1 n; have : ((k : ℝ) + 1) / n ≤ 1 := (div_le_one pn).2 (mod_cast lt)
    have l := error (Z.pos (z * T.θ (p, v)) + -(x + (k + 1) / n)) (by rw [Z.pos_mul, T.pos_θ]; nlinarith only [i.1, f, j₁, jF, a, this])
    rw [add_zero] at l
    grw [near]; gcongr G * ?_
    linarith [le_of_abs_le (weight (Z.pos (z * T.θ (p, v)) + -(x + (k + 1) / n)) (Z.pos (z * T.θ (p, v)) + -(x + k / n)) _ (by linarith) Ioo_subset_Icc_self le_rfl)]
  have := (abs_rampPairing_sub_right v (D.thick h (Z.pos z - t) (p, v)) y ..).trans ((mul_le_mul ((c.moment.mono BG).norm_le one) d (by simp) (by positivity)).trans
    (c := ε / 2) (by grw [← big]; field_simp; norm_num))
  rw [abs_le] at w this ⊢; constructor <;> linarith

end FiniteCoverTheory.LieCells
