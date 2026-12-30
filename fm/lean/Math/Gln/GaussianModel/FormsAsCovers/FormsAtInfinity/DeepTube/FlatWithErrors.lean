import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.ApproximatelyConvex

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Limit Tests.Flat Set Metric Filter Topology MeasureTheory Real

variable {n : ℕ} {P ι : Type} {ε w τ θ : ℝ} {t l : Fin n → ℤ} {g : Label n} {y b : (Fin n → ℤ) → ℝ} {v : Fin n → ℝ}

structure Fits (c : Chain n) (g : Label n) (y b : (Fin n → ℤ) → ℝ) (τ θ : ℝ) : Prop where
  early {t : Fin n → ℤ} : t ≠ 0 → y t < τ
  late (l : Fin n → ℤ) : τ ≤ b l
  even (l : Fin n → ℤ) : b (-l) = b l
  near {w : ℝ} : 0 < w → w ≤ 8⁻¹ → ∃ T', Continuous T' ∧ Expands w T' g y b ∧ ∀ u, |T c w u - T' u| ≤ (1 + ‖u‖) / √w * |θ|

theorem β_mem (hw : 0 < w) (v : Fin n → ℝ) : β w v ∈ Icc 0 1 := ⟨(Entry.isBump_round hw).nonneg _, (Entry.isBump_round hw).le_one _⟩

theorem Fits.bounds {c : Chain n} (h : Fits c g y b τ θ) (ht : t ≠ 0) (hw : 0 < w) (le : w ≤ 8⁻¹) (d : dist v (comb g (int l)) ≤ 3 / 4) :
    τ - (τ - y l) * β w (comb g (int l) - v) ≤ T c w v + (1 + ‖v‖) / √w * |θ| ∧
      (v = comb g (int l) → T c w v ≤ y l + (1 + ‖v‖) / √w * |θ|) := by
  obtain ⟨T', -, E, e⟩ := h.near hw le
  refine ⟨?_, fun k => by linarith [abs_le.1 (e v), k ▸ E.eq l]⟩
  obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 (comb_injective E.near) v
  have := (E.hasSum τ s).nonneg fun l => mul_nonneg (mul_nonneg (sub_nonneg.2 (h.late l))
    (nonneg_of_mul_nonneg_right (E.nonneg ht l) (by linarith [h.late l, h.early ht]))) (sub_nonneg.2 (cos_le_one _))
  rw [hs, E.rest_near τ d] at this
  linarith [abs_le.1 (e v)]

theorem mean_le {T} (E : Expands 8⁻¹ T g y b) (ht : t ≠ 0) (near : dist (comb g (int t)) (int t) ≤ 8⁻¹) (k : dist v (int t) ≤ 8⁻¹) :
    y t ≤ T v ∧ |(∫ s in cube _, T (s + v)) - (∫ s in cube _, T s) - (∫ s in cube (Fin n), β 8⁻¹ (-s)) * y t| ≤ 4 * n * dist g std * (T v - y t) := by
  have S := E.series ht std
  simp only [comb_std, dist_comm std] at S
  have a s (q : s ∈ cube _) : T (s + v) = y t + rest 8⁻¹ T g y (y t) (s + v) := by
    rw [E.rest_near (t := t)]; · ring
    grw [dist_triangle _ v, dist_triangle_right v _ (int t), k, near, dist_add_self_left, mem_closedBall_zero_iff.1 q]
    norm_num
  have a' s (q : s ∈ cube _) : T s = y t + rest 8⁻¹ T g y (y t) s - y t * β 8⁻¹ (-s) := by
    rw [E.rest_near (t := 0) _ (by simpa using (mem_closedBall_zero_iff.1 q).trans (c := 3 / 4) (by norm_num))]
    simp [E.zero]; ring
  have a₀ := a 0 (by simp [cube])
  generalize rest 8⁻¹ T g y (y t) = Q at *
  have := S.continuous
  have nn : 0 ≤ Q v := let ⟨_, _, e⟩ := S.eq; (e v).nonneg fun l => mul_nonneg (S.nonneg l) (sub_nonneg.2 (Real.cos_le_one _))
  rw [zero_add] at a₀
  rw [setIntegral_congr_fun isCompact_cube.measurableSet a, setIntegral_congr_fun isCompact_cube.measurableSet a',
    integral_sub integrable_cube integrable_cube, integral_add integrable_cube integrable_cube, integral_add integrable_cube integrable_cube,
    integral_const_mul, a₀]
  refine ⟨by linarith, le_trans (le_of_eq ?_) ((S.first (by positivity) (by linarith [E.near]) v).trans (by linarith))⟩
  congr 1; ring

structure Tubes (c : P → Chain n) (ε : ℝ) where
  Z : Set P
  g : P → Label n
  y : P → (Fin n → ℤ) → ℝ
  b : P → (Fin n → ℤ) → ℝ
  τ : P → ℝ
  θ : P → ℝ
  dist_le {p : P} : p ∈ Z → dist (g p) std ≤ ε
  fits {p : P} : p ∈ Z → Fits (c p) (g p) (y p) (b p) (τ p) (θ p)

theorem abs_integral_sub {κ : Type} [Fintype κ] {f f' : (κ → ℝ) → ℝ} (a : Continuous f) (a' : Continuous f') (h : ∀ s ∈ cube κ, |f s - f' s| ≤ ε) :
    |(∫ s in cube κ, f s) - ∫ s in cube κ, f' s| ≤ ε := by
  rw [← integral_sub (integrable_cube a) (integrable_cube a')]
  simpa [Measure.real] using norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube κ) (by simp) fun s m => (Real.norm_eq_abs _).trans_le (h s m)

theorem eventually_comb (t : Fin n → ℤ) : ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃g : Label n⦄, dist g std ≤ ε → dist (comb g (int t)) (int t) ≤ 8⁻¹ :=
  eventually_near <| (eventually_dist (n * ‖int t‖) (r := 8⁻¹)).mono fun g d => by simpa using (dist_comb g std (int t)).trans (c := 8⁻¹) (by linarith)

variable [Divisors P] {c : P → Chain n} (U : IsUnits c)

include U

theorem flat_entry (t : Fin n → ℤ) : ∀ᶠ ε in 𝓝[>] 0, ∀ D : Tubes c ε, FlatTo D.Z D.θ (D.y · t) := by
  obtain rfl | ht := eq_or_ne t 0
  · exact .of_forall fun _ D => FlatTo.zero.congr fun p m => ((D.fits m).near (by simp) le_rfl).choose_spec.2.1.zero
  have pos := integral_β_pos (n := n) (w := 8⁻¹) (by norm_num)
  generalize eI : ∫ s in cube (Fin n), β 8⁻¹ (-s) = I at pos
  filter_upwards [eventually_comb t, eventually_near (eventually_dist (n := n) (8 * n) pos)] with ε near d D
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + (‖int t‖ + 1)) / √8⁻¹ := ⟨_, rfl⟩
  have key p (m : p ∈ D.Z) (v : closedBall (int t) 8⁻¹) : ∃ x ≥ 0, (v.1 = comb (D.g p) (int t) → x = 0) ∧ |T (c p) 8⁻¹ v - D.y p t - x| ≤ K * |D.θ p| ∧
      |(∫ s in cube _, T (c p) 8⁻¹ (s + v.1)) - (∫ s in cube _, T (c p) 8⁻¹ s) - I * D.y p t| ≤ I / 2 * x + 2 * (K * |D.θ p|) := by
    obtain ⟨T', cT', E, e⟩ := (D.fits m).near (by simp) le_rfl
    have cT := (U.fam_T 8⁻¹ D.Z).1.continuous m
    have e u (l : ‖u‖ ≤ ‖int t‖ + 1) : |T (c p) 8⁻¹ u - T' u| ≤ K * |D.θ p| := by grw [e, l, hK]
    have nv := norm_le_of_mem_closedBall v.2
    obtain ⟨a, b⟩ := mean_le E ht (near (D.dist_le m)) v.2
    have i₁ := abs_integral_sub (cT.comp (continuous_add_const v.1)) (cT'.comp (continuous_add_const v.1)) fun s q =>
      e _ (by linarith [norm_add_le s v, mem_closedBall_zero_iff.1 q])
    have i₂ := abs_integral_sub cT cT' fun s q => e _ (by linarith [norm_nonneg (int t), mem_closedBall_zero_iff.1 q])
    refine ⟨T' v - D.y p t, by linarith, fun k => by rw [k, E.eq, sub_self], by simpa using e v (by linarith), ?_⟩
    have := mul_le_mul_of_nonneg_right (d (D.dist_le m)) (sub_nonneg.2 a)
    simp only [eI, abs_le, Function.comp] at b i₁ i₂ ⊢
    constructor <;> linarith [b.1, b.2, i₁.1, i₁.2, i₂.1, i₂.2]
  have F := U.fam_T 8⁻¹ D.Z
  have val := continuous_subtype_val (p := (· ∈ closedBall (int t) 8⁻¹))
  constructor
  · have F₁ : FlatFam D.Z fun (x : (Fin n → ℝ) × (Fin n → ℝ)) p => T (c p) 8⁻¹ (x.2 + x.1) := F.comp (k := fun x : _ × _ => x.2 + x.1) (continuous_snd.add continuous_fst)
    have F₂ : FlatFam D.Z fun (x : (Fin n → ℝ) × (Fin n → ℝ)) p => T (c p) 8⁻¹ x.2 := F.comp (k := Prod.snd) continuous_snd
    have G := ((FlatFam.integral (f := fun v s p => T (c p) 8⁻¹ (s + v)) F₁).sub
      (.integral (f := fun _ s p => T (c p) 8⁻¹ s) F₂)).sub (F.mul (k := fun _ => I / 2) continuous_const)
    refine (((FamTo.of (θ := D.θ) (G.1.comp val)).convexTo (u := fun p => I / 2 * D.y p t) ((2 + I / 2) * K) fun p m =>
      ⟨fun v => ?_, ⟨_, near (D.dist_le m)⟩, ?_⟩).mul (k := 2 / I) (by positivity)).congr fun _ _ => by field_simp
    · obtain ⟨x, -, -, a, b⟩ := key p m v
      linarith [mul_le_mul_of_nonneg_left (abs_le.1 a).1 pos.le, (abs_le.1 b).2]
    · obtain ⟨x, -, e, a, b⟩ := key p m ⟨_, near (D.dist_le m)⟩
      obtain rfl := e rfl
      linarith [mul_le_mul_of_nonneg_left (abs_le.1 a).2 pos.le, (abs_le.1 b).1]
  · refine (FamTo.of (F.2.comp val)).convexTo K fun p m => ⟨fun v => ?_, ⟨_, near (D.dist_le m)⟩, ?_⟩
    · obtain ⟨x, _, -, a, -⟩ := key p m v
      linarith [abs_le.1 a]
    · obtain ⟨x, -, e, a, -⟩ := key p m ⟨_, near (D.dist_le m)⟩
      linarith [abs_le.1 a, e rfl]

theorem exists_penalty (ht : t ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ D : Tubes c ε, ∀ S ⊆ D.Z, ∃ (Φ : closedBall (std (n := n)) ε → P → ℝ) (K : ℝ), FamTo S D.θ Φ ∧
    ∀ p ∈ D.Z, ∀ h, Φ h p + (D.τ p - D.y p t) * dist (comb h.1 (int t)) (comb (D.g p) (int t)) / 2 ≤ K * |D.θ p| ∧ (h.1 = D.g p → -Φ h p ≤ K * |D.θ p|) := by
  filter_upwards [eventually_comb t, flat_entry U t] with ε near flat D S sub
  have : Nonempty (Fin n) := ⟨(Function.ne_iff.1 ht).choose⟩
  let f (h : closedBall (std (n := n)) ε) := comb h.1 (int t)
  have hf : Continuous f := by fun_prop
  let X p := T (c p) 8⁻¹ fun _ => 2⁻¹
  have cX : IsConvex fun p => -X p := by
    obtain ⟨F, -, a, e⟩ := (U.fam_T 8⁻¹ univ).2
    exact (a fun _ => 2⁻¹).congr fun p => by simpa using (e (fun _ => 2⁻¹) p trivial).symm
  have small (k : ℕ) : (8⁻¹ / 2 ^ k : ℝ) ≤ 8⁻¹ := div_le_self (by simp) (one_le_pow₀ one_le_two)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (int t) 8⁻¹).exists_bound_of_continuousOn (f := WithLp.toLp 2) (by fun_prop)
  obtain ⟨C, hC⟩ := U.exists_le_T (w := 8⁻¹) (by simp) (by norm_num) R
  obtain ⟨M, hM⟩ := cX.exists_size
  set x := fun (k : ℕ) a p => min (X p) (T (c p) (8⁻¹ / 2 ^ k) (f a))
  have size (k : ℕ) a : SizeLE (fun p => 1 / 2 / 2 ^ k * -x k a p) (1 / 2 / 2 ^ k * (M + |C| * (k + 1))) := .const_mul (fun p => by
    have pos := majorant_pos p
    have u := hC k (f a) p (by linarith [one_le_int ht, norm_le_of_mem_closedBall (mem_closedBall_comm.1 (near a.2))]) (hR _ (near a.2))
    grw [le_abs_self C] at u
    have : 0 ≤ |C| * (k + 1) * majorant p := by positivity
    rw [norm_neg]
    exact abs_le.2 ⟨le_min (by linarith [hM.le p]) (by linarith [mul_nonneg hM.nonneg pos.le]), min_le_of_left_le (by linarith [hM.neg_le p])⟩) (by positivity)
  have sum : Summable fun k : ℕ => 1 / 2 / 2 ^ k * (M + |C| * (k + 1)) :=
    ((summable_geometric_two' (M + |C|)).add ((summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2⁻¹ : ℝ)) (by norm_num)).mul_left (|C| / 2))).congr
      fun k => by rw [inv_pow]; ring
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (1 + (‖int t‖ + 1)) := ⟨_, rfl⟩
  refine ⟨fun a p => ∑' k : ℕ, 1 / 2 / 2 ^ k * -x k a p + D.y p t, 2 * K, .add (.of ?_) (.const ((flat D).1.mono sub)), fun p m a => ?_⟩
  · exact .tsum (fun k => .mul (((Fam.const (.of cX)).max ((U.fam_T (8⁻¹ / 2 ^ k) _).2.comp hf)).congr fun _ _ _ => neg_inf ..) continuous_const
      fun _ => by positivity) size sum
  have F := D.fits m
  have err (k : ℕ) {v : Fin n → ℝ} (l : ‖v‖ ≤ ‖int t‖ + 1) : (1 + ‖v‖) / √(8⁻¹ / 2 ^ k) * |D.θ p| ≤ (3 / 2) ^ k * (K * |D.θ p|) := by
    have : 4⁻¹ / (3 / 2) ^ k ≤ √(8⁻¹ / 2 ^ k) := le_sqrt_of_sq_le (by rw [div_pow, pow_right_comm]; gcongr <;> norm_num)
    grw [l, ← this, hK]
    exact le_of_eq (by field_simp)
  have has (e : ℝ) : HasSum (fun k : ℕ => 1 / 2 / 2 ^ k * (x k a p - D.y p t + (3 / 2) ^ k * e))
      (-(∑' k : ℕ, 1 / 2 / 2 ^ k * -x k a p) - D.y p t + e / 2 * (1 - 3 / 2 / 2)⁻¹) :=
    (((SizeLE.summable (size · a) sum p).hasSum.neg.sub (hasSum_geometric_two' _)).add
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).congr_fun fun _ => by rw [div_pow _ (2 : ℝ), div_pow _ (2 : ℝ), div_pow _ (2 : ℝ)]; ring
  have close : dist (f a) (comb (D.g p) (int t)) ≤ 3 / 4 := by grw [dist_triangle_right _ _ (int t), near a.2, near (D.dist_le m)]; norm_num
  have short : ‖f a‖ ≤ ‖int t‖ + 1 := by linarith [norm_le_of_mem_closedBall (near a.2)]
  have B (k : ℕ) := F.bounds ht (by positivity) (small k) close
  have age := sub_pos.2 (F.early ht)
  have low (k : ℕ) : (D.τ p - D.y p t) * (1 - β (8⁻¹ / 2 ^ k) (comb (D.g p) (int t) - f a)) ≤ x k a p - D.y p t + (3 / 2) ^ k * (K * |D.θ p|) := by
    have top := (F.bounds (l := 0) (v := fun _ => 2⁻¹) ht (by simp) le_rfl (by norm_num)).1
    rw [β_eq_zero (by simp) (by norm_num)] at top
    have e := err 0 (v := fun _ => 2⁻¹) (by simpa using by linarith [norm_nonneg (int t)])
    simp only [pow_zero, div_one, one_mul] at e
    have := le_mul_of_one_le_left (show 0 ≤ K * |D.θ p| by rw [hK]; positivity) (one_le_pow₀ (a := 3 / 2) (n := k) (by norm_num))
    have := mul_nonneg age.le (β_mem (w := 8⁻¹ / 2 ^ k) (by positivity) (comb (D.g p) (int t) - f a)).1
    obtain e | e := min_choice (X p) (T (c p) (8⁻¹ / 2 ^ k) (f a)) <;> simp only [x, e] <;> linarith [(B k).1, err k short, show X p = T (c p) 8⁻¹ fun _ => 2⁻¹ from rfl]
  have pos (k : ℕ) : 0 ≤ 1 / 2 / 2 ^ k * (x k a p - D.y p t + (3 / 2) ^ k * (K * |D.θ p|)) :=
    mul_nonneg (by positivity) ((mul_nonneg age.le (sub_nonneg.2 (β_mem (by positivity) _).2)).trans (low k))
  refine ⟨?_, fun e => ?_⟩
  · obtain z | z := (dist_nonneg (x := f a) (y := comb (D.g p) (int t))).eq_or_lt
    · rw [← z]; linarith [(has _).nonneg pos]
    obtain ⟨k, k₁, k₂⟩ := exists_nat_pow_near_of_lt_one z (by linarith) (y := 2⁻¹) (by norm_num) (by norm_num)
    have l := low k
    rw [β_eq_zero (by positivity) (by rw [← dist_eq_norm', div_eq_mul_inv, ← inv_pow]; rw [pow_succ] at k₁; linarith)] at l
    have := le_hasSum (has _) k fun j _ => pos j
    grw [← l] at this
    rw [div_eq_mul_inv _ (2 ^ k), ← inv_pow] at this
    linarith [mul_le_mul_of_nonneg_left k₂ age.le]
  · linarith [(has (-(K * |D.θ p|))).nonpos fun k => mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [(B k).2 (by rw [← e]), err k short, show x k a p ≤ T (c p) (8⁻¹ / 2 ^ k) (f a) from min_le_right ..])]

theorem convex_label (s : Finset (Fin n → ℤ)) (z : ∀ t ∈ s, t ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ D : Tubes c ε, ∀ S ⊆ D.Z, ∀ (F : closedBall (std (n := n)) ε → P → ℝ) (u u' : P → ℝ),
    FamTo S D.θ F → ∀ K : ℝ, ∀ C ≥ (0 : ℝ), (∀ p ∈ S, ∀ h, (h.1 = D.g p → u p ≤ F h p + K * |D.θ p|) ∧
      F h p ≤ u' p + K * |D.θ p| + C * ∑ t ∈ s, (D.τ p - D.y p t) * dist (comb h.1 (int t)) (comb (D.g p) (int t))) → Between S D.θ u u' := by
  induction s using Finset.cons_induction with
  | empty =>
    exact .of_forall fun ε D S sub F u u' f K C _ l => f.between K fun p m => ⟨fun h => by simpa using (l p m h).2, ⟨_, D.dist_le (sub m)⟩, (l p m _).1 rfl⟩
  | cons t s m ih =>
    filter_upwards [ih fun t m => z t (by simp [m]), exists_penalty U (z t (by simp))] with ε ih pen D S sub F u u' f K C c l
    obtain ⟨Φ, K', φ, e⟩ := pen D S sub
    refine ih D S sub _ u u' (f.add (φ.smul (k := 2 * C) (by positivity))) (K + 2 * C * K') C c fun p m h => ?_
    obtain ⟨a, b⟩ := l p m h
    obtain ⟨a', b'⟩ := e p (sub m) h
    rw [Finset.sum_cons] at b
    exact ⟨fun k => by linarith [a k, mul_le_mul_of_nonneg_left (b' k) c], by linarith [mul_le_mul_of_nonneg_left a' c]⟩

theorem convex_mix : ∀ᶠ ε in 𝓝[>] 0, ∀ D : Tubes c ε, ∀ S ⊆ D.Z, ∀ (u v : P → ℝ) (w : Label n → ℝ) K, ConvexTo S D.θ u → ConvexTo S D.θ v →
    LipschitzOnWith K w (closedBall std ε) → (∀ h ∈ closedBall std ε, w h ∈ Icc 0 1) → ∀ C ≥ (0 : ℝ), (∀ p ∈ S, ∀ i, |u p - v p| ≤ C * (D.τ p - D.y p (Pi.single i 1))) →
    ConvexTo S D.θ fun p => w (D.g p) * u p + (1 - w (D.g p)) * v p := by
  let s : Finset (Fin n → ℤ) := .image (Pi.single · 1) .univ
  have z : ∀ t ∈ s, t ≠ 0 := by simp [s]
  filter_upwards [convex_label U s z] with ε H D S sub u v w K cu cv L mem C c le
  have cw : Continuous fun h : closedBall (std (n := n)) ε => w h := L.continuousOn.comp_continuous continuous_subtype_val Subtype.prop
  refine Between.convexTo <| H D S sub _ _ _ (((FamTo.const cu).mul cw 1 fun h => mem _ h.2).add ((FamTo.const cv).mul (continuous_const.sub cw) 1 fun h =>
    Icc.one_sub_mem (mem _ h.2))) 0 (K * C) (by positivity) fun p m h => ⟨fun e => by simp [e], ?_⟩
  have nn t (k : t ∈ s) : 0 ≤ (D.τ p - D.y p t) * dist (comb h.1 (int t)) (comb (D.g p) (int t)) :=
    mul_nonneg (sub_pos.2 ((D.fits (sub m)).early (z t k))).le dist_nonneg
  have a : dist ((u p - v p) • h.1) ((u p - v p) • D.g p) ≤ C * ∑ t ∈ s, (D.τ p - D.y p t) * dist (comb h.1 (int t)) (comb (D.g p) (int t)) := by
    refine (dist_pi_le_iff (mul_nonneg c (Finset.sum_nonneg nn))).2 fun i => ?_
    grw [← Finset.single_le_sum nn (a := Pi.single i 1) (by simp [s]), Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_eq_abs, le p m i]
    simp [mul_assoc]
  rw [dist_smul₀, Real.norm_eq_abs] at a
  have b : (w h - w (D.g p)) * (u p - v p) ≤ K * dist h.1 (D.g p) * |u p - v p| := by
    grw [le_abs_self (_ * _), abs_mul, ← Real.dist_eq, L.dist_le_mul _ h.2 _ (D.dist_le (sub m))]
  simp only [Pi.sub_apply]
  linarith [mul_le_mul_of_nonneg_left a K.coe_nonneg]

theorem convex_weight : ∀ᶠ ε in 𝓝[>] 0, ∀ D : Tubes c ε, ∀ S ⊆ D.Z, ∀ (H u : P → ℝ) (w : Label n → ℝ) K, (ConvexTo S D.θ fun p => H p + u p) →
    (ConvexTo S D.θ fun p => H p - u p) → LipschitzOnWith K w (closedBall std ε) → ∀ B > (0 : ℝ), (∀ h ∈ closedBall std ε, |w h| ≤ B) → ∀ C ≥ (0 : ℝ),
    (∀ p ∈ S, ∀ i, |u p| ≤ C * (D.τ p - D.y p (Pi.single i 1))) → ConvexTo S D.θ fun p => B * H p + w (D.g p) * u p := by
  filter_upwards [convex_mix U] with ε mix D S sub H u w K a b L B pos le C c small
  refine ((mix D S sub _ _ (fun h => (w h + B) / (2 * B)) (K / ⟨2 * B, by positivity⟩) a b (.of_dist_le_mul fun h m h' m' => ?_) (fun h m => ?_) (2 * C) (by positivity)
    fun p m i => ?_).mul pos.le).congr fun p _ => by field_simp; ring
  · change _ ≤ K / (2 * B) * _
    grw [Real.dist_eq, ← sub_div, add_sub_add_right_eq_sub, abs_div, ← Real.dist_eq, L.dist_le_mul _ m _ m', abs_of_pos (by positivity), mul_div_right_comm]
  · have := abs_le.1 (le h m)
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · have := abs_le.1 (small p m i)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end FormsAsCovers.Infinity.Deep
