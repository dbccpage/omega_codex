import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedFlags.FamilyPairings
import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.Main
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.WindowWeight
import Gln.GaussianModel.FiniteCovers.GenericPrime.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.IsolatedAverage
import Gln.GaussianModel.FiniteCovers.IsolatedValues.ValueProbability

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Set Real Filter Topology Isolation Entropy
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {T : Cost.Target P}

theorem mild_markVar {G : Gauss P.c.C} {D n t U : ℕ} (M : Model G (Box D n)) (l : t ≤ U) (m c) : Mild ((√U)⁻¹ • M.flag (markVar t m c)) := by
  refine ⟨.smul ⟨_, M.law_flag _⟩ _, ?_⟩
  rw [Flag.norm_smul _ (by positivity), M.norm_flag]
  exact inv_mul_le_one_of_le₀ (sqrt_le_sqrt ((ent_le_card _).trans (by simpa [logb_pow]))) (sqrt_nonneg _)

theorem eventually_tol_lt {ε : ℝ} (e : 0 < ε) : ∀ᶠ b : ℕ in atTop, 8 * b ^ 2 * toleranceBound b < ε ∧ toleranceBound b < ε := by
  have t (n : ℕ) (p : n ≠ 0) : Tendsto (fun b : ℕ => ((b : ℝ) ^ n)⁻¹) atTop (𝓝 0) := ((tendsto_pow_atTop p).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [(t 6 (by simp)).eventually_lt_const (div_pos e (by norm_num : (0 : ℝ) < 8)), (t 8 (by simp)).eventually_lt_const e,
    eventually_gt_atTop 0] with b u v p
  exact ⟨by unfold toleranceBound; field_simp at u ⊢; linarith, v⟩

variable [Linear Z] (X : Scene P)

theorem mark_lead {n : ℕ} (M : Model X.G (Box X.D n)) (t : ℕ) (z) : (X.mark M (.lead (2 ^ t)) (ReadingData.lead (2 ^ t)).bits).y z =
    (√t)⁻¹ • M.flag (markVar t 1 (X.form (X.round n z))) := by
  refine congrArg₂ (fun x y => (√x)⁻¹ • y) (by simp [ReadingData.bits, (log_pos one_lt_two).ne']) (M.flag_congr fun x y => ?_)
  simp [ReadingData.var, ReadingData.read, ReadingData.lead, ReadingData.word, markVar, funext_iff]

theorem twisted (marks : MarksTwist T X.G X.toCoef) (tests : TestFunctionsTwist T X.G X.toCoef) (M) {S : Setting Z} (eΛ : S.Λ = P.toLocal) (ef : S.f = X.f)
    (es : S.strength = X.strength M) : Twisted S := by
  intro ς pos A
  obtain ⟨κ, hκ, marks, tests⟩ := ((eventually_gt_atTop 0).and (marks.carries.and tests.twists)).exists
  obtain ⟨ε₀, e₀, near⟩ := strength_near P (η := ς / 4) (by positivity)
  obtain ⟨N, likely⟩ := X.exists_likely P
  filter_upwards [eventually_d2_plain X.G X.toCoef κ A (ε := ε₀ / 4) (by positivity), eventually_ge_atTop 2] with k plain two
  have inv : (k : ℝ)⁻¹ ≤ 2⁻¹ := by gcongr; exact mod_cast two
  filter_upwards [near, strength_le_add_of_isTest P X.noDiffusion X.rate (η := ς / 4 / k) (by positivity), eventually_ge_atTop 100,
    eventually_tol_lt (ε := ς / 4) (by positivity), eventually_tol_lt (ε := ε₀ / 8) (by positivity)] with b near step big ⟨last, _⟩ ⟨_, small⟩
  obtain ⟨c, rfl⟩ : ∃ c : Comb, c.b = b := ⟨.regular (b := b) (by omega) one_pos, rfl⟩
  obtain ⟨r, r₀, hr⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (2 * |c.ξ i| + 1))).exists
  replace hr {i x} (m : x ∈ c.interval i) : |x| ≤ r / 2 := by have := hr i; have := c.ℓ_le_half; grind
  have inU (z) (n : c.profile z ≠ 0) : |Z.pos z| ≤ r := (Comb.exists_of_profile n).elim fun _ m => by linarith [hr m]
  refine ⟨c, r, rfl, ?_⟩
  obtain ⟨ε, e, step⟩ := step c rfl
  have ev {f : ℝ → ℝ} {x : ℝ} (p : 0 < x) (c : Continuous f := by fun_prop) (z : f 0 = 0 := by simp) : ∀ᶠ η in 𝓝 0, f η < x :=
    (c.tendsto' 0 0 z).eventually_lt_const p
  obtain ⟨η, hη, l₀, l₁, l₂, l₃, l₄⟩ : ∃ η > 0, 256 * c.b ^ 2 * η < ε₀ ^ 2 / 2 ∧ 128 * c.b ^ 2 * η < toleranceBound c.b ∧ 4 * c.b ^ 2 * η < ε ∧
      η < (k : ℝ)⁻¹ / 2 ∧ 3 * √(η / ((k : ℝ)⁻¹ / 2)) + 16 * η < ε :=
    Eventually.exists_gt (.and (ev (by positivity)) (.and (ev (tolerance_pos₂ (by omega))) (.and (ev e) (.and (ev (by positivity)) (ev e)))))
  have neg : Negligible c.b (k : ℝ)⁻¹ ε η := ⟨big, hη, l₁, l₂, l₃, l₄⟩
  obtain ⟨h, ⟨ε', e', step⟩, tests, (hh : 0 < h)⟩ := (step.and ((tests A k c η hη).and self_mem_nhdsWithin)).exists
  obtain ⟨R, marks⟩ := marks A k c (by omega) (min η ε') (by positivity)
  have sq := tendsto_pow_atTop (α := ℕ) two_ne_zero
  have far := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (Nat.cast_pos.2 hκ)).eventually (eventually_weight T)
  have val : Tendsto (fun p : Nat.Primes => p.1) cofinite atTop := Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
  filter_upwards [step R (N + 1 : ℝ)⁻¹ (by positivity), val.eventually marks, val.eventually tests, val.eventually (plain r),
    val.eventually ((finite_Iio k).eventually_all.2 fun j l => eventually_families X.G X.toCoef κ A l r hη),
    val.eventually (sq.eventually far), val.eventually (sq.eventually (eventually_weight_dvd hκ A (ε := 1 / 200) (by norm_num))),
    val.eventually (eventually_le_log (2 / ε)), val.eventually (sq.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (X.a * r)))]
    with p step marks tests plain fams far few large level g value d low high push
  obtain ⟨good, θ₀, conj, rfl⟩ := S.mem_values.1 value
  rw [eΛ] at good conj
  have P₀ := log_prime_pos p
  have pd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at low; linarith)
  let W := {q ∈ window (κ * log (p.1 ^ 2 : ℕ)) | ¬q.1 ∣ d}
  have wide : Wide (κ * log (p.1 ^ 2 : ℕ)) W := by
    have a := few d pd (high.trans (by gcongr; exacts [mod_cast p.2.pos, Nat.le_self_pow two_ne_zero _]))
    have : weight _ + weight W = weight _ := Finset.sum_filter_add_sum_filter_not ..
    rw [Function.comp_apply] at far
    exact ⟨Finset.filter_subset .., by linarith [far.1], far.2⟩
  obtain ⟨M', eM⟩ := (M (p ^ 2)).exists_extend (Lens.fst (B := Fin (2 ^ (wordLen d 1 + extra X.a κ (p ^ 2)))))
  choose m hm using marks d low high W wide (M (p ^ 2))
  have hm' (j) := (hm j).mono (min_le_left ..)
  have mild (j z q) : Mild (markFam X.toCoef (M (p ^ 2)) d k j z q) := mild_markVar _ (Nat.log_mono_right (Nat.pow_le_pow_right pd (k.sub_le j))) ..
  have isMark (j) := ((hm j).isMark (min_le_left ..) neg (mild j)).mono le_rfl (min_le_right ..)
  have chain (j) (l : j < k) : c.strength (m j) ≤ c.strength (m (j + 1)) + ς / 4 / k := by
    obtain ⟨s, small, own, E, light, others⟩ := push j l
    have f := fams j l d low high M' s small
    rw [eM] at f
    have sub (q) (m : q ∈ W) : ∃ h : q.1.Prime, ⟨q.1, h⟩ ∈ window (κ * log (p.1 ^ 2 : ℕ)) ∧ ¬q.1 ∣ d := ⟨q.2, Finset.mem_filter.1 m⟩
    have x : 0 ≤ (k - j - 1 : ℝ) / k := div_nonneg (by linarith [show (j + 1 : ℝ) ≤ k from mod_cast l]) k.cast_nonneg
    refine step E _ _ _ _ _ (light.trans ((div_le_comm₀ P₀ e).2 large)) ?_ (by linarith : (k : ℝ)⁻¹ ≤ 1) (isMark j) (isMark (j + 1)) fun i =>
      (tests d low high W wide M' s small i).imp fun τ t => isTest_of_families neg x hh.le f sub inU
        (forall_mem_range.2 fun γ => ⟨M'.const_graph_gate γ, On.mono (M'.on_sites_graph_gate₂ γ) X.disjoint.subset_compl_right⟩) (mild j) (mild (j + 1))
        (fun z q m => ⟨.smul ⟨_, M'.law_neg _⟩ _, le_of_sq_le_sq (by linarith [(abs_le.1 (f.norm_test z q (sub q m))).2]) zero_le_one⟩)
        (hm' j) (hm' (j + 1)) t.1 t.2 fun q good out θ z conj o probe => ?_
    · refine (inv_le_iff_one_le_mul₀' (by positivity)).2 ((likely p good (r := 1) (z := θ₀) (by simpa only [pow_one])
        (fun v => X.f (P.θ (p, v) ^ 1) ≠ X.f θ₀) fun _ => id).trans ?_)
      refine mul_le_mul (by simp) (MeasureTheory.measureReal_mono fun v e => ?_) (by positivity) (by positivity)
      simp only [pow_one, ne_eq, not_not, mem_ofPred_eq] at e
      exact ⟨⟨by simpa, by rw [e, ← ef]; exact own⟩, P.pos_θ _⟩
    · have e := pos_of_isConj conj
      have : |Z.pos θ - log p| ≤ r := (Comb.exists_of_profile o).elim fun _ m => by
        have a := hr m; have b := hr probe; rw [Z.pos_mul] at b; clear * - a b; grind
      exact ⟨this, others q out (e ▸ this) _ (S.mem_values.2 (by rw [eΛ, ef]; exact ⟨good, θ, conj, rfl⟩))⟩
  have sum := Finset.sum_le_sum fun j (l : j ∈ Finset.range k) => sub_le_iff_le_add'.2 (chain j (Finset.mem_range.1 l))
  rw [Finset.sum_range_sub' fun j => c.strength (m j), Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at sum
  have close {j z} {y : L.SubspaceFlag} (o : c.profile z ≠ 0) (g : Mild y) (const : y.In P.ConstW) (l : ∀ q ∈ W, d2 (markFam X.toCoef (M (p ^ 2)) d k j z q) y ≤ ε₀ / 4) :
      d2 (bar c.b ((m j).y z)) (bar c.b y) ≤ ε₀ := by
    obtain ⟨i, o⟩ := Comb.exists_of_profile o
    rw [(isMark j).bar]
    refine le_of_sq_le_sq ((((hm' j).fitted o).d2_sq_le (ε := ε₀ / 2) (.self wide.nonempty hη.le (bar_few c.b y) (const.comp isLat_constW _))
      fun q w => ?_).trans (by linarith [sq_nonneg ε₀])) e₀.le
    refine (d2_triangle _ y _).trans ((add_le_add ((d2_triangle ..).trans (add_le_add ((mild j z q).d2_bar big) (l q w)))
      ((d2_comm ..).trans_le (g.d2_bar big))).trans (by linarith))
  have bottom := near c (m k) (.const 0) rfl fun z o => ⟨((isMark k).bar z).symm ▸ (isMark k).norm z,
    close (y := 0) o (markFam_zero (M (p ^ 2)) le_rfl z 0 ▸ mild k z 0) constW_zero fun q _ => by rw [markFam_zero _ le_rfl, d2_self]; positivity⟩
  have top := near c (X.mark (M (p ^ 2)) (.lead (2 ^ wordLen d k)) (ReadingData.lead (2 ^ wordLen d k)).bits) (m 0) rfl fun z o => by
    rw [mark_lead, d2_comm]
    exact ⟨((mild_markVar _ le_rfl ..).norm_bar big).trans (by norm_num), close o (mild_markVar _ le_rfl ..) ((X.constW_flag _ _).smul isLat_constW _)
      fun q w => plain d low high _ z _ (inU z o) ((X.isRounding _).near (le_trans (by gcongr; exact inU z o) level)) q (wide.1 w)⟩
  rw [es]
  exact top.trans_lt (by linarith [strength_zero P c (m := .const 0) fun _ _ => rfl])

end FiniteCoverTheory.Generic
