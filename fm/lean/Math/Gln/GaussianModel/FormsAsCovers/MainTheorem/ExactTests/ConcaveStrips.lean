import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Scaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseMajorant
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.IsolatingDivisor

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Grand NumberField Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole Set
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss IsChains base)
open FormsAsCovers.Tube (view)
open FormsAsCovers.Tests.Global (look adelic)
open FormsAsCovers.Infinity.True (IsBasic)
open FormsAsCovers.Infinity.True.Base (IsStrict)
open FormsAsCovers.Infinity.True.Single (sect)
open Polar (HasLabel)
open Real (exp)

theorem exists_square {d b : ℂ} : ∃ c, c ^ 2 = b ^ 2 ∧ ‖d - c‖ * ‖b‖ ≤ ‖d ^ 2 - b ^ 2‖ := by
  have := norm_sub_le (d + b) (d - b)
  rw [add_sub_sub_cancel, ← two_mul, norm_mul, Complex.norm_two] at this
  rw [sq_sub_sq, norm_mul]
  obtain l | l := le_total ‖d - b‖ ‖d + b‖
  · exact ⟨b, rfl, by rw [mul_comm]; gcongr; linarith⟩
  · exact ⟨-b, neg_sq b, by rw [sub_neg_eq_add]; gcongr; linarith⟩

theorem exists_fourth (d b : ℂ) : ∃ c, c ^ 4 = b ^ 4 ∧ ‖d - c‖ * ‖b‖ ^ 3 ≤ ‖d ^ 4 - b ^ 4‖ := by
  obtain ⟨s, e, l⟩ := exists_square (d := d ^ 2) (b := b ^ 2)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  obtain ⟨c, e', l'⟩ := exists_square (d := d) (b := r)
  simp only [← pow_mul] at e l
  rw [(pow_left_inj₀ (norm_nonneg r) (norm_nonneg b) four_ne_zero).1 (by simpa using congrArg norm e)] at l'
  exact ⟨c, by rw [← e, pow_mul, ← e', ← pow_mul], by grw [← l, ← l', norm_pow]; linarith⟩

theorem exists_inverse : ∃ C > 0, ∀ β : ℂ, ‖β‖ ∈ Icc 4⁻¹ 4 → ∃ b : ℂ, 2⁻¹ ≤ ‖b‖ ∧
    ∀ d ≠ 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖sect (d, t) - β‖ ≤ 8⁻¹ → ∃ c, c ^ 4 = b ^ 4 ∧ ‖d - c‖ ≤ C * (‖sect (d, t) - β‖ + t) := by
  let Ψ (v : ℂ × ℝ) : ℂ := exp (-(5 / 3) * Real.log ‖v.1‖ - 10 / 3 * Real.log (1 + v.2 ^ 2)) • v.1
  have compact : IsCompact ((norm ⁻¹' Icc 8⁻¹ 8 : Set ℂ) ×ˢ Icc (0 : ℝ) 1) :=
    ((isCompact_closedBall 0 8).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2).prod isCompact_Icc
  obtain ⟨L, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := Ψ) compact fun v m => by
    have pos : 0 < ‖v.1‖ := lt_of_lt_of_le (by simp) m.1.1
    have : ContDiffAt ℝ 1 Ψ v := ((contDiffAt_const.mul ((contDiffAt_fst.norm ℝ (norm_pos_iff.1 pos)).log pos.ne')).sub
      (contDiffAt_const.mul ((contDiffAt_const.add (contDiffAt_snd.pow 2)).log (by positivity)))).exp.smul contDiffAt_fst
    exact this.exists_lipschitzOnWith.imp fun _ => .imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds
  refine ⟨8 * (L + 1), by positivity, fun β m => ?_⟩
  obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq (Ψ (β, 0)) four_pos
  have pos : 0 < ‖β‖ := lt_of_lt_of_le (by simp) m.1
  have big : 2⁻¹ ≤ ‖b‖ := le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg b) (by
    rw [← norm_pow, e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) pos.ne']
    have := Real.log_le_log pos (m.2.trans_eq (show (4 : ℝ) = 2 ^ 2 by norm_num))
    simp at this ⊢; linarith [Real.log_pos one_lt_two])
  refine ⟨b, big, fun d ne t ht near => (exists_fourth d b).imp fun c => .imp_right fun le => ?_⟩
  have back : Ψ (sect (d, t), t) = d ^ 4 := by
    have pd := norm_pos_iff.2 ne
    have p : 0 < (‖d‖ ^ 2 * (1 + t ^ 2)) ^ 5 := by positivity
    have : -(5 / 3) * Real.log ‖sect (d, t)‖ - 10 / 3 * Real.log (1 + t ^ 2) = Real.log ((‖d‖ ^ 2 * (1 + t ^ 2)) ^ 5) := by
      rw [sect, norm_div, Complex.norm_of_nonneg p.le, norm_pow, Real.log_div (by positivity) p.ne']
      simp (disch := positivity) only [Real.log_pow, Real.log_mul]; ring
    simp only [Ψ, this, Real.exp_log p]; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 p.ne')
  have range := abs_le.1 ((abs_norm_sub_norm_le ..).trans near)
  have := lip.norm_sub_le (x := (sect (d, t), t)) (y := (β, 0)) ⟨⟨by linarith [m.1], by linarith [m.2]⟩, ht⟩ ⟨⟨by linarith [m.1], by linarith [m.2]⟩, by simp⟩
  grw [back, ← e, ← le, ← big, Prod.norm_def, max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _), (lt_add_one (L : ℝ)).le] at this
  simp only [Prod.mk_sub_mk, sub_zero, Real.norm_of_nonneg ht.1] at this; linarith

variable {n k : ℕ}

theorem exists_scaled {K : Complexify n k} {c κ x} (h : HasLabel K c κ x) (L : ℝ) : ∃ y, HasLabel K (look c (scalar n L)) κ y ∧ detAt y = exp (L / n) ^ k * detAt x := by
  have real (r : ℝ) : Polar.toReal K ((r : ℂ) • 1) = r • 1 := Polar.ext_real K fun v => by simp [Polar.e_toReal, Matrix.smul_mulVec]
  rw [look, ← map_inv, ← scalar_neg]
  refine ⟨_, h.smul _ 1 (h := (exp (L / n) : ℂ) • 1) (γ := 1) h.isUnit (by rw [Tests.Cusp.realGL_adelic, scalar_val, real, neg_neg]) (by simp) ?_, ?_⟩
  · rw [show (𝔸.finiteGL (adelic (scalar n (-L)))).1 = 1 from Matrix.ext fun i j => (congrArg Prod.snd (Tests.Global.adelic_apply i j)).trans (by
      by_cases e : i = j <;> simp [scalar, e, Matrix.one_apply])]; simp
  · exact (congrArg Matrix.det (by simp [Matrix.smul_mul] : ((exp (L / n) : ℂ) • 1) * Matrix.of x.1 * 1 = (exp (L / n) : ℂ) • Matrix.of x.1)).trans (by rw [Matrix.det_smul, Fintype.card_fin]; rfl)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (K' : Complexify (base n) 1)

def graphOf (c : Chain (base n)) : ℂ := (Classical.epsilon fun q : Point 1 => ∃ κ, HasLabel K' (view c 1) κ q).1 0 0 ^ 4 / ((c.z / c.mirror.z) ^ 5 : ℝ)

variable {K'} [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K'.rot = Graph.GraphBandOrders.acting (base n) i) {y : ℝ} {δ₀ : ℂ} {p : Pair n}

include two in
theorem scale_inPhasePairs {K : Complexify n (frank n)} (m : p ∈ Phase.inPhasePairs K K' y δ₀) (L : ℝ) : scale L p ∈ Phase.inPhasePairs K K' y δ₀ := by
  refine ⟨mapsTo_good _ _ _ m.1, fun w b b' x q hb r hb' r' => ?_⟩
  have back {n} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (c : Chain n) : look (view (look c (scalar n L)) 1) (scalar n (-L)) = view c 1 := by
    rw [← Tests.Global.view_toGL, scalar_toGL, scalar_neg, map_inv]; simpa [look] using Tube.view_smul (c := c) (g := (adelic (scalar n L))⁻¹) (h := 1)
  obtain ⟨x', ⟨_, a, -, s⟩, e⟩ := exists_scaled ⟨b, hb, rfl, r⟩ (-L)
  obtain ⟨q', ⟨_, a', -, s'⟩, e'⟩ := exists_scaled ⟨b', hb', rfl, r'⟩ (-L)
  have := m.2 (Boundary.Leaf.isWeak_smul.1 w) (back p.chain ▸ a) s (back p.det ▸ a') s'
  have dim : (n : ℝ) = frank n * 2 := by exact_mod_cast (by simpa [two] using (Fintype.card_congr (restrictionIndexEquiv n)).symm)
  have one (q : Point 1) : detAt q = q.1 0 0 := Matrix.det_fin_one _
  rw [← one, e, e', one, pow_one, ← Complex.ofReal_pow, ← Real.exp_nat_mul, show frank n * (-L / n) = -L / base n by
    have := fieldRank_pos n; rw [dim, show base n = 2 from two]; field_simp; norm_num, mul_pow, mul_pow, mul_left_comm] at this
  exact mul_left_cancel₀ (by simp) this

include hi two rot in
theorem sect_eq {K : Complexify n k} {κ x} (m : p ∈ Phase.inPhasePairs K K' y δ₀) (has : HasLabel K (view p.chain 1) κ x) (ne : detAt x ≠ 0) (small : ‖yAt x‖ ≤ y) :
    sect (detAt x, ‖yAt x‖) = δ₀ * graphOf K' p.det := by
  have z := True.Base.legs_pos has; have legs := legs_det p
  obtain ⟨b', q, hb', r'⟩ := Phase.base_points hi two rot _ p.det_fixed (z.1.trans_eq legs.1.symm) (z.2.trans_eq legs.2.symm)
  obtain ⟨_, l⟩ := Classical.epsilon_spec (p := fun q : Point 1 => ∃ κ, HasLabel K' (view p.det 1) κ q) ⟨q, _, b', hb', rfl, r'⟩
  have len := (True.Base.moduli m.1 has ne small l).2.2.2
  obtain ⟨⟨_, hb, -, r⟩, _, hb', -, r'⟩ := And.intro has l
  rw [graphOf, ← mul_div_assoc, ← Phase.phase_eq m hb r ne small hb' r', legs.1, legs.2, ← len, mul_div_cancel_left₀ _ z.2.ne']; rfl

variable {P : Type} [Divisors P] {c : P → Chain (base n)}

include hi two rot in
theorem exists_strip (h : IsChains c) (β : ℂ) {w : ℝ} (pos : 0 < w) : ∃ S : P → ℝ, IsBasic c 0 (-S) ∧ S.FactorsThrough c ∧ (∀ p, S p ≤ (c p).z) ∧
    ∀ p, 0 < (c p).mirror.z → (c p).mirror.z ≤ 4 * (c p).z → (0 < S p → ‖graphOf K' (c p) - β‖ ≤ w) ∧ (‖graphOf K' (c p) - β‖ ≤ w / 8 → S p = (c p).z) := by
  obtain ⟨A, eA⟩ : ∃ f, ∀ c : Chain (base n), c.z = max (c.G f) 0 := ⟨-(Real.log 2)⁻¹ • _, fun c => by
    rw [Chain.z, Chain.anomaly, div_eq_inv_mul, mul_max_of_nonneg _ _ (by positivity), mul_zero, map_smul, smul_eq_mul, neg_mul, mul_neg]⟩
  have unit (γ : ℂ) : ∃ f, ∀ p, 0 < (c p).mirror.z → (c p).mirror.z ≤ 4 * (c p).z → |(c p).G f / (c p).z - (3 - (γ * (graphOf K' (c p) - β)).re)| ≤ 1 := by
    obtain ⟨f, a, d, bump, zero, near⟩ := Phase.exists_sectorialHarmonic γ one_pos
    obtain ⟨g, eg⟩ : ∃ g, ∀ c : Chain (base n), c.G g = (view c 1).G (Test.cell (K'.schwartz bump) 0 1) := ⟨_, fun c => by rw [view, Chain.smul_G]; simp only [← smul_eq_mul (α := ℝ), ← c.G.map_smul, ← c.G.map_sub]; rfl⟩
    refine ⟨(3 - d + (γ * β).re) • A - a • g, fun p z' le => ?_⟩
    have z : 0 < (c p).z := by linarith
    obtain ⟨b', q, hb', r'⟩ := Phase.base_points hi two rot _ (h.fixed p) z z'
    obtain ⟨_, b, hb, -, r⟩ := Classical.epsilon_spec (p := fun q : Point 1 => ∃ κ, HasLabel K' (view (c p) 1) κ q) ⟨q, _, b', hb', rfl, r'⟩
    rw [graphOf]; generalize Classical.epsilon (α := Point 1) _ = q at r
    have len := (length_eq hb r).2
    rw [view_one_mirror_z, Tube.view_z, mul_comm, ← eq_div_iff z'.ne'] at len
    have e : (c p).G g = (c p).z * cellGreen 1 0 f q := by simpa [← Pi.zero_def, eg] using (r.green_eq hb bump zero one_ne_zero 0).2
    refine le_of_eq_of_le (congrArg _ ?_) (near q (by simpa [funext_iff] using (r.tame hb).p_ne) (by rw [len, le_div_iff₀ z']; linarith))
    rw [len, Phase.sectorialHarmonic, map_sub, map_smul, map_smul, e, show (c p).G A = (c p).z by have := eA (c p); grind, mul_sub, Complex.sub_re, ← mul_div_assoc, Complex.div_ofReal_re]
    simp only [smul_eq_mul]; field_simp; ring
  choose f near using fun γ : ℂ => unit ((8 / w : ℝ) * γ)
  refine ⟨fun p => min ((c p).G A) (min (min ((c p).G (f 1)) ((c p).G (f (-1)))) (min ((c p).G (f .I)) ((c p).G (f (-.I))))),
    ((IsBasic.unit (-A)).sup (((IsBasic.unit (-f 1)).sup (.unit (-f (-1)))).sup ((IsBasic.unit (-f .I)).sup (.unit (-f (-.I)))))).congr (by simp [max_neg_neg]),
    fun _ _ e => by simp only [e], fun p => (min_le_left ..).trans (eA _ ▸ le_max_left ..), fun p z' le => ?_⟩
  have z : 0 < (c p).z := by linarith
  replace near γ := abs_le.1 (near γ p z' le)
  simp only [mul_assoc, Complex.re_ofReal_mul] at near
  generalize graphOf K' (c p) - β = v at near
  constructor
  · have one {γ} (q : 0 < (c p).G (f γ)) : (γ * v).re ≤ w / 2 := le_of_mul_le_mul_left (le_of_le_of_eq (b := 4) (by linarith [(near γ).2, div_pos q z]) (by field_simp; norm_num)) (show 0 < 8 / w by positivity)
    simp only [lt_min_iff]
    rintro ⟨-, ⟨a, b⟩, c, d⟩
    replace a := one a; replace b := one b; replace c := one c; replace d := one d
    simp at a b c d
    linarith [Complex.norm_le_abs_re_add_abs_im v, abs_le'.2 ⟨a, b⟩, abs_le'.2 ⟨d, c⟩]
  intro small
  have one {γ : ℂ} (e : ‖γ‖ = 1) : (c p).z ≤ (c p).G (f γ) := (one_le_div z).1 (by
    linarith [(near γ).1, show 8 / w * (γ * v).re ≤ 1 by grw [Complex.re_le_norm, norm_mul, e, small]; apply le_of_eq; field_simp])
  simp [show (c p).G A = (c p).z by have := eA (c p); grind, one]

include two in
theorem exists_trim {ψ N d M₁ V} (h : IsChains c) (s : IsStrict c ψ N d M₁ V) (pM : 0 ≤ M₁) (cont : Continuous ψ) (compact : HasCompactSupport ψ) :
    ∃ E ≤ V, IsStrict c ψ N d M₁ E ∧ ∀ p, 0 < E p → ((c p).z = 0 ↔ (c p).mirror.z = 0) := by
  obtain ⟨C, pC, le⟩ := Graph.GraphBandOrders.exists_le_profile (d := base n) two.le cont compact
  obtain ⟨⟨A, pA, theta⟩, M, p, order⟩ := And.intro (exists_isOrder_theta (n := base n) two) s.order
  replace theta p := (theta 0 _ (h.fixed p)).mul C
  simp only [sub_zero, abs_zero, mul_zero, Real.exp_zero, mul_one, abs_of_nonneg pC] at theta
  refine ⟨fun p => min (V p) (C / 4 * (c p).val (Graph.thetaUnit _ 0)), fun _ => min_le_left .., ⟨?_, fun _ _ e => by simp only [e, s.base e], M + C * A, by positivity, fun p => ⟨fun f => ?_, fun q => ?_⟩⟩,
    fun p pos => ?_⟩
  · exact (s.concave.max (.of_unit (Submodule.smul_mem _ (-(C / 4)) (h.unit (Graph.thetaUnit (base n) 0).val)))).congr fun _ => by simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, max_neg_neg]; rfl
  · have := hasSum_le (fun σ => mul_le_mul_of_nonneg_left (le_of_abs_le (le σ)) (Graph.graph_nonneg ..)) (s.hasSum f) ((theta p).1 f)
    rw [min_eq_left (by linarith [(c p).fibreWeight_nonneg N, (c p).fibreWeight_nonneg d])]; simpa [f.1, f.2] using (order p).1 f
  · have a := abs_le.1 ((order p).2 q); have b := abs_le.1 ((theta p).2 q)
    have := mul_le_mul_of_nonneg_left (le_of_abs_le (le (spot (c p)))) (depth_nonneg (c p))
    have := mul_nonneg pM (c p).z_nonneg; have := (c p).fibreWeight_nonneg N; have := (c p).fibreWeight_nonneg d
    obtain ⟨e, l⟩ | ⟨e, l⟩ := min_cases (V p) (C / 4 * (c p).val (Graph.thetaUnit _ 0)) <;> rw [e, abs_le] <;> constructor <;> linarith
  have (z : _) : Graph.IsFinite (c p) := by_contra fun no => (lt_min_iff.1 pos).2.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Graph.thetaUnit_nonpos (h.fixed p) z no))
  exact ⟨fun z => (this (.inl z)).2, fun z => (this (.inr z)).1⟩

end FormsAsCovers.Summit.Exact
