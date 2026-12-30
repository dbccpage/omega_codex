import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder
import Gln.GaussianModel.FormsAsCovers.Period.FibreDegree

noncomputable section
namespace FormsAsCovers.Summit.Cover.Bands
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures Filter Topology NumberField Real
open FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors units)

theorem _root_.FormsAsCovers.Summit.Cover.Lies.tail_le {Y : GaussianFoundations.Flow} {P : Type} {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [RankOne n]
    {c : P → Chain n} {τ} {θ Θ : Y → ℝ} {η T : ℝ} {𝔭 p} (h : Lies c τ) (s : θ ∈ mild Y) (nonneg : 0 ≤ θ) (m : Θ ∈ mild Y) (pos : 0 ≤ Θ) (z : 0 ≤ η)
    (le : ∀ y, -T ≤ Y.pos y → θ y ≤ η * Θ y) (top : ∀ y, θ y ≤ η * exp (-|Y.pos y| / 8)) (l : exp (1 - T) * leg (fun p => (c p).fieldMirror) 𝔭 p < leg c 𝔭 p) :
    τ p θ ≤ η * τ p Θ + apart n * (η * leg (fun p => (c p).fieldMirror) 𝔭 p) := by
  have z' := leg_nonneg (fun p => (c p).fieldMirror) 𝔭 p
  have ramp (t : ℝ) : 0 ≤ max 0 (min 1 (1 - T - t)) := le_max_left ..
  have tail : (fun y => max 0 (min 1 (1 - T - Y.pos y)) * θ y) ∈ mild Y := mild_of_le s fun y => by
    rw [abs_mul, abs_of_nonneg (ramp _)]; exact mul_le_of_le_one_left (abs_nonneg _) (by simp)
  refine (h.mono s (add_mem (Submodule.smul_mem _ η m) tail) fun y => ?_).trans ?_
  · obtain k | k := le_total (-T) (Y.pos y)
    · exact le_add_of_le_of_nonneg (le y k) (mul_nonneg (ramp _) (nonneg y))
    · exact le_add_of_nonneg_of_le (mul_nonneg z (pos y)) (by dsimp only; rw [min_eq_left (by linarith)]; simp)
  rw [map_add, map_smul]
  refine add_le_add le_rfl (le_of_abs_le (h.abs_le_of tail (ρ := fun t => max 0 (min 1 (1 - T - t)) * (η * exp (-|t| / 8))) (by fun_prop)
    (fun y => (abs_of_nonneg (mul_nonneg (ramp _) (nonneg y))).trans_le (mul_le_mul_of_nonneg_left (top y) (ramp _))) (by positivity) 0 fun t => ?_))
  obtain k | k := le_total (1 - T - t) 0
  · rw [max_eq_left (min_le_of_right_le k)]; simp only [zero_mul, mul_zero]; positivity
  have g : graph (c p) (-t) ≤ exp (- -t) * leg (fun p => (c p).fieldMirror) 𝔭 p := ((graph_le (h.1 p) 𝔭 (-t)).resolve_right fun eq =>
    l.not_ge (eq.ge.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) z'))).trans (min_le_right ..)
  grw [g, min_le_left, max_eq_right zero_le_one, exp_neg (-t), sub_zero]; exact le_of_eq (by field_simp)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Integers.Realisation N L'}
  {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [RankOne n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {P : Type} [Divisors P] {c : P → Chain n}
  {S : Finset (Ideles.Place (Fld n))} {Fr : Ideles.DegOne (Fld n) → flow Γ} (X : Cover.Bands R Γ S Fr c) (fixed : ∀ p, (c p).IsFixed)
include fixed

theorem slack_le (𝔭) : ∃ E ∈ (total P).Div, 0 ≤ E ∧ (∀ p, (c p).z = 0 → 0 < E p → (c p).mirror.z = 0) ∧
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, min (leg c 𝔭 p) (X.order p (X.base.slack j)) ≤ ε * E p := by
  obtain ⟨Θ, m, pos, ⟨u, unit, eq⟩, le⟩ := X.thin
  have h := X.lies fixed; have z' := leg_nonneg (fun p => (c p).fieldMirror) 𝔭
  refine ⟨u ⊔ 0 + leg (fun p => (c p).fieldMirror) 𝔭, add_mem (sup_div (Tests.Space.mem_div (Y := total P) (Divisors.unit_mem unit)) (zero_mem _))
    (Set.mem_of_eq_of_mem (congrFun X.orders.legs.2 𝔭).symm (X.base.legs_div 𝔭).2), add_nonneg le_sup_right z', fun p z l => by_contra fun no => l.ne' ?_, fun ε e => ?_⟩
  · simp [← eq p z, h.eq_zero m (no ·.2), leg, (c p).fieldMirror.zFin_of_z_pos (by simpa using (c p).mirror.z_nonneg.lt_of_ne' no)]
  have lim : Tendsto (fun j : ℕ => (2 : ℝ) / (j + 1)) atTop (𝓝 0) := (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _
  filter_upwards [lim.eventually_le_const e, (lim.const_mul (apart n)).eventually_le_const (u := ε) (by simpa),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - log ε)] with j small tiny far p
  specialize z' p; rw [Pi.add_apply, Pi.sup_apply, Pi.zero_apply, mul_add]
  obtain l | l := le_or_gt (leg c 𝔭 p) (ε * leg (fun p => (c p).fieldMirror) 𝔭 p)
  · exact min_le_of_left_le (le_add_of_nonneg_of_le (by positivity) l)
  obtain ⟨W, -, e', top⟩ := X.slack j
  grw [min_le_right, h.tail_le (𝔭 := 𝔭) (mem_mild_of_weightDominated (X.orders.thetas (X.base.slack_mem j).1).1) (X.base.slack_mem j).2 m pos (by positivity) (le j)
    (fun y => by rw [e', two_nsmul]; exact (add_le_add (top _) (top _)).trans_eq (by ring)) (l.trans_le' (by gcongr; exact (le_log_iff_exp_le e).1 (sub_le_comm.1 far))),
    eq p (sharp_of_leg (l.trans_le' (mul_nonneg e.le z'))), ← mul_assoc, tiny, small]

theorem isThick (J) : ∀ᶠ T in (total P).rich, ∀ ⦃ρ M⦄, HasSummands T ρ → (∀ ⦃E⦄, T.Eff E → Tendsto (fun δ : ℝ => T.mass (T.cone (δ • E) M)) (𝓝[>] 0) (𝓝 0)) →
    X.base.IsThick T M J := by
  obtain ⟨⟨E, div, pos, fin, le⟩, C, C0, top⟩ := And.intro (X.slack_le fixed J.1.prime) (X.base.fibre_le J)
  have v (j) := X.base.theta_div (X.base.slack_mem j).1 (X.base.slack_mem j).2
  have z {p} (l : 0 < X.base.fibre J p) : (c p).z = 0 := sharp_of_leg ((X.base.z_pos l).trans_eq (congrFun₂ X.orders.legs.1 _ p))
  have eq (j) {p} (l : 0 < X.base.fibre J p) := X.orders.theta (X.base.slack_mem j).1 (X.base.slack_mem j).2 (z l)
  filter_upwards [eventually_div div, eventually_div (X.base.fibre_div J), eventually_inf (X.base.fibre_div J) div, eventually_countable_forall.2 fun j =>
    (eventually_div (inf_div (Submodule.smul_mem _ (2 : ℝ) (v j).1) (Submodule.smul_mem _ (2 : ℝ) (X.base.fibre_div J)))).and <|
      eventually_flatAt (inf_div (X.base.fibre_div J) div) (v j).1 (v j).2.1 <| by
        obtain ⟨H, K, x, y, e⟩ := (X.orders.thetas (X.base.slack_mem j).1).2
        replace e (p) (l : 0 < (X.base.fibre J ⊓ E) p) := have l := lt_min_iff.1 l; (e p ⟨z l.1, fin p (z l.1) l.2⟩).imp (eq j l.1).trans (eq j l.1).trans
        exact ⟨⟨H, x, fun p l => (e p l).1⟩, K, y, fun p l => neg_eq_iff_eq_neg.2 (e p l).2⟩] with T div fibre inf flat ρ M sum thick
  obtain ⟨r, one, dom⟩ := T.exists_dom fibre
  have f : T.Eff (X.base.fibre J) := ⟨fibre, X.base.fibre_nonneg J⟩
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (T.mass_nonneg _), fun ε e => ?_⟩
  obtain ⟨δ, small, δ0 : 0 < δ⟩ := ((((((thick ⟨div, pos⟩).const_mul (T.price r)).const_mul (T.cost 1 + 1)).const_mul ρ).eventually_lt_const (u := ε) (by simpa)).and
    self_mem_nhdsWithin).exists
  have smul {t : ℝ} {D} (p : 0 ≤ t) (e : T.Eff D) : T.Eff (t • D) := ⟨Submodule.smul_mem _ t e.1, smul_nonneg p e.2⟩
  have d := smul δ0.le ⟨div, pos⟩
  filter_upwards [le (δ / (4 * (C + 1))) (by positivity)] with j le
  have t := (flat j).2.1; have := sum.1; have := T.cost_cut_constant_pos le_rfl
  have kills : T.Kills (δ • E) (T.cone (X.base.theta (X.base.slack j)) (T.cone (X.base.fibre J) M)) := T.kills_mono
    (T.kills_inf (smul zero_le_two t) (smul zero_le_two f) (flat j).1 (T.kills_cone t _) (T.cone_comm f t M ▸ T.kills_cone f _)) fun p l => by
      simp only [Pi.smul_apply, Pi.inf_apply, smul_eq_mul, ← mul_min_of_nonneg _ _ (zero_le_two (α := ℝ)), Nat.ofNat_pos, mul_pos_iff_of_pos_left, lt_min_iff] at l ⊢
      have : min (X.base.theta (X.base.slack j) p) (X.base.fibre J p) ≤ (C + 1) * min (leg c J.1.prime p) (X.order p (X.base.slack j)) := by
        rw [mul_min_of_nonneg _ _ (by positivity), min_comm, ← eq j l.2]
        exact min_le_min ((le_of_abs_le (top p)).trans (by rw [X.orders.legs.1]; exact mul_le_mul_of_nonneg_right (by simp) (leg_nonneg c ..)))
          (le_mul_of_one_le_left l.1.le (by simpa))
      grw [this, le p]; exact le_of_eq (by field_simp; ring)
  grw [sum.le d kills, T.cone_comm d t, T.cone_comm d f, (flat j).2.mass_cone (inf _ (liesOn_cone f _) ((thick_liesOn E).cone f (liesOn_cone d M).of_smul)),
    mass_cone_le f one dom]
  exact small

end FormsAsCovers.Summit.Cover.Bands
