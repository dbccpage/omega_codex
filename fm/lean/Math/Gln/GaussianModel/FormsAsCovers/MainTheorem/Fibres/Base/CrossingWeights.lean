import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.FibreLatticeSqueeze
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.FrobeniusEquidistribution

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open GaussianFoundations.Ideles (Place DegOne pnorm)
open GaussianFoundations.Crossings (level)
open Grand.Limit (units IsConvex)

section
variable {Y : GaussianFoundations.Flow} {P : Type} {n : ℕ} [HasField n] {ℓ ε : ℝ}

variable [IsPrincipalIdealRing (𝓞 (Fld n))] (c : P → Chain n) (τ : P → (Y → ℝ) →ₗ[ℝ] ℝ)

structure AreWide {d : ℕ} [Meets d P] : Prop where
  ne : d ≠ 0
  fast : IsConvex fun p => (c p).z
  slow : IsConvex fun p => (c p).mirror.z
  pos : ∃ g : P → ℝ, IsConvex g ∧ 0 < Meets.deg (cl (fun p => (c p).z) * cl (fun p => (c p).mirror.z) * cl g ^ (d - 1))
  below {φ : Y → ℝ} : Profile φ → 0 < φ 1 → ∃ u ∈ units P, ∃ a > 0, ∀ p, (c p).z = 0 → u p + a * (c p).mirror.z ≤ τ p φ

variable {c τ} [NeZero n] [IsGauss (Fld n)] [RankOne n]

theorem Lies.deep_plateau (h : Lies c τ) (𝔭) (e : 0 < ε) (small : ε ≤ 1 / 8) : ∀ᶠ p in h.deep 𝔭 1, τ p (plateau Y n (step 𝔭) ε) = leg c 𝔭 p := by
  filter_upwards [h.deep_corner 𝔭 1 e] with p ⟨z, t, near, g, eq⟩
  have z' := pos_of_mul_pos_right (eq ▸ z) (exp_pos t).le
  have k : IsProgression _ _ (leg c 𝔭 p) (leg (fun p => (c p).fieldMirror) 𝔭 p) :=
    isProgression (h.1 p) (pos_of_mul_pos_left z GraphBandOrders.step_pos.le) (pos_of_mul_pos_left z' GraphBandOrders.step_pos.le)
  have lt : leg c 𝔭 p < exp (- -(t + step 𝔭)) * leg (fun p => (c p).fieldMirror) 𝔭 p := by rw [← eq]; gcongr; simpa using GraphBandOrders.step_pos
  obtain ⟨s, support⟩ := k.support
  replace g := (support (-(t + step 𝔭))).2 (((support _).1 g).elim fun j e => ⟨j - 1, by push_cast; linarith⟩)
  rw [h.order_plateau e small g (by simpa using near), ← (k.le g).eq_of_not_lt fun l => lt.ne' (k.eq l), min_eq_left lt.le]

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {ψ : flow Γ → ℝ}

theorem ae_cross (p : Nat.Primes) : ∀ᵐ v, ∀ F : Z, Z.pos F = log p → (∀ u ∈ R.curve.stab v, ∃ j : ℤ, F ^ j = u) → ∀ ψ : flow Γ → ℝ, Profile ψ → Early 1 ψ → ∀ M ≥ 0,
    (∀ y, 2 * log p ≤ (flow Γ).pos y → ψ y ≤ M) → letI a := (R.curve.κ v).real (level Z (-log p))
      |cross R ψ v - a * Fast.extendedProfile Γ ψ F⁻¹| ≤ fdeg n * M * (2 * a / p) := by
  have := Zeros.riemann GaussianFoundations.Main.riemann; have := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  have ℓ := Crossings.log_pos p; have two := Crossings.two_le p
  filter_upwards [R.curve.isLocal, ae_all_iff.2 fun j : ℕ => Crossings.level_eq R.curve p j.succ_ne_zero] with v loc eq F pos stab ψ a early M _ le
  have mass (j : ℕ) : (R.curve.κ v).real (level Z (-((j + 1 : ℕ) * log p))) = log p * R.curve.ord p v / p ^ (j + 1) := by
    rw [← eq j, ← loc.real_inv (S := level Z (j.succ * log p)) subset_rfl, Crossings.level_inv, exp_nat_mul, Crossings.exp_log, mul_div_cancel_right₀ _ (by positivity)]
  have ord := Crossings.ord_nonneg R.curve p v
  have tail : R.curve.κ v (⋃ j : ℕ, level Z (-((j + 1 + 1 : ℕ) * log p))) ≤ .ofReal (2 * (R.curve.κ v).real (level Z (-log p)) / p) := by
    rw [← tsum_geometric_two' (2 * _ / _), ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two' _)]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
    rw [← ofReal_measureReal (loc.radon.level (neg_ne_zero.2 (by positivity))), mass, show (R.curve.κ v).real _ = _ by simpa using mass 0]
    refine ENNReal.ofReal_le_ofReal ?_
    grw [pow_succ, pow_succ, ← pow_le_pow_left₀ zero_le_two two j]; exact le_of_eq (by ring)
  have m := Crossings.measurableSet_level (Z := Z); have i := loc.radon.integrable (early.off a one_pos).within
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top tail
  grw [← ENNReal.toReal_le_of_le_ofReal (by positivity) tail, ← Measure.real, mul_comm (_ * M), ← smul_eq_mul, ← smul_eq_mul _ (_ * M), ← integral_indicator_const _ (m _),
    ← integral_indicator_const _ (.iUnion fun _ => m _), cross,
    ← integral_sub i ((integrableOn_const (loc.radon.level (neg_ne_zero.2 ℓ.ne'))).integrable_indicator (m _))]
  refine norm_integral_le_of_norm_le (G := ℝ) ((integrableOn_const fin).integrable_indicator (.iUnion fun _ => m _)) (loc.ae_mem.mono fun u s => ?_)
  obtain ⟨j, rfl⟩ := stab u s
  have e : Z.pos (F ^ j) = j * log p := by simp [pos]
  obtain rfl | ne := eq_or_ne j (-1)
  · exact le_trans (by simp [pos]) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  rw [Set.indicator_of_notMem (s := level Z _) fun k => ne (mod_cast (mul_right_cancel₀ ℓ.ne' (e.symm.trans (Eq.trans k (neg_one_mul _).symm)) : (j : ℝ) = -1)), sub_zero]
  generalize F ^ j = u at e
  obtain z | z := eq_or_ne (Fast.extendedProfile Γ ψ u) 0
  · exact le_trans (by simp [z]) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  induction u using forall_inv (Γ := Γ) with
  | b _ m => exact (z (band_inv_eq_zero_of_notMem Γ _ m)).elim
  | a y =>
    rw [Flow.pos_inv, pos_incl] at e; rw [Fast.band_inv_incl_eq_finrank_mul] at z ⊢
    have : j < 0 := by rify; nlinarith [not_le.1 (mt early.3 (right_ne_zero_of_mul z))]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k + 1 + 1) := ⟨(-j - 2).toNat, by omega⟩
    push_cast at e
    grw [Set.indicator_of_mem (Set.mem_iUnion.2 ⟨k, by simp; linarith⟩), norm_of_nonneg (mul_nonneg (by simp) (a.1 y)), le y (by nlinarith [k.cast_nonneg (α := ℝ)])]

namespace Sharp
variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n] [RankOne n] {𝒯 : AddSubmonoid (flow Γ → ℝ)} {P : Type} {d : ℕ} [Meets d P] {c : P → Chain n}
  {τ : P → (flow Γ → ℝ) →ₗ[ℝ] ℝ} {w : P → (L'.Place → ℝ) →ₗ[ℝ] ℝ} {𝔭 : Place (Fld n)} (h : Sharp R 𝒯 c τ w) (wide : AreWide c τ)
include wide

theorem le_of_deep {A B} (a : A ∈ under R 𝒯 𝔭) (b : B ∈ under R 𝒯 𝔭) (le : ∀ᶠ p in h.deep 𝔭 1, w p A ≤ w p B) : A ≤ᵐ[volume] B := by
  have m := inf_under a b
  refine ((integral_eq_iff_of_ae_le (h.integrable m) (h.integrable a) (.of_forall fun _ => min_le_left ..)).1 ((integral_mono (h.integrable m) (h.integrable a) inf_le_left).eq_of_not_lt
    fun lt => ?_)).symm.trans_le (.of_forall fun _ => min_le_right ..)
  obtain ⟨⟨φ, k, prof, z, deep⟩, g, convex, pos⟩ := And.intro le wide.pos
  obtain ⟨u, unit, s, s0, below⟩ := wide.below prof z
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wide.ne
  obtain ⟨t, t0, x, mem, eq⟩ : ∃ t > 0, ∃ x ∈ units P, ∀ p, x p + t * (c p).z = w p A - w p (A ⊓ B) :=
    ⟨_, sub_pos.2 lt, _, sub_mem (h.unit a.1) (h.unit m.1), fun _ => by dsimp; ring⟩
  have X : IsConvex fun p => x p + t * (c p).z := Limit.Divisors.add_mem (Limit.Divisors.unit_mem mem) (Limit.Divisors.smul_mem t0.le wide.fast)
  have fast := wide.fast.isDivisor; have slow := wide.slow.isDivisor; have := IsDivisor.of_unit unit
  have div : IsDivisor (leg c 𝔭) := by
    convert (IsDivisor.of_unit ((h.areFibres 𝔭).unit (h.areFibres 𝔭).mem)).add (fast.const_mul (step 𝔭 / fdeg n)) using 2; ring
  obtain ⟨E, e⟩ : ∃ E, E = fun p => k * leg c 𝔭 p + -1 * (u p + s * (c p).mirror.z) := ⟨_, rfl⟩
  have dE : IsDivisor E := e ▸ (div.const_mul k).add ((this.add (slow.const_mul s)).const_mul _)
  have apart := cl_mul_cl X.isDivisor ((dE.max .zero).add (dE.const_mul (-1))) fun p => or_iff_not_imp_right.2 fun no => by
    rw [eq, h.order_inf a b, min_eq_left, sub_self]
    obtain o | o := (leg_nonneg c 𝔭 p).eq_or_lt'
    · exact (h.below a).elim fun _ l => (le_of_abs_le (l.2 p)).trans (by simpa [o] using h.nonneg_order b.1 p)
    · exact deep p o ((below p (sharp_of_leg o)).trans_lt' (lt_of_not_ge fun l => no (by rw [max_eq_left (by rw [e]; dsimp; linarith)]; ring)))
  have square := cl_mul_cl fast div fun p => (leg_nonneg c 𝔭 p).eq_or_lt'.symm.imp_left sharp_of_leg
  have key := Meets.nonneg (H := Fin.cons _ fun _ => g) (dE.max .zero) (fun _ => le_max_right ..) (Fin.cases X fun _ => convex)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at key
  nth_rw 2 [cl_add] at apart
  rw [cl_mul, neg_one_smul, mul_add, mul_neg, add_neg_eq_zero] at apart
  rw [mul_left_comm, ← mul_assoc, apart, e] at key
  simp [cl_add, cl_mul, Meets.cl_unit mem, Meets.cl_unit unit, mul_add, square, -neg_mul, neg_mul (α := Graph.Cycle P)] at key
  simp only [Nat.succ_sub_one] at pos
  nlinarith [mul_pos (mul_pos t0 s0) pos]

include h

theorem cross_eq {r} (a : Profile ψ) (early : Early r ψ) (pos : 0 < r) (eq : ∀ᶠ p in h.deep 𝔭 1, τ p ψ = leg c 𝔭 p) :
    ∀ᵐ v, 0 < prime R 𝔭 v → cross R ψ v = step 𝔭 * prime R 𝔭 v := by
  have b := early.off a pos; have s : 0 < step 𝔭 := GraphBandOrders.step_pos
  obtain ⟨⟨ω, o, lower⟩, ω', o', upper⟩ := And.intro (h.exists_lower (𝔭 := 𝔭) (σ := 1) a b (by simp)) (h.exists_upper (𝔭 := 𝔭) (σ := 1) a b (by simp) early (by simpa))
  have val (q : ℝ) (p) : w p (q • prime R 𝔭) = (c p).zFin 𝔭 * q := by simp [(h.rules p).prime, mul_comm]
  have x (q : {q : ℚ // step 𝔭 < q}) (j : ℕ) : ∀ᵐ v, 0 < prime R 𝔭 v → cross R ψ v ≤ q * prime R 𝔭 v + 1 / (j + 1) * cross R ω v := by
    obtain ⟨⟨Q, k, off, -, l, deep⟩, m, big⟩ := And.intro (lower _ (Nat.one_div_pos_of_nat (n := j))) (exists_nat_gt (q : ℝ))
    filter_upwards [h.le_of_deep wide (cross_under k off m) (smul_under (q := q) (mod_cast (s.trans q.2).le) prime_under) (((deep m).and eq).mono fun p e =>
      e.1.trans (by rw [e.2, val]; exact mul_le_mul_of_nonneg_left q.2.le ((c p).zFin_nonneg 𝔭)))] with v k z
    exact (cross_le b off o l v).trans (add_le_add_left ((min_le_iff.1 k).resolve_right (mul_lt_mul_of_pos_right big z).not_ge) _)
  have y (q : {q : ℚ // 0 ≤ q ∧ q < step 𝔭}) (j : ℕ) : ∀ᵐ v, q * prime R 𝔭 v ≤ cross R ψ v + 1 / (j + 1) * cross R ω' v := by
    obtain ⟨Q, k, off, -, l, deep⟩ := upper _ (Nat.one_div_pos_of_nat (n := j))
    obtain ⟨m, deep⟩ := deep.exists
    filter_upwards [h.le_of_deep wide (smul_under q.2.1 prime_under) (cross_under k off m) ((deep.and eq).mono fun p e =>
      e.1.trans' (by rw [e.2, val]; exact mul_le_mul_of_nonneg_left q.2.2.le ((c p).zFin_nonneg 𝔭)))] with v k
    exact (le_min_iff.1 k).1.trans (cross_le off b o' l v)
  simp only [← ae_all_iff] at x y
  have lim {a b c : ℝ} (l : ∀ j : ℕ, a ≤ b + 1 / (j + 1) * c) : a ≤ b := by
    simpa only [zero_mul, add_zero] using ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const c).const_add b) l
  filter_upwards [x, y] with v x y z
  refine (div_eq_iff z.ne').1 (le_antisymm (le_of_forall_lt_rat_imp_le fun q l => (div_le_iff₀ z).2 (lim (x ⟨q, l⟩ · z))) (le_of_forall_rat_lt_imp_le fun q l => ?_))
  exact (Rat.cast_le.2 (le_max_left q 0)).trans ((le_div_iff₀ z).2 (lim (y ⟨max q 0, by simp [l, s]⟩)))

theorem cross_plateau (𝔭 : Place (Fld n)) (big : 2 ≤ step 𝔭) : ∀ᵐ v, 0 < prime R 𝔭 v →
    cross R (plateau (flow Γ) n (step 𝔭) (1 / 8)) v = step 𝔭 * prime R 𝔭 v ∧ R.curve.κ v (level Z (-step 𝔭)) ≠ 0 := by
  have e (j : ℕ) : 0 < (1 / 8 / (j + 1) : ℝ) ∧ (1 / 8 / (j + 1) : ℝ) ≤ 1 / 8 := ⟨by positivity, div_le_self (by simp) (by simp)⟩
  filter_upwards [ae_all_iff.2 fun j => h.cross_eq wide (profile_plateau (e j).1) (early_plateau (e j).1) (by linarith [e j]) (h.deep_plateau 𝔭 (e j).1 (e j).2)] with v k z
  refine ⟨by simpa using k 0 z, fun null => (mul_pos GraphBandOrders.step_pos z).ne' (tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr fun j => (k j z).symm) ?_)⟩
  rw [← integral_zero Z ℝ (μ := R.curve.κ v)]
  refine tendsto_integral_of_dominated_convergence _ (fun j => (Fast.within_band_of_profile (profile_plateau (e j).1)).1.aestronglyMeasurable)
    ((R.curve.radon_κ v).integrable ((early_plateau (Y := flow Γ) (n := n) (ℓ := step 𝔭) (ε := 1 / 8) (by simp)).off (profile_plateau (by simp)) (by linarith)).within)
    (fun j => .of_forall fun u => (abs_of_nonneg ((Fast.within_band_of_profile (profile_plateau (e j).1)).3 u)).trans_le (Fast.band_le_band_iff.2 (fun y => ?_) u))
    ((measure_eq_zero_iff_ae_notMem.1 null).mono (forall_inv (Γ := Γ) (fun y ne => tendsto_nhds_of_eventually_eq ?_) fun _ m _ => by simp [band_inv_eq_zero_of_notMem Γ _ m]))
  · simp only [plateau, Graph.Base.cut, abs_div (_ - _)]; gcongr _ * max 0 (min 1 (_ - _ / |?_|)); exact (e j).2
  filter_upwards [((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))).const_div_atTop (1 / 8 : ℝ)).eventually_le_const
    (u := |(flow Γ).pos y - step 𝔭| / 2) (by simpa [sub_eq_zero] using ne)] with j l
  rw [Fast.band_inv_incl_eq_finrank_mul, plateau_zero (e j).1 (by linarith), mul_zero]

theorem degree_near_one (lie : Z.Lie) {Fr : DegOne (Fld n) → flow Γ} (even : IsEven R Fr) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ v : DegOne (Fld n) in cofinite, ∀ ψ, Profile ψ → ψ ≤ 1 →
    Early 1 ψ → |degree R v.1 ψ - log (pnorm v.1) / pnorm v.1 * classMean ψ (Fr v)| ≤ log (pnorm v.1) / pnorm v.1 * ε := by
  have := Zeros.riemann GaussianFoundations.Main.riemann; have := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  have t : Tendsto (Close.below (F := Fld n)) cofinite cofinite := le_cofinite_iff_eventually_ne.2 fun p =>
    ((Close.tendsto_log.eventually_gt_atTop (log p)).mono fun v l e => l.ne (e ▸ rfl) : ∀ᶠ v in _, Close.below v ≠ p)
  filter_upwards [even _ (half_pos pos), t.eventually (Crossings.eventually_unramified R.curve ⟨.id Z, Function.surjective_id, fun _ => rfl⟩ lie),
    Close.tendsto_log.eventually_ge_atTop 2, Close.tendsto_log.eventually_ge_atTop (4 / ε)] with v even unram big large ψ a le early
  obtain ⟨F, meas, at_, frob⟩ := Crossings.exists_frob R.curve ⟨.id Z, Function.surjective_id, fun _ => rfl⟩ (Close.below v)
  obtain ⟨F', meas', back⟩ : ∃ F' : _ → flow Γ, Measurable F' ∧ ∀ x, F x ∈ Γ.group → F x = Fast.incl Γ (F' x) :=
    have i := (Fast.isOpenEmbedding_incl Γ).measurableEmbedding
    ⟨_, i.measurable_invFun.comp meas, fun x m => congrArg (Fast.incl Γ) (i.leftInverse_invFun ⟨F x, m⟩).symm⟩
  have exact := h.cross_plateau wide v.1 big
  have d := Link.field_degree_pos (n := n)
  rw [show step v.1 = log (pnorm v.1) from rfl] at exact
  rw [show pnorm v.1 = (Close.below v).1 from rfl] at *
  generalize Close.below v = p at *
  have two := Crossings.two_le p
  have key : ∀ᵐ x, 0 < prime R v.1 x → (∀ u ∈ R.curve.stab x, |Z.pos u - log p| < 1 / 2 → u = Fast.incl Γ (F' x)) ∧
      |cross R ψ x - log p / p * (fdeg n * prime R v.1 x * ψ (F' x))| ≤ log p / p * (2 / p) * (fdeg n * prime R v.1 x) := by
    filter_upwards [exact, ae_cross (R := R) (Γ := Γ) p, R.curve.isLocal, (frob unram).image_stab] with x k near loc stab z
    obtain ⟨eq, ne⟩ := k z
    replace stab (u) (m : u ∈ R.curve.stab x) : ∃ j : ℤ, F x ^ j = u := (stab (div_pos (by
      rw [← loc.real_inv (S := level Z (log p)) subset_rfl, Crossings.level_inv]
      exact mul_pos (ENNReal.toReal_pos ne (loc.radon.level (by linarith))) (exp_pos _)) (by linarith))).le ⟨u, m, rfl⟩
    specialize near _ (at_ x) stab
    have one := near (plateau _ n (log p) (1 / 8)) (profile_plateau (by simp)) ((early_plateau (by simp)).mono (by linarith)) 0 le_rfl
      fun y l => (plateau_zero (by simp) (le_abs.2 (.inl (by linarith)))).le
    rw [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero, eq] at one
    have e := back x (not_not.1 fun m => (show 0 < log p * prime R v.1 x by positivity).ne' (by rw [one, band_inv_eq_zero_of_notMem Γ _ m, mul_zero]))
    refine ⟨fun u m l => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := stab u m
      have : |(j : ℝ) - 1| < 1 := by simp only [Z.pos_zpow, at_, abs_lt] at l ⊢; constructor <;> nlinarith
      rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this : |j - 1| < 1)), zpow_one, e]
    have := near ψ a early 1 zero_le_one fun y _ => le y
    rw [e, Fast.band_inv_incl_eq_finrank_mul] at this one
    rw [plateau, ← pos_incl, ← e, at_, Link.cut_eq_one (by simp), Crossings.exp_log, ← div_eq_iff (by positivity)] at one
    rw [← one] at this; convert this using 1
    · congr 2; field_simp
    · field_simp
  have i : Integrable fun x => fdeg n * prime R v.1 x := (Places.integrable_order _).const_mul _
  have j := i.mul_bdd (g := (ψ <| F' ·)) (a.2.measurable.comp meas').aestronglyMeasurable (.of_forall fun x => (abs_of_nonneg (a.1 _)).trans_le (le _) : ∀ᵐ x, _ ≤ (1 : ℝ))
  have m : MeasurableSet {x | 0 < prime R v.1 x} := measurableSet_lt measurable_const (Places.measurable_order _)
  have close : |degree R v.1 ψ - log p / p * ∫ x, fdeg n * prime R v.1 x * ψ (F' x)| ≤ log p / p * (2 / p) * 1 := by
    rw [degree, ← integral_indicator m, ← integral_const_mul, ← integral_sub ((early.off a one_pos).stable.integrable.indicator m) (j.const_mul _),
      ← Link.integral_spot R (some v.1), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (G := ℝ) (i.const_mul _) (key.mono fun x k => ?_)
    obtain z | z := (show 0 ≤ prime R v.1 x from Places.order_nonneg ..).eq_or_lt'
    · have : 0 ≤ Link.spot R (some v.1) x := Link.spot_nonneg R _ x; simp [z]; positivity
    · rw [Set.indicator_of_mem (by exact z)]; exact (k z).2
  grw [abs_sub_le _ (log p / p * ∫ x, fdeg n * prime R v.1 x * ψ (F' x)), close, ← mul_sub, abs_mul,
    even F' meas' (key.mono fun _ k z => (k z).1) ψ a.2 fun y => ⟨a.1 y, le y⟩, abs_of_nonneg (by positivity), mul_one, ← mul_add]
  gcongr _ * ?_
  grw [← large.trans (log_le_self (by positivity))]; exact le_of_eq (by field_simp; ring)

theorem degree_near (lie : Z.Lie) {Fr : DegOne (Fld n) → flow Γ} (even : IsEven R Fr) {M ε : ℝ} (pos : 0 < ε) : ∀ᶠ v : DegOne (Fld n) in cofinite, ∀ ψ, Profile ψ →
    (∀ y, ψ y ≤ M) → Early 1 ψ → |degree R v.1 ψ - log (pnorm v.1) / pnorm v.1 * classMean ψ (Fr v)| ≤ log (pnorm v.1) / pnorm v.1 * ε := by
  obtain ⟨t, z, small⟩ := exists_pos_mul_lt one_pos M
  filter_upwards [h.degree_near_one wide lie even (mul_pos z pos)] with v near ψ a le e
  have := near _ (a.smul z.le) (fun y => by dsimp; grw [le, mul_comm, small]) ⟨(a.smul z.le).2, (a.smul z.le).mild, fun l => by simp [e.3 l]⟩
  simpa only [degree, classMean, cross_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm _ t, ← mul_sub, abs_mul, abs_of_pos z, mul_le_mul_iff_right₀ z] using this

end Sharp
end FormsAsCovers.Summit.Cover
