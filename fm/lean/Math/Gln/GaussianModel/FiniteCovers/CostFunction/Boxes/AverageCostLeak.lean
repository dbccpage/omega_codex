import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Divisor
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Height
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.LowCostFlags

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band Cost.Box

namespace Cost.Box

theorem riemann_sum {a : ℝ → ℝ} (m : Antitone a) (l : ℝ) {h : ℝ} (p : 0 ≤ h) :
    ∀ n : ℕ, h * ∑ j ∈ Finset.range n, a (l + j * h) - ∫ t in l..l + n * h, a t ∈ Icc 0 (h * (a l - a (l + n * h)))
  | 0 => by simp
  | n + 1 => by
    have k : l + n * h ≤ l + (n + 1) * h := by linarith
    have u := intervalIntegral.integral_mono_on (μ := volume) k m.intervalIntegrable intervalIntegrable_const fun _ o => m o.1
    have d := intervalIntegral.integral_mono_on (μ := volume) k intervalIntegrable_const m.intervalIntegrable fun _ o => m o.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at u d
    rw [Finset.sum_range_succ, Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := l + n * h) m.intervalIntegrable m.intervalIntegrable]
    constructor <;> linarith [(riemann_sum m l p n).1, (riemann_sum m l p n).2]

theorem fubini_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : Ω → ℝ → ℝ} {l r η : ℝ} (k : l ≤ r)
    (ma : ∀ v, Antitone (a v)) (mb : ∀ v, Antitone (b v)) (ia : ∀ t, Integrable (a · t) μ) (ib : ∀ t, Integrable (b · t) μ)
    (h : ∀ᵐ v ∂μ, ∫ t in l..r, a v t - b v t ≤ η) : ∃ c ≤ η, Integrates ((Ioc l r).indicator fun t => (∫ v, a v t ∂μ) - ∫ v, b v t ∂μ) c := by
  have A : Antitone fun t => ∫ v, a v t ∂μ := fun _ _ o => integral_mono (ia _) (ia _) fun v => ma v o
  have B : Antitone fun t => ∫ v, b v t ∂μ := fun _ _ o => integral_mono (ib _) (ib _) fun v => mb v o
  refine ⟨_, ?_, integrates_Ioc k (A.intervalIntegrable.sub B.intervalIntegrable)⟩
  refine ge_of_tendsto (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat (r - l)).mul_const
    ((∫ v, a v l ∂μ) - (∫ v, a v r ∂μ) + ((∫ v, b v l ∂μ) - ∫ v, b v r ∂μ))).const_add η) ((eventually_gt_atTop 0).mono fun n p => ?_)
  have z : 0 ≤ (r - l) / n := div_nonneg (sub_nonneg.2 k) n.cast_nonneg
  have e : l + n * ((r - l) / n) = r := by field_simp; ring
  generalize (r - l) / n = s at z e
  have R {a} (m : Antitone a) := e ▸ riemann_sum m l z n
  have ja := (integrable_finsetSum (Finset.range n) fun j _ => ia (l + j * s)).const_mul s
  have jb := (integrable_finsetSum (Finset.range n) fun j _ => ib (l + j * s)).const_mul s
  have j := ((ia l).sub' (ia r)).const_mul s
  have := integral_mono_ae ((ja.sub' jb).sub' j) (integrable_const η) (h.mono fun v h => by
    rw [intervalIntegral.integral_sub (ma v).intervalIntegrable (mb v).intervalIntegrable] at h
    dsimp only; linarith [(R (ma v)).2, (R (mb v)).1])
  rw [integral_sub (ja.sub' jb) j, integral_sub ja jb] at this
  simp only [integral_const_mul, integral_finsetSum _ fun _ _ => ia _, integral_finsetSum _ fun _ _ => ib _, integral_sub (ia l) (ia r), integral_const,
    probReal_univ, one_smul] at this
  rw [intervalIntegral.integral_sub A.intervalIntegrable B.intervalIntegrable]
  linarith [(R A).1, (R B).2]

end Cost.Box

variable {P : Plane L Z} {M : Marking P}

theorem Plane.Band.Crossing.leak_defect_average_le {B : P.Band} (X : B.Crossing) (f : M.Free B.w B.ψ) (f' : M.Free B.w X.β) (k : Bdl B.K) (top : (M.V B.w).height ≠ ⊤)
    {g : Nat.Primes → P.Gates} {η : ℝ} (h : ∀ p ∈ X.S, ∀ᵐ v ∂placesOver P.D p, ∀ g' : P.Gates, (g'.1 = fun z => (g p).1 (z * (P.θ (p, v))⁻¹)) →
      moves (B := X.probe) g' (M.on B.w X.β) ≤ η) :
    X.len * X.crossingFlagDefectLeak g (M.on B.w B.ψ) ≤ X.len * η + 2 * ((M.V B.w).height.toReal + mass M.ψ * ht B.K) := by
  have m0 : -mass M.ψ ≤ 0 := neg_nonpos.2 (integral_nonneg M.profile.nonneg)
  set Y : B.BandFlag := M.on B.w B.ψ
  let U : X.probe.BandFlag := M.on B.w X.β
  have key (p : X.S) : ∃ c ≤ η, Integrates ((Ioc (-mass M.ψ) 0).indicator fun t =>
      X.span p (g p • Y t).1 (Y t).1 - rk (Y t) - 2 * X.beyond p (Y t).1 (M.V B.w t)) c := by
    obtain ⟨p, m⟩ := p
    let a v t := rk (X.hat p v (g p • Y t).1 ⊔ X.hat p v (Y t).1) + 2 * rk (X.hat p v (M.V B.w t))
    let b v t := 2 * rk (X.hat p v (Y t).1) + rk (Y t)
    have ma v : Antitone (a v) := fun _ _ l => add_le_add (rk_mono (sup_le_sup ((X.hat p v).mono ((g p • Y).antitone l)) ((X.hat p v).mono (Y.antitone l))))
      (mul_le_mul_of_nonneg_left (rk_mono ((X.hat p v).mono ((M.V _).antitone l))) two_pos.le)
    have mb v : Antitone (b v) := fun _ _ l => add_le_add (mul_le_mul_of_nonneg_left (rk_mono ((X.hat p v).mono (Y.antitone l))) two_pos.le) (rk_mono (Y.antitone l))
    have i A := (X.integrable_rk A m).const_mul 2
    convert fubini_le (μ := placesOver P.D p) (η := η) m0 ma mb (fun t => (X.integrable _ _ m).add (i _)) (fun t => (i _).add (integrable_const _)) ?_ using 6 with c t
    · have e : X.span p (Y t).1 (M.V B.w t) = X.share p (Y t).1 :=
        le_antisymm (X.span_mono m le_rfl le_sup_left) (X.span_bot p _ ▸ X.span_mono m le_rfl bot_le)
      simp only [a, b, integral_add (X.integrable _ _ m) (i _), integral_add (i _) (integrable_const _), integral_const_mul, ← share_eq, beyond, e]
      simp [span]; ring
    filter_upwards [X.ae_at m, h p m] with v t h
    let g' : P.Gates := ⟨fun z => (g p).1 (z * (P.θ (p, v))⁻¹), (g p).2.1.mul_right _, fun _ => (g p).2.2 _⟩
    obtain ⟨F, emb, e, e'⟩ := t.exists_gate_on_crossing (g p)
    refine ((integrates_Ioc m0 ((ma v).intervalIntegrable.sub (mb v).intervalIntegrable)).le (integrates_dist (g' • U) U) fun t =>
      indicator_apply_le' (fun _ => ?_) fun _ => dist_nonneg).trans (h g' rfl)
    have r (A : X.probe.J) : rk (X.hat p v A.1) = rk A := by
      rw [hat_apply, rk_jet, Jets.rk_def, sh, sh, corank_reduction, excess_of_ge₂ ((X.red p v).mono (X := X.K) A.ge), excess_of_ge₂ A.ge, Spec.rk_eq, Spec.rk_eq]; rfl
    have s : rk (X.hat p v (g' • U t).1 ⊔ X.hat p v (U t).1) ≤ _ := (rk_mono ((X.hat p v).le_sup (g' • U t).1 (U t).1)).trans (r (g' • U t ⊔ U t)).le
    have u : exc (X.hat p v (Y t).1) (X.hat p v (U t).1) ≤ rk (X.hat p v (Y t).1) - rk (X.hat p v (M.V B.w t)) :=
      (excess_mono₃ le_rfl ((X.hat p v).mono (le_sup_left : _ ≤ (U t).1))).trans (excess_of_ge₂ ((X.hat p v).mono (le_sup_left : M.V B.w t ≤ (Y t).1))).le
    have u' : exc (X.hat p v (g p • Y t).1) (X.hat p v (g' • U t).1) = exc (X.hat p v (Y t).1) (X.hat p v (U t).1) := by
      simp only [e, e' g' fun _ => rfl, exc, ← emb.sup, emb.rk_eq]
    have same : rk (Y t) = rk (U t) := by rw [← law_Ici, ← law_Ici, f.law_on B.pos, show U.law = _ from f'.law_on X.mass_mem.1]
    simp only [a, b, gate_smul_apply, dist_gate_smul_eq_two_mul_excess]
    linarith [rk_le_rk_add_excess (X.hat p v (g p • Y t).1 ⊔ X.hat p v (Y t).1) (X.hat p v (g' • U t).1 ⊔ X.hat p v (U t).1), exc_nonneg (g' • U t) (U t),
      excess_sup_sup (X.hat p v (g p • Y t).1) (X.hat p v (Y t).1) (X.hat p v (g' • U t).1) (X.hat p v (U t).1), exc.eq_1 (g' • U t) (U t)]
  choose c l i using key
  have j := (X.integrates_spill g Y).mul X.len
  have j' := ((Integrates.sum .univ fun p => (i p).mul (X.Δ p)).mul (cork X.K)).add
    (((integrates_ht top).add (integrates_Ioc (g := fun _ => ht B.K) m0 intervalIntegrable_const)).mul 2)
  refine (j.2.ge.trans ((integral_mono_ae j.1 j'.1 ((ae_finiteHeight top).mono fun t v => ?_)).trans j'.2.le)).trans (add_le_add ?_ (by simp))
  · rcases lt_or_ge 0 t with l | l
    · simp [Y, M.V_of_pos _ l, l.not_ge]
    rcases le_or_gt t (-mass M.ψ) with u | u
    · simp [Y, M.V_of_le _ u, u.not_gt]
    simp only [indicator_of_mem (mem_Ioc.2 ⟨u, l⟩)]
    rw [Finset.sum_coe_sort X.S fun p => X.Δ p * (X.span p (g p • Y t).1 (Y t).1 - rk (Y t) - 2 * X.beyond p (Y t).1 (M.V B.w t)), ← deg_mul_mean, ← mul_assoc,
      ← len, X.mean_sub, X.mean_mul, ← spill]
    have : X.len * X.mean (X.beyond · (Y t).1 (M.V B.w t)) ≤ _ := X.beyond_jet_le v k
    linarith [ht_nonneg (Bdl.inf v k), ht_nonneg (Bdl.sup v k)]
  · rw [len, mul_assoc, deg, Finset.sum_mul, ← Finset.sum_coe_sort X.S]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (l p) (X.pos p p.2).le) (jetCorank_nonneg _)

theorem Cost.Target.average_flag_bounded [Linear Z] (T : Cost.Target P) (low : ∀ z, M.ψ z ≠ 0 → Z.pos z ≤ -1 / 20) (m : mass M.ψ ≤ 1) (b : Bdl (M.poly T.B.w)) {l : ℝ} (p : 0 ≤ l) :
    T.FunctionalBoundedBy (2 * T.B.w * ht (M.poly T.B.w) + mass M.ψ * (h1 ⊥ T.B.K l + mass M.ψ * l)) (M.on T.B.w T.B.ψ) := by
  have m0 : 0 ≤ mass M.ψ := integral_nonneg M.profile.nonneg
  have w : (4 : ℝ) ≤ T.B.w := mod_cast T.le_w
  have f : M.Free T.B.w T.B.ψ := ⟨T.B.profile, fun k => by_contra fun n => (low _ k.1).not_gt (Cost.targetProfileOn_ne_zero.1 n).2.1, by linarith [T.width]⟩
  have s {β} (f : M.Free T.B.w β) (p : 0 < mass β) t : sh (P.K T.B.w β) (M.V T.B.w t) = M.law.real (Ici t) := by rw [← f.law_on p, law_Ici]; simp
  have h := M.height_V_le f.lt b
  have top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have i := (integrates_ht top).add (integrates_Ioc (g := fun _ => h1 ⊥ T.B.K l + mass M.ψ * l) (neg_nonpos.2 m0) intervalIntegrable_const)
  refine (FunctionalBoundedBy.of_jet i.1 ((ae_finiteHeight top).mono fun t v => ⟨M.rat_V f.lt t, v, ?_⟩) fun X t =>
    ((s ⟨X.profile, fun k => by_contra fun n => ?_, by linarith [X.mass_mem.2]⟩ X.mass_mem.1 t).trans (s f T.B.pos t).symm).le).mono ?_
  · rcases lt_or_ge 0 t with l | l
    · simp [M.V_of_pos _ l, l.not_ge, sh_of_le]
    rcases le_or_gt t (-mass M.ψ) with k | k
    · simpa [M.V_of_le _ k, k.not_gt] using mul_le_of_le_one_left (ht_nonneg T.bundle_ambient₂) (sh_le_one T.B.K ⊤)
    rw [indicator_of_mem (mem_Ioc.2 ⟨k, l⟩), s f T.B.pos]
    linarith [f.mul_ht_le T.bundle_ambient₂ v p, mul_le_mul_of_nonneg_right (div_le_self m0 (by linarith : (1 : ℝ) ≤ T.B.w)) p]
  · obtain ⟨ξ, l, h⟩ := X.high; linarith [low _ k.1, (h _ n).1]
  · have := ht_nonneg b
    rw [i.2, intervalIntegral.integral_const, smul_eq_mul]; linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) h]

end FiniteCoverTheory
