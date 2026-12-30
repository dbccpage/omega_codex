import Gln.GaussianModel.FiniteCovers.Probes.Zeros.CombPrimes
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Layers
import Gln.GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace FiniteCoverTheory.Probes.Zeros
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {M : Marking P} {w : ℕ} {β : Z → ℝ} {ξ η Q R H h' b e ε : ℝ}
  {T : Finset Nat.Primes} {h : Nat.Primes → ℝ} {p q : Nat.Primes} {Δ : Nat.Primes → L.Place → ℝ}

theorem high_mono (pr : M.Probed w β ξ η Q R) {k C : ℕ} (l : k ≤ C) (high : R * Q ^ C ≤ exp ξ) : R * Q ^ k ≤ exp ξ :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [two_le pr]) l) (by linarith [pr.one_le])).trans high

theorem meanOn_map_le {α γ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice γ] [BoundedOrder γ] [RankLattice γ] {f : Flag.Map α γ} (sp : f.IsSpec)
    {τ σ : GaussianFoundations.Flag α} (sc : σ.LawSupportedIn (Icc (-b) b)) (b0 : 0 ≤ b) (d : dist τ σ ≤ ε) (N : α) :
    (τ.map f).meanOn (f N) - τ.mean ≤ (∫ t in -b..b, cork (f (σ t) ⊔ f N)) - b * (rk (⊤ : α) - rk N) + 2 * ε := by
  have i := integral_corank_sup (sc.map f) (neg_nonpos.2 b0) b0 (f N)
  rw [sp.mean, cork, ← f.top, sp.rk_eq, sp.rk_eq] at i
  simp only [Flag.map_apply] at i
  linarith [meanOn_sub_le (τ.map f) (σ.map f) (f N), sp.dist_le τ σ, (abs_le.1 (abs_mean_sub_le τ σ)).1]

abbrev marks (M : Marking P) (w : ℕ) (β : Z → ℝ) (θ : Z) : Jets (P.K w β) := jet _ (cellwise (P.K w) β (M.seen θ))

namespace Meets

variable (m : Meets M w β η H T h h') (pr : M.Probed w β ξ η Q R) (c : M.SeparatedStripHypotheses β ξ η Q H)
include m pr c

theorem redAt_poly_le (g : p ∈ P.good) (lt : h' < h p) : ∀ᵐ v ∂placesOver P.D p, letI a := (h p - h') * exp ξ * (log p / p) * P.D.ord p v
    redAt v a (M.poly w) ≤ redAt v a (marks M w β (P.θ (p, v))).1 := by
  filter_upwards [P.ae_at g, ae_liesOver P.D p, P.ae_fibred g] with v t r G
  have b := pr.probe
  have d := sub_pos.2 lt
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have a0 := mul_pos (mul_pos (mul_pos d (exp_pos ξ)) (weight_pos p)) t.ord_pos
  have : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))
  replace G := G ξ b.profile (b.mass_lt (width_pos pr)) (fun z e => ⟨(b.pos_mem e).1, by linarith [(b.pos_mem e).2, b.η_le]⟩) _ a0
  have ea : (h p - h') * exp ξ / p * log p * P.D.ord p v = (h p - h') * exp ξ * (log p / p) * P.D.ord p v := by ring
  generalize (h p - h') * exp ξ * (log p / p) * P.D.ord p v = a at *
  have N := stepwise_seen c (P.θ (p, v))
  have W := inW_seen M (P.θ (p, v))
  refine le_trans ?_ ((redAt v a).mono le_sup_left)
  rw [← redMap_apply (Q := cellwise ..), (b.fibred (width_pos pr)).map_cellwise N W (isSpec_redMap v a) G fun z => on_redAt (W z)]
  simp only [redMap_apply]
  rw [G.cellwise_eq_glue (N.comp (redAt v a ·)) (fun z => on_redAt (W z)) (N.isPartition β) (X := (redAt v a ·)) fun _ _ _ k _ => by rw [eq_of_mem_cellOf k], le_glue_iff]
  intro X x
  obtain ⟨z, x⟩ := N.finite.mem_toFinset.1 x
  by_cases top : X = ⊤
  · simp [top]
  have o := isOpen_cellOf (M.seen (P.θ (p, v))) X
  have o' := o.preimage (continuous_mul_const (P.θ (p, v)))
  have mk {z} (k : z ∈ cellOf (M.seen (P.θ (p, v))) X) := not_not.1 (mt seen_eq_top.2 ((eq_of_mem_cellOf k).trans_ne top))
  have mw : mass M.ψ < w := by linarith [pr.width.1]
  have F := P.fibred M.profile mw
  refine ((redAt v a).mono (F.cellwise_le M.stepwise o' (X := X) fun z k _ => by simpa [seen_of_marked (mk k)] using eq_of_mem_cellOf k)).trans ?_
  rw [sup_comm X, redAt_sup_indep ⟨P.sites, P.on_K .., x ▸ W z⟩, sup_comm]
  refine sup_le_sup_left (ReductionLE.le (ea ▸ t.crossing 1 (M.profile.onOpen o') (b.profile.onOpen o) ((mass_mono (M.profile.onOpen o').profile M.profile.profile
    (indicator_le_self' fun z _ => M.profile.nonneg z)).trans_lt mw) (by positivity) fun z e => ?_) r.regular a0) _
  simp only [pow_one, Plane.M_frob] at e ⊢
  obtain ⟨k, n⟩ := indicator_apply_ne_zero.1 e.ne'
  have ψ := (m.marked (P.pos_θ (p, v)) n (mk k)).2
  have l := (b.exp_mem n).1
  rw [mul_inv_cancel_right] at ψ; rw [Z.exp_mul, Flow.exp.eq_1 _ (P.θ _), P.pos_θ, exp_log p0] at l
  rw [indicator_of_mem k, indicator_of_mem (a := z) (by exact k), ψ]
  have : (h p - h') * exp ξ / p / Z.exp z ≤ h p - h' := by rw [div_le_iff₀ (Z.exp_pos z), div_le_iff₀ p0, mul_assoc]; gcongr
  linarith [m.thin (z * P.θ (p, v))]

variable (high : R * Q ^ 6 ≤ exp ξ) (g : q ∈ P.good) (good : ∀ p ∈ T, p ∈ P.good ∧ p ≠ q) (deep : ∀ p v, h p * exp ξ * (log p / p) ≤ Δ p v)
include high g good deep

theorem upper_corank_of_height_le {Y : Jets (P.K w β)} (y : Bdl Y.1) (e0 : 0 ≤ e) (cheap : ht Y.1 ≤ comass β * (1 - rk Y + e)) :
    Upper P.D T (fun p v => letI red := redJets v (Δ p v * P.D.ord p v) (P.K w β)
      h p * cork (red Y ⊔ red (marks M w β (P.θ (p, v))))) ((M.on w β).meanOn Y - M.mean + (33 + log q) * w * (η + e)) := by
  have η0 := pr.probe.η_pos
  have h0 : 0 ≤ h' := (pr.probe.profile.nonneg 1).trans (m.thin 1)
  refine (((upper_step pr high g (fun k => (good q k).2 rfl) (fun p => le_max_right (h p - h') 0) y e0 cheap).add (.const _ _ fun _ => h')).add
    ((Upper.const _ _ h).mul (c := 2 * η) (by positivity))).mono ?_ fun p k => ?_
  · nlinarith [m.sum_thin, m.sum_thickness_le, two_le_width pr]
  obtain l | l := le_or_gt (h p) h'
  · refine .of_forall fun v => (mul_le_of_le_one_right (m.thick p k).1.le ((sub_le_self _ (rk_nonneg _)).trans (Jets.rk_le_one _))).trans ?_
    rw [max_eq_right (by linarith)]; nlinarith [(m.thick p k).1]
  filter_upwards [m.redAt_poly_le pr c (good p k).1 l, ae_liesOver P.D p] with v le r
  have d := sub_pos.2 l
  have := weight_pos p
  have := r.pos
  rw [max_eq_left d.le]
  generalize marks M w β (P.θ (p, v)) = N at *
  have x := SlidingFunctions.Cells.exc_redAt_le_exc_redAt_of_le r.regular (s := (h p - h') * exp ξ * (log p / p) * P.D.ord p v) (d := Δ p v * P.D.ord p v) (by positivity)
    (by grw [← deep, sub_le_self _ h0]) N.1 Y.1
  generalize (h p - h') * exp ξ * (log p / p) * P.D.ord p v = a at *
  generalize Δ p v * P.D.ord p v = a' at *
  have a₁ : cork (redJets v a' _ Y ⊔ redJets v a' _ N) ≤ 1 := (sub_le_self _ (rk_nonneg _)).trans (Jets.rk_le_one _)
  have a₂ : cork (redJets v a' _ Y ⊔ redJets v a' _ N) ≤ cork (redAt v a (M.poly w) ⊔ redAt v a Y.1) / cork (P.K w β) := by
    rw [le_div_iff₀' (by rw [(pr.probe.fibred (width_pos pr)).jetCorank_eq_mass_div₂]; exact div_pos pr.probe.pos (mod_cast width_pos pr)),
      show cork (P.K w β) = cork (redAt v a' (P.K w β)) by simp [cork], corank_mul_corank]
    refine le_trans ?_ (jetCorank_anti (sup_le_sup_right le _))
    simp only [exc, Spec.rk_eq] at x
    simp [cork, sup_comm (redAt v a' Y.1)]; linarith
  linarith [mul_le_mul_of_nonneg_left a₁ h0, mul_le_mul_of_nonneg_left a₂ d.le, mul_nonneg h0 η0.le]

theorem upper_pair {τ : GaussianFoundations.Flag (Jets (P.K w β))} (b0 : 0 < b) (price : P.TruncatedHeightBoundPrice w β b ε τ) :
    Upper P.D T (fun p v => letI red := redJets v (Δ p v * P.D.ord p v) (P.K w β)
      h p * ((τ.map red).meanOn (red (marks M w β (P.θ (p, v)))) - τ.mean)) (pair (M.on w β) τ + (85 + 2 * log q) * w * (b * η + ε)) := by
  obtain ⟨σ, d, sc, cheap⟩ := price
  have ε0 := dist_nonneg.trans d
  have η0 := pr.probe.η_pos
  have nb := neg_nonpos.2 b0.le
  have μ := pr.probe.pos
  have w2 := two_le_width pr
  have G : Monotone fun t => (M.on w β).meanOn (σ t) - M.mean := fun _ _ l =>
    sub_le_sub_right (antitone_meanOn (M.on_lawSupportedIn_Icc w β) (neg_nonpos.2 (mass_nonneg M.profile.profile)) (σ.antitone l)) _
  have U := Upper.integral (fun t => m.upper_corank_of_height_le pr c high g good deep (cheap t).1 (by positivity) (cheap t).2)
    (fun p k v _ _ l => by have := (m.thick p k).1; beta_reduce; gcongr) (G.add_const ((33 + log q) * w * (η + ε / b))) (nb.trans b0.le) (mul_pos b0 η0)
  refine ((U.add (m.upper.mul b0.le)).add ((Upper.const _ _ h).mul (c := 2 * ε) (by positivity))).of_le ?_ fun p k v => ?_
  · rw [intervalIntegral.integral_add G.intervalIntegrable intervalIntegrable_const, ← pr.free.mean_on μ, integral_meanOn sc nb b0.le,
      intervalIntegral.integral_const, show (b - -b) • ((33 + log q) * w * (η + ε / b)) = 2 * (33 + log q) * w * (b * η + ε) by rw [smul_eq_mul]; field_simp; ring]
    have := (abs_le.1 (Existence.Flags.abs_pair_sub (c := w) ((M.on_lawSupportedIn_Icc w β).mono (Icc_subset_Icc (by linarith [pr.width.1]) w.cast_nonneg)) τ σ)).1
    rw [Flag.pair_comm τ, Flag.pair_comm σ] at this
    linarith only [this, mul_le_mul_of_nonneg_left m.sum_thickness_le ε0, mul_le_mul_of_nonneg_left w2 (mul_pos b0 η0).le, mul_pos b0 η0,
      mul_le_mul_of_nonneg_left d w.cast_nonneg]
  have := mul_le_mul_of_nonneg_left (meanOn_map_le (isSpec_redJets v (Δ p v * P.D.ord p v) (P.K w β)) sc b0.le d (marks M w β (P.θ (p, v)))) (m.thick p k).1.le
  rw [(pr.probe.fibred (width_pos pr)).rk_jets_top μ, rk_jet] at this
  rw [intervalIntegral.integral_const_mul]; linarith only [this]

end Meets

theorem exists_upper (rate : HasRate P.D P.θ) : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w β ξ η Q R H b ε τ⦄, M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b →
    P.TruncatedHeightBoundPrice w β b ε τ → ∃ T h h', ↑T ⊆ P.good ∧ Meets M w β η H T h h' ∧ ∀ Δ : Nat.Primes → L.Place → ℝ, (∀ p v, h p * exp ξ * (log p / p) ≤ Δ p v) →
      Upper P.D T (fun p v => letI red := redJets v (Δ p v * P.D.ord p v) (P.K w β)
        h p * ((τ.map red).meanOn (red (marks M w β (P.θ (p, v)))) - τ.mean)) (pair (M.on w β) τ + C * w * (b * η + ε)) := by
  obtain ⟨q, g⟩ := exists_good P
  obtain ⟨C, H⟩ := exists_meets rate (P.eventually_good.and (eventually_cofinite_ne q))
  refine ⟨C + 6 + ⌈85 + 2 * log q⌉₊, fun M w β ξ η Q R _ b ε τ pr c high b0 price => ?_⟩
  have hi {k} (l : k ≤ C + 6 + ⌈85 + 2 * log q⌉₊) := high_mono pr l high
  obtain ⟨T, h, h', good, m⟩ := H pr c ((le_mul_of_one_le_left (pow_nonneg (by linarith [two_le pr]) _) pr.one_le).trans (hi (by omega)))
  refine ⟨T, h, h', fun p k => (good p k).1, m, fun Δ deep => (m.upper_pair pr c (hi (by omega)) g good deep b0 price).of_le ?_ fun _ _ _ => le_rfl⟩
  have := pr.probe.η_pos
  have := dist_nonneg.trans price.choose_spec.1
  gcongr; exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))

end FiniteCoverTheory.Probes.Zeros
