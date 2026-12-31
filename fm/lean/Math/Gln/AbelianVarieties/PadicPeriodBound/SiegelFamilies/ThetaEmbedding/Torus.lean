import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.CoordinateDependence
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.Osgood

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace H
open B
variable {g : ℕ} {Ω : Mat ℂ g}

theorem thetaVector_add_four_lattice (hF : Facts g) (s : Sieg Ω) (x l) : ∃ c : ℂ, Xv Ω (x + zr (4 • l)) = c • Xv Ω x := ⟨_, funext fun β => per4 hF s β x l⟩

theorem cone_lim (hF : Facts g) (s : Sieg Ω) {y : ℕ → _} {y₀} (h : ∀ k, ∃ (x : _) (a : ℂ), y k = a • Xv Ω x) (t : Tendsto y atTop (𝓝 y₀)) :
    ∃ (x₀ : _) (a : ℂ), y₀ = a • Xv Ω x₀ ∧ ∃ (φ : ℕ → ℕ) (x : ℕ → Vr g), Tendsto x atTop (𝓝 x₀) ∧ ∀ k, ∃ b : ℂ, y (φ k) = b • Xv Ω (x k) := by
  have h' : ∀ k, ∃ x ∈ Metric.closedBall (0 : Vr g) 4, ∃ a : ℂ, y k = a • Xv Ω x := fun k => by
    obtain ⟨x, a, e⟩ := h k
    obtain ⟨c, hc⟩ := thetaVector_add_four_lattice hF s (x - zr (4 • fun i => ⌊x i / 4⌋)) fun i => ⌊x i / 4⌋
    refine ⟨_, ?_, a * c, by rw [mul_smul, ← hc, sub_add_cancel, e]⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_)
    have := Int.floor_le (x i / 4)
    have := Int.lt_floor_add_one (x i / 4)
    simp only [intToRealVec_four_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
    simp only [zr]
    constructor <;> linarith
  choose x hx a e using h'
  obtain ⟨x₀, -, φ, hφ, u⟩ := (isCompact_closedBall _ _).tendsto_subseq hx
  obtain ⟨β, hβ⟩ := exists_thetaChar_ne_zero hF s x₀
  have t' := fun i => tendsto_pi_nhds.1 (t.comp hφ.tendsto_atTop) i
  have u' := fun i => ((continuous_thetaChar s i).tendsto x₀).comp u
  refine ⟨x₀, y₀ β / X0 Ω β x₀, funext fun i => ?_, φ, _, u, fun k => ⟨_, e _⟩⟩
  have := tendsto_nhds_unique ((t' i).mul (u' β)) (((t' β).mul (u' i)).congr fun k => by simp [e, Xv]; ring)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hβ]
  exact this

theorem smoothPoint_smul_of_isHomogeneous {σ : Type} [Fintype σ] {S : Set (MP σ ℂ)} (h : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) {r x} {a : ℂ} (ha : a ≠ 0) (H : Smt S r x) :
    Smt S r (a • x) := by
  have k : ∀ (a : ℂ) (x : σ → ℂ), Submodule.span ℂ ((fun f i => MvPolynomial.eval (a • x) (MvPolynomial.pderiv i f)) '' S) ≤
      Submodule.span ℂ ((fun f i => MvPolynomial.eval x (MvPolynomial.pderiv i f)) '' S) := fun a x => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨e, he⟩ := h f hf
    simp only [hom_smul he.pderiv]
    exact Submodule.smul_mem _ (a ^ (e - 1)) (Submodule.subset_span ⟨f, hf, rfl⟩)
  have k' := k a⁻¹ (a • x)
  rw [inv_smul_smul₀ ha] at k'
  rw [Smt, le_antisymm (k a x) k']
  exact H

theorem homogeneous_vanishing_eq_torusIdeal (s : Sieg Ω) : {F : MP (CharacteristicVector₂ (g + g)) ℂ | (∃ e, F.IsHomogeneous e) ∧ ∀ m ∈ Set.univ, MvPolynomial.eval (nu Ω m) F = 0} = It Ω := by
  ext F
  refine and_congr_right fun ⟨e, he⟩ => ⟨fun h x => ?_, fun h m _ => ?_⟩
  · rw [thetaVector_eq_factor_smul s, hom_smul he, h _ trivial, mul_zero]
  · obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s m
    rw [eq_inv_factor_smul_thetaVector s, hom_smul he, h, mul_zero]

theorem torus_pts (hF : AH.Facts2 g) (hR : RieRow) (hP : SupRow) (hT : ShtRow) (s : Sieg Ω) :
    ∀ y ∈ Zs (It Ω), Smt (It Ω) g y ∧ ∃ (x : _) (a : ℂ), y = a • Xv Ω x := by
  have F := hF.toFacts
  have T := hT _ g Set.univ (nu Ω) 0 1 isOpen_univ convex_univ (osgood_analyticOnNhd_of_differentiableOn isOpen_univ (nu_diff s).differentiableOn) fun m _ =>
    ⟨Function.ne_iff.2 (nu_ne F s m), fun v c h => nu_imm hF hR hP s m v c fun β => by
      have := congrFun h β
      rwa [show nu Ω = fun v β => AH.hth Ω (ch β) v from rfl, fderiv_pi fun β => AH.holomorphicTheta_differentiable s _ m] at this⟩
  have n1 : ∀ (U : Set (Fin g → ℂ)) y, (∃ m ∈ U ∩ Set.univ, ∃ a : ℂ, y = a • nu Ω m) ↔ ∃ x, NormalizedPeriodMatrix Ω *ᵥ rc x ∈ U ∧ ∃ a : ℂ, y = a • Xv Ω x := fun U y => by
    constructor
    · rintro ⟨m, hm, a, rfl⟩
      obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective s m
      exact ⟨x, hm.1, _, by rw [eq_inv_factor_smul_thetaVector s, smul_smul]⟩
    · rintro ⟨x, hx, a, rfl⟩
      exact ⟨_, ⟨hx, trivial⟩, _, by rw [thetaVector_eq_factor_smul s, smul_smul]⟩
  simp only [homogeneous_vanishing_eq_torusIdeal s, n1, Set.mem_univ (NormalizedPeriodMatrix Ω *ᵥ _), true_and] at T
  have cl : closure {y | ∃ (x : _) (a : ℂ), y = a • Xv Ω x} ⊆ {y | ∃ (x : _) (a : ℂ), y = a • Xv Ω x} := fun y hy => by
    obtain ⟨u, hu, t⟩ := mem_closure_iff_seq_limit.1 hy
    obtain ⟨x, a, e, -⟩ := cone_lim F s hu t
    exact ⟨x, a, e⟩
  obtain ⟨-, T1, T2⟩ := T (dep_one hF s) (MvPolynomial.isHomogeneous_one _ _) (fun h => by simpa using h.2 0) fun y hy => (hy.2 (cl hy.1)).elim
  refine fun y hy => ⟨?_, cl (T1 hy)⟩
  obtain ⟨x, a, rfl⟩ := cl (T1 hy)
  refine smoothPoint_smul_of_isHomogeneous (fun _ h => h.1) (left_ne_zero_of_smul hy.1) ?_
  rw [thetaVector_eq_factor_smul s]
  refine smoothPoint_smul_of_isHomogeneous (fun _ h => h.1) (fac_ne x) (T2 _ trivial fun U hU => ?_)
  by_contra c
  obtain ⟨u, t, hu⟩ := exists_seq_forall_of_frequently (not_eventually.1 c)
  obtain ⟨x₀, b, e, φ, w, tw, hw⟩ := cone_lim F s (fun k => cl (T1 (Classical.not_imp.1 (hu k)).1)) t
  obtain ⟨l, hl⟩ := ((hP g Ω s x).2 x₀).1 ⟨_, by rw [thetaVector_eq_factor_smul s, e, smul_smul]⟩
  have tw' := tw.add_const (zr (4 • l))
  rw [← hl, add_sub_cancel] at tw'
  have ct : Continuous fun x : Vr g => NormalizedPeriodMatrix Ω *ᵥ rc x := by unfold rc; fun_prop
  obtain ⟨k, hk⟩ := (((ct.tendsto x).comp tw').eventually hU).exists
  obtain ⟨b', hb⟩ := hw k
  obtain ⟨c', hc⟩ := ((hP g Ω s (w k)).2 (w k + (x - x₀))).2 ⟨-l, by rw [hl]; funext i; simp [zr]⟩
  exact (Classical.not_imp.1 (hu (φ k))).2 ⟨_, hk, _, by rw [hb, hc, smul_smul]⟩

theorem torus_irr (hF : Facts g) (s : Sieg Ω) (h : ∀ y ∈ Zs (It Ω), ∃ (x : _) (a : ℂ), y = a • Xv Ω x) : Irr (It Ω) := by
  have m : ∀ p : ℂ × (Fin g → ℂ), exp p.1 • nu Ω p.2 ∈ Zs (It Ω) := fun p =>
    ⟨smul_ne_zero (exp_ne_zero _) (Function.ne_iff.2 (nu_ne hF s _)), fun f hf => by
      obtain ⟨⟨e, he⟩, hf⟩ := homogeneous_vanishing_eq_torusIdeal s ▸ hf
      rw [hom_smul he, hf _ trivial, mul_zero]⟩
  have m' : ∀ y ∈ Zs (It Ω), ∃ p : ℂ × (Fin g → ℂ), exp p.1 • nu Ω p.2 = y := fun y hy => by
    obtain ⟨x, a, rfl⟩ := h y hy
    exact ⟨(log (a * fac Ω x), _), by rw [exp_log (mul_ne_zero (left_ne_zero_of_smul hy.1) (fac_ne x)), mul_smul, ← thetaVector_eq_factor_smul s]⟩
  have d : ∀ f : MP _ ℂ, Differentiable ℂ fun p : ℂ × (Fin g → ℂ) => MvPolynomial.eval (exp p.1 • nu Ω p.2) f := fun f =>
    ev_diff (fun i => differentiable_fst.cexp.fun_mul ((AH.holomorphicTheta_differentiable s (ch i)).comp differentiable_snd)) f
  refine ⟨⟨_, m 0⟩, fun f f' v => or_iff_not_imp_left.2 fun n y hy => ?_⟩
  simp only [Van, not_forall] at n
  obtain ⟨y', hy', n⟩ := n
  obtain ⟨p, rfl⟩ := m' y hy
  obtain ⟨q, rfl⟩ := m' y' hy'
  refine (osgood_analyticOnNhd_of_differentiableOn isOpen_univ (d f').differentiableOn).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ q) ?_ (Set.mem_univ p)
  filter_upwards [(d f).continuous.continuousAt.eventually_ne n] with z hz
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (v _ (m z)))).resolve_left hz
end H

theorem torusRow_of (hS : Stk) (hR : RieRow) (hP : SupRow) (hH : HalfRow) (hQ : ParRow) (hT : ShtRow) : TorusRow := fun g Ω s => by
  have F := hS.facts g
  have a := H.torus_pts F hR hP hT s
  refine ⟨(hQ ℂ _ _ g (fun f h => ⟨h.1, fun _ => trivial⟩) (H.torus_irr F.toFacts s fun y h => (a y h).2) fun t => ?_).1, a,
    H.conj_eq F.toFacts hR hH s⟩
  obtain ⟨Q, h, k⟩ := H.dep_one F s t
  exact ⟨Q, h, fun x hx => hx.2 _ k⟩

end MumfordTateTateForms.LG.LevelRing
