import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {k κ : Type} [Field k] [Field κ] [Algebra k κ] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
theorem eq_one_iff_mem_Ge {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω} (θ : κ →ₐ[k] Ω) (s : Ω ≃ₐ[M] Ω) (σ : κ ≃ₐ[k] κ) (e : ∀ y, θ (σ y) = s (θ y)) : σ = 1 ↔ s ∈ Ge M := by
  have a : ∀ y, IsAlgebraic k (θ y) := fun y => (Algebra.IsAlgebraic.isAlgebraic y).algHom θ
  refine ⟨fun o => (mem_Ge_iff_fixes_algebraic M s).2 fun x hx => ?_, fun o => AlgEquiv.ext fun y => θ.injective ((e y).trans ((mem_Ge_iff_fixes_algebraic M s).1 o _ (a y)))⟩
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := .of_algebraMap_eq fun c => (θ.commutes c).symm
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (((IsAlgClosed.algebraicClosure_eq_bot_iff κ Ω).2 inferInstance).le (mem_algebraicClosure_iff.2 (hx.tower_top κ)))
  exact (e y).symm.trans (by rw [o]; rfl)
theorem exists_place_of_trdeg_eq_one₂ {Ω : Type} [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} (d : Algebra.trdeg k M = 1) : ∃ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V := by
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental
  replace ht : Transcendental k (t : Ω) := (transcendental_algebraMap_iff (algebraMap M Ω).injective).2 ht
  have : IsIntegrallyClosedIn (integralClosure k Ω).toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k Ω) Ω)
  obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k Ω).toSubring) (x := (t : Ω)) fun o => ht (IsIntegral.isAlgebraic o)
  exact ⟨V, fun o => b (o ▸ trivial), fun x hx => a hx.isIntegral⟩
theorem Gm_iff_Gc_completeCurve [CompactSpace Q] [T2Space E] {j : Q →* E} {π : E →* (κ ≃ₐ[k] κ)} (c : Continuous j) (ij : Function.Injective j) (kπ : π.ker = j.range) (na : ∃ x y : Q, x * y ≠ y * x) :
    SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} {{1}} j π ↔ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π := by
  constructor
  · rintro ⟨Ω, _, _, _, M, C, θ, h, i, ⟨⟨c1, c2, c3, c4, -⟩, -, -, g4, -, g5⟩, i1, i2, i3, i4⟩
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out] at g4
    have nu : h.ker = MaxProPUnramifiedKernel M ∅ p := g4.trans (congrArg sInf (Set.ext fun U => ⟨fun u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ s hs =>
      Subgroup.mem_sInf.1 (g4.le ((Set.mem_singleton_iff.1 (g5.ge ⟨V, v, rfl⟩)).le ⟨s, hs, rfl⟩)) U u⟩, fun u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v (Set.notMem_empty _)⟩⟩))
    refine ⟨Ω, _, _, inferInstance, M, θ, i, ⟨c1, c2, c3, c4, Set.finite_empty⟩, i1, i2, nu ▸ Subgroup.ext fun s => ⟨fun o => ?_, ?_⟩, i4⟩
    · exact ⟨⟨s, (eq_one_iff_mem_Ge θ s _ (i4 s)).1 (by rw [o, map_one])⟩, ij ((i3 _).trans (o.trans (map_one j).symm)), rfl⟩
    · rintro ⟨s, o, rfl⟩
      exact (i3 s).symm.trans ((congrArg j o).trans (map_one j))
  rintro ⟨Ω, _, _, _, M, θ, i, cv, i1, i2, i3, i4⟩
  have m : ∀ s : Ge M, i s.1 ∈ j.range := fun s => kπ.le ((eq_one_iff_mem_Ge θ _ _ (i4 s)).2 s.2)
  obtain ⟨h, e⟩ : ∃ h : Ge M →* Q, ∀ s, j (h s) = i s.1 := ⟨(MonoidHom.ofInjective ij).symm.toMonoidHom.comp ((i.comp (Ge M).subtype).codRestrict _ m), fun s => MonoidHom.apply_ofInjective_symm ij _⟩
  have su : Function.Surjective h := fun q => by
    obtain ⟨s, o⟩ := i2 (j q)
    exact ⟨⟨s, (eq_one_iff_mem_Ge θ _ _ (i4 s)).1 (kπ.ge ⟨q, o.symm⟩)⟩, ij ((e _).trans o)⟩
  have ke : h.ker = NuS M ∅ {p} := Subgroup.ext fun s => by
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← Subgroup.mem_map_iff_mem (K := MaxProPUnramifiedKernel M ∅ p) (Ge M).subtype_injective, ← i3, MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_eq_one_iff j ij, e]
    rfl
  have u : ∀ V, IsPlaceTrivialOnConstants k V → h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V v => Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one h⟩, by
    rintro _ ⟨s, hs, rfl⟩
    exact ke.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) s hs)⟩
  refine ⟨Ω, _, _, inferInstance, M, ∅, θ, h, i, ⟨cv, (c.isClosedEmbedding ij).isInducing.continuous_iff.2 ((i1.comp continuous_subtype_val).congr fun s => (e s).symm), su, ke, ?_,
    Set.ext fun H => ⟨fun o => (exists_place_of_trdeg_eq_one₂ cv.2.1).imp fun V v => ⟨v, o.trans (u V v).symm⟩, fun ⟨V, v, o⟩ => o.trans (u V v)⟩⟩, i1, i2, e, i4⟩
  obtain ⟨x, y, n⟩ := na
  obtain ⟨x, rfl⟩ := su x
  obtain ⟨y, rfl⟩ := su y
  exact ⟨x, y, fun o => n (by simpa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using ke.ge o)⟩
end
theorem closedProPCriterion_of_baseNormalForm (nq : BaseNormalForm) (sa : UnramifiedProPWeightStatement) (l0 : L0) (rv : LocalConverseWeights) (yf : ClosedFibresAreCurves) : ClosedProPCriterion := by
  intro p _ K _ _ _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 g a b sf ix
  have : T2Space Q := .of_injective_continuous c2 c1
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  have sK : IsSubPadic p K := ⟨K, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id K⟩⟩
  obtain ⟨m1, m2, -, m3⟩ := NodalSurfaceGroup.malnormal_main p Q g _ _ hP (surfaceSystem_top_of_isProPSurfaceGroup sf)
  have na : ∃ x y : Q, x * y ≠ y * x := by
    by_contra! H
    obtain ⟨t, ⟨-, e, -⟩, -⟩ := sf.2.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) (fun _ => .ofAdd 1) 1 (by simp [rel])
    have := congrFun e ⟨0, by have := sf.1; omega⟩
    rw [Function.comp, m3 (a _) fun s => by first | exact H _ _ | simp [H s], map_one] at this
    exact one_ne_zero (α := ZMod p) (ofAdd_eq_one.1 this.symm)
  obtain ⟨Y, Z, W, φ, κ, ρ, -, D, u, -, d1, d2, d3⟩ := nq p K hp Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6
  have := localConverse_totallyDisconnectedSpace u
  have := uncountable_padic_algebraic_closure p
  have on := (pts_holds₂ (Qb p) W.d W.Ω W.t W.tb).1
  have nf : SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j ↔ ∀ y, MaxCyc y → ¬ HasFiniteOrbitUnder κ Set.univ y := by
    refine ⟨fun n y o => (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit c2 u.2.2.2.2.2.2.1 y).1 (n y o.1), fun n x hx => (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit c2 u.2.2.2.2.2.2.1 x).2 fun ⟨U, hU⟩ => ?_⟩
    obtain ⟨c, hc, o⟩ := m1 x hx
    refine n c hc ⟨U, fun e he m => (hU e he m).imp fun q hq => ?_⟩
    have a1 : κ e x ∈ Cyc (q * c * q⁻¹) := cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) o) hq
    have a2 := map_mem_cyc_map₄ (κ e) ((c1.isClosedEmbedding c2).isInducing.continuous_iff.2 (by simp only [Function.comp_def, u.2.2.2.2.2.2.1]; fun_prop)) o
    exact m2 _ (κ e c) _ (maxCyc_conj q hc) (by simpa using hx) a1 ((conj_eq_self_of_mem_cyc a2).symm ▸ a1)
  rw [← Gm_iff_Gc_completeCurve c1 c2 c5 na, nf]
  constructor
  · intro G
    obtain ⟨x, -⟩ := on 0
    obtain ⟨m, mm, d⟩ := d2 x
    obtain ⟨e1, e2, e3⟩ := d3 m x _ _ d rfl rfl
    obtain ⟨r1, r2, r3⟩ := apply_pointGroup_of_AA u x rv _ ((Fc_subtype_iff κ _ (BxS W _ x) _ _).2 ((e3 {p} _ rfl).1 (yf p {p} K hp rfl sK Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ G m mm)))
    exact ⟨⟨m, mm, e1.2 ((Wg_subtype_iff κ _ (BxS W _ x)).1 r1), e2.2 ((weightOne_comp_subtype_iff κ _ (BxS W _ x)).1 r2)⟩, fun y o ⟨U, f⟩ => r3 y o (by simpa using o.1) ((Fo_subtype_iff κ (BxS W _ x) y).2 ⟨U, fun e m _ => f e m trivial⟩)⟩
  rintro ⟨⟨m, mm, w1, w2⟩, n⟩
  obtain ⟨x, d⟩ := d1 m mm
  obtain ⟨e1, e2, -⟩ := d3 m x _ _ d rfl rfl
  obtain ⟨s1, s2⟩ := sa p Y Z W Q E j _ κ ρ u g 0 a b Fin.elim0 ⟨hP, .inl ⟨rfl, sf⟩⟩ (fun _ c => c.elim0) ⟨x, e1.1 w1, e2.1 w2⟩
  obtain ⟨x, hx⟩ := not_forall_not.1 fun o => (sml_holds₂ (Qb p) W.d).1 ((sml_holds₂ (Qb p) W.d).2.1 _ _ (fun y _ => (on y).imp fun x e => ⟨o x, e⟩) s2)
  obtain ⟨m, mm, d⟩ := d2 x
  obtain ⟨k, fd, cm⟩ := ((d3 m x _ _ d rfl rfl).2.2 {p} _ rfl).2 ((Fc_subtype_iff κ _ (BxS W _ x) _ _).1 (apply_pointGroup_of_AA u x l0 g a b hP sf ((Wg_subtype_iff κ _ (BxS W _ x)).2 (s1 x).1)
    ((weightOne_comp_subtype_iff κ _ (BxS W _ x)).2 ((s1 x).2 rfl)) fun y o f => n y o (hx y o ((Fo_subtype_iff κ (BxS W _ x) y).1 f))))
  exact TowerLevels₃.curveTower_head.2.2.1 p {p} K hp rfl sK Ω Q E F A R _ j π m k h1 h2 c1 c2 c3 c4 c5 c6 (by simp) mm fd cm
end ProPGrothendieck.MarkedSurfaceGroups
