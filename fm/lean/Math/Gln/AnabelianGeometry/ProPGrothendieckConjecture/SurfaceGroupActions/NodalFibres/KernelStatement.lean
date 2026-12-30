import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems

noncomputable section
namespace ProPGrothendieck.NodalFibres
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J Classical
open scoped Pointwise Matrix IntermediateField
theorem edgesReadOnForms_of_padicInertiaDescription : FixedPointElementsNodalImage → NodalCurveFixedElements → NodalCurveReduction.DeepLayerStatement → NodalCurveReduction.InertiaAtMarkedPoint → NodalCurveReduction.NodalLayerExists → NodalCurveReduction.NodalLayerPointsFunctions → NodalCurveReduction.NodalLayerDegrees → NodalCurveReduction.NodalLayerChowForm → EdgesReadOnForms := by
  intro ha hn h1 h2 h3 h4 h5 h6 p _ Y G _ _ r h x S ρ F hF hz
  have H := fun l => (hz l).2.elim fun ω hω => fix_lev h1 h2 h3 h4 h5 h6 Y (r l) (x l) (hF.2 l).1 S ω (ρ l) (F l) hω
  have h2h : ∀ l, 2 ≤ h l := fun l => (hF.2 l).1.2.2.1.elim fun _ e => e.2.1
  suffices K : (∀ i l, r l (ed S i) ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ l) (F l)) ∧ ∀ l q, r (l + 1) q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ (l + 1)) (F (l + 1)) → r l q = 1 ∨ ∃ i, isPowerOfConjModKer (r l) (ed S i) q by
    refine ⟨K.1, fun q q1 hq => ?_⟩
    by_contra hc
    have : ∀ i, ∃ l, ¬ isPowerOfConjModKer (r l) (ed S i) q := fun i => not_forall.1 fun a => hc ⟨i, exists_mem_closure_zpowers_conj hF.1 a⟩
    choose L hL using this
    obtain ⟨m, hm⟩ := exists_apply_ne_one_of_cf hF.1 q1
    obtain ⟨l, a, b⟩ := ((eventually_all.2 fun i => eventually_ker_le_ker_of_cf hF.1 (L i)).and (eventually_ker_le_ker_of_cf hF.1 m)).exists
    rcases K.2 l q (hq _) with e | ⟨i, e⟩
    exacts [hm (b e), hL i (isPowerOfConjModKer_mono (a i) e)]
  refine ⟨fun i l => ?_, fun l q hq => ?_⟩
  · obtain ⟨X, A, ω, cn, cq, bs, ch, -, -, ac, fx, -⟩ := H l
    obtain ⟨η, hη⟩ := fx i
    exact (ha _ X _ ω cn cq (h2h l) bs _ A _ _ _ ch ac).1 η hη
  · obtain ⟨X, A, ω, cn, cq, bs, ch, eu, dg, ac, -, st⟩ := H (l + 1)
    obtain ⟨⟨s0, -, ⟨x', -, sf⟩, e0, d0⟩, -, fr⟩ := hF.2 l
    obtain ⟨s1, -, -, e1, d1⟩ := (hF.2 (l + 1)).1
    let φ : G (l + 1) →* G l := (r (l + 1)).liftOfSurjective s1 ⟨r l, (hz l).1⟩
    have hφ : ∀ q, φ (r (l + 1) q) = r l q := fun q => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    have sφ : Function.Surjective φ := fun γ => (s0 γ).elim fun q e => ⟨_, (hφ q).trans e⟩
    let t : (r l).ker →* G (l + 1) := (r (l + 1)).comp (r l).ker.subtype
    have hr : φ.ker = t.range := by
      ext γ
      obtain ⟨q, rfl⟩ := s1 γ
      rw [MonoidHom.mem_ker]
      exact ⟨fun e => ⟨⟨q, (hφ q).symm.trans e⟩, rfl⟩, fun ⟨o, e⟩ => e ▸ (hφ o).trans o.2⟩
    have hc : Nat.card φ.ker = p ^ (2 * h l) := by
      rw [hr, ← Subgroup.index_ker]
      exact fix_card x' sf _ fr
    have el : NodalCurveReduction.IsElementaryAbelianQuotient p ⊥ φ.ker := by
      rw [hr]
      rintro _ ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← map_pow]
        refine Subgroup.mem_bot.2 ((fr (a ^ p)).2 fun χ _ => ?_)
        rw [map_pow]
        apply Multiplicative.toAdd.injective
        simp
      · rintro _ ⟨b, rfl⟩
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        refine Subgroup.mem_bot.2 ((fr (a * b * a⁻¹ * b⁻¹)).2 fun χ _ => ?_)
        simp
    have hi : (r (l + 1)).ker.index = p ^ (2 * h l) * (r l).ker.index := by
      rw [Subgroup.index_ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 s1, MonoidHom.range_eq_top.2 s0, Subgroup.card_top, ← hc, ← MonoidHom.range_eq_top.2 sφ,
        ← Subgroup.index_ker, Subgroup.card_mul_index]
    have eu' : X.G.eu = p ^ (2 * h l) * ((2 * h l : ℕ) - 2) := by
      rw [eu, e1, hi]
      generalize Y.g - 1 = n at e0
      have : (h l : ℤ) = (r l).ker.index * n + 1 := by exact_mod_cast e0
      push_cast
      rw [this]; ring
    rcases hn _ X _ ω cn cq (h2h _) bs p (2 * h l) _ _ φ A _ _ d1.2.2.2.1 sφ el hc (by exact_mod_cast d0) eu' dg ch ac _ hq with e | ⟨η, δ, hη, e⟩
    · exact .inl (by rw [← hφ q, e, φ.map_one])
    · obtain ⟨i, u, n, rfl⟩ := st δ η hη
      exact .inr ⟨i, u, n, by rw [← hφ q, ← e]; simp only [map_zpow, hφ]⟩
theorem edgesStableAtSomePoint_of_edgesReadOnForms : SenTheoryCharts.PlaceValuesAndConjugacy → SenTheoryCharts.ChartCoverExists → SurfaceActionWeightCriterion.BaseCoordinateStatement → SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceActionLimitTower.J.LayerChowDataExists → ChartsAsValueSets → ChartFormLimit → SurfaceActionLimitTower.J.FormEquivariance → FormsAtGenericPoint → EdgesReadOnForms → EdgesStableAtSomePoint := by
  intro ev cv pf sy chx cvr pj eq gd fy p _ Y Z W hw R hR
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  have := charZero_omega W.X
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨G, _, _, r, h, x, fs, dec⟩ := j_lev sy p Y sg
  obtain ⟨t, tS, ht⟩ := exists_mem_transcendental W
  obtain ⟨B0, B0f, hB⟩ := pf p Y Z W t (IntermediateField.subset_adjoin _ _ tS) ht
  obtain ⟨B, rfl⟩ := B0f.exists_finset_coe
  obtain ⟨n, c, co⟩ := cv p W.X Y.odd t B ht B0f
  obtain ⟨ot, -, cov⟩ := cvr p W.X Y.odd t B n c co
  have kk : ∀ l e q, r l (Z.κ e q) = 1 ↔ r l q = 1 := fun l e => (fs.2 l).2.1 _ (continuous_surface_action Z e)
  choose κ' hκ using fun l e => exists_mulAut_induced_of_surjective (r l) (fs.2 l).1.1 (Z.κ e) (kk l e)
  have ex : ∀ V : W.X.ValuationRings, ∃ (ρ : ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (Qb p)) (Φ : ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p)),
      V ∈ W.P → ∃ S, (Z.IsBoundedFibreOverLine (W.De V) W.X t S ∧ R V S) ∧ ∀ l, ∃ ω, IsLayerChowData (h := h l) S (r l) ω (ρ l) (Φ l) := by
    intro V
    by_cases hV : V ∈ W.P
    · obtain ⟨S, hS⟩ := hR V hV t ht
      choose ω ρ Φ hz using fun l => (chx p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 S).1
      exact ⟨ρ, Φ, fun _ => ⟨S, hS, fun l => ⟨ω l, hz l⟩⟩⟩
    · exact ⟨fun _ => 1, fun _ => 0, fun k => absurd k hV⟩
  choose ρ Φ hz using ex
  have oP : ∀ V ∈ SurfaceActionLimitTower.A.PlacesOffFiniteSet (io p) t (B.image (io p)), V ∈ W.P := fun V hV => (hB V (ot ▸ hV)).1
  have c1 : ∀ i, (Qb p)⟮t⟯ = (Qb p)⟮(c i).τ 0⟯ := fun i => by
    obtain ⟨a, b, e⟩ := co.2.1 i
    exact adjoin_eq_adjoin_of_affine_or_inverse ht e
  have c2 : ∀ i, ∀ V ∈ (c i).Y0, V ∈ W.P ∧ ∀ s ∈ W.X.PointwiseFixingSubgroup (insert t W.X.ConstantField₃), s • V = V → s ∈ W.X.PointwiseFixingSubgroup W.S :=
    fun i V hV => hB V (co.2.2.2.1 ▸ Set.mem_iUnion.2 ⟨i, hV⟩)
  have : Algebra.IsAlgebraic (Qb p)⟮t⟯ W.X.Ω := by
    have := ((ev p W.X Y.odd).2 t ht).1
    have le : ℚ_[p]⟮t⟯ ≤ ((Qb p)⟮t⟯).restrictScalars ℚ_[p] := IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self (Qb p) t)
    refine ⟨fun z => ?_⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) z).ringHom_of_comp_eq (IntermediateField.inclusion le).toRingHom (RingHom.id _) (RingHom.injective _) rfl
  by_contra hc
  have : Uncountable (PadicAlgCl p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  obtain ⟨l₀, V, hV, hinj⟩ := exists_seq_injective_of_not_countable (I := ℕ) (SurfaceActionLimitTower.A.PlacesOffFiniteSet (io p) t (B.image (io p))) (SurfaceActionLimitTower.A.vl (io p) t)
    (fun l V => ¬ ∀ e, ∀ q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ V l) (Φ V l), κ' l e q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ V l) (Φ V l)) (fun c3 => by
      refine Set.not_countable_univ (((c3.union (B.image (io p)).countable_toSet).preimage_of_injOn (io p).injective.injOn).mono fun a _ => ?_)
      obtain ⟨V, v1, v2, v3⟩ := exists_place_value_eq_of_transcendental (io p) ht a
      exact or_iff_not_imp_right.2 fun n => ⟨V, ⟨v1, v2, fun m => n (v3 ▸ m)⟩, v3⟩) fun V hV => not_forall.1 fun st => by
      obtain ⟨S, a, k⟩ := hz V (oP V hV)
      obtain ⟨y1, y2⟩ := fy p Y G r h x S _ _ fs fun l => ⟨dec l, k l⟩
      refine hc ⟨V, oP V hV, S, a.1.2.1, a.2, fun e i => y2 _ (fun c => ?_) fun l => hκ l e _ ▸ st l e _ (y1 i l)⟩
      have := (S.marking₂ _).2.2.1 (((Z.κ e).map_eq_one_iff.1 c).trans (map_one _).symm)
      simp at this
  have key := gd p W.X.Ω ℚ_[p] Z.E W.π (io p) t (fun e => (Z.pr e).toRingEquiv) G κ' h
    (fun l => 4 * h l - 4) (fun _ => B.image (io p)) ρ Φ (UniformSpace.Completion.denseRange_coe (α := Qb p)) ht (fun e => ⟨?_, fun a => ?_⟩)
    (fun l => ⟨?_, fun V hV => ?_, fun m => ⟨?_, fun e V hV _ => ?_⟩⟩) V (fun i _ => (hV i).1) hinj
  · obtain ⟨K, _, _, _, μ, U, ξ, ρ', F', -, -, -, hF, hτ⟩ := key
    have : ∀ᶠ i in U, ∀ q, q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ (V i) l₀) (Φ (V i) l₀) ↔ q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ' l₀) (F' l₀) := eventually_all.2 fun q => by
      by_cases c : q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ' l₀) (F' l₀)
      · exact (((hF l₀).2.2.1 q).1 c).mono fun i a => iff_of_true a c
      · exact (Ultrafilter.eventually_not.2 (mt ((hF l₀).2.2.1 q).2 c)).mono fun i a => iff_of_false a c
    obtain ⟨i, hi⟩ := this.exists
    refine (hV i).2 fun e q hq => (hi _).2 ?_
    obtain ⟨τ, -, hE⟩ := hτ e
    have := mem_fx_of_eqv (hE l₀) (mem_fx_map_ringEquiv τ ((hi q).1 hq))
    exact this
  · have : W.π e ∈ W.X.PointwiseFixingSubgroup W.S := W.rng.1 ▸ ⟨e, rfl⟩
    exact (mem_fixingSubgroup_iff _).1 this t tS
  · rw [W.rng.2.2]
    exact (AlgEquiv.restrictNormal_commutes (W.π e) (Qb p) a).symm
  · obtain ⟨_, -, k⟩ := (fs.2 l).1.2.2.1
    exact k.1
  · obtain ⟨S, -, k⟩ := hz V (oP V hV)
    obtain ⟨ω, k⟩ := k l
    exact (chx p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 S).2 ω _ _ k
  · rintro J rfl
    refine cov _ fun R' i hR => pj p Y Z W (G l) (h l) (r l) (x l) t (c i) (fs.2 l).1 (kk l) hw (c1 i) (c2 i) W.X t (fun V => ρ V l) (fun V => Φ V l) _ R' m (fun V hV => ?_) (ot ▸ hR)
    obtain ⟨S, a, k⟩ := hz V hV
    obtain ⟨ω, k⟩ := k l
    exact ⟨S, ω, a.1, k⟩
  · have hP := oP V hV
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (co.2.2.2.1 ▸ ot ▸ hV : V ∈ ⋃ i, (c i).Y0)
    obtain ⟨S, a, k⟩ := hz V hP
    obtain ⟨ω, k⟩ := k l
    obtain ⟨S', a', k'⟩ := hz _ ((W.plc V).2 hP e)
    obtain ⟨ω', k'⟩ := k' l
    exact eq p Y Z W (G l) (h l) (r l) (x l) t (c i) (fs.2 l).1 (kk l) hw (c1 i) (c2 i) W.X t V hP e (κ' l e) S S' ω ω' _ _ _ _ m (hκ l e) a.1 a'.1 k k'
end ProPGrothendieck.NodalFibres
