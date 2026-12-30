import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.EquivariantDescent

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical Topology
open scoped Pointwise Matrix IntermediateField
theorem equivariantDescentAnySet_holds : ConclusionForAnySetOfPoints := by
  intro p _ Y k _ _ _ F0 E _ _ _ _ _ _ _ _ j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 X G _ _ r κ' h R ρ F e4 e5 e6 hs hc nf
  obtain ⟨i, V, K, _, _, _, μ, U, x, ρ', F', m1, m2, m3, m4, m5⟩ := hc ((ℕ × ℕ) ⊕ Σ n : ℕ, Fin n × ℕ × ℕ) (Sum.elim
    (fun i => {W | ∃ (T : BranchedGaloisCover (PadicAlgCl p) Y.Q) (s : T.KK) (ω : ∀ l, Fin (h l) → T.KK), T.IsFreeOnPlacesWithGenus Y.g ∧
      dN (PadicAlgCl p) T.af ⊤ s ≤ i.2 ∧ ∀ l ≥ i.1, C.SpansRegularForms T (r l) (ω l) s ∧ IsLinearSystemWithForm T (r l) (ω l) (ρ W l) (F W l) ∧ rt T (ω l) = fx _ T.af (r l).ker})
    fun c => {W | ∃ x : Fin c.1 → Y.Q, r c.2.2.1 (x c.2.1) ≠ 1 ∧ ∀ l ≥ c.2.2.2, (∀ i, r l (x i) ∈ ProjectiveFixedPointElements (ρ W l) (F W l)) ∧
      ∀ q, r (l + 1) q ∈ ProjectiveFixedPointElements (ρ W (l + 1)) (F W (l + 1)) → ∃ i, isPowerOfConjModKer (r l) (x i) q}) (Set.eq_univ_of_forall fun W => Set.mem_iUnion.2 (by
    rcases hs W with ⟨T, s, hT, hω⟩ | ⟨n, x, ⟨i, hi⟩, hx⟩
    · choose ω hω using hω
      obtain ⟨N, hN⟩ := tower_allTowerPrimeProperty p _ Y.Q _ _ h1 T hT
      obtain ⟨l0, hl⟩ := eventually_atTop.1 (e4.2 N)
      exact ⟨.inl (l0, _), T, s, ω, hT, le_rfl, fun l m => ⟨(hω l).1, (hω l).2, hN _ (r l) _ _ s (e4.1 l).2 (hl l m) (hω l).1⟩⟩
    · obtain ⟨l, hl⟩ := exists_apply_ne_one_of_cf e4 hi
      obtain ⟨d, hd⟩ := eventually_atTop.1 hx
      exact ⟨.inr ⟨n, i, l, d⟩, x, hl, hd⟩))
  rcases i with ⟨l0, D⟩ | ⟨n, i0, l0, d⟩
  · choose T s ω hT hD hω using fun i => (V i).2
    obtain ⟨T', B', ν, hU, hT'⟩ := allUltraproductTowerBase_holds p _ K Y.Q _ _ h1 U μ T m1 m2 hT
    have hL : ∀ᶠ l in atTop, ∃ ω', IsLinearSystemWithForm T' (r l) ω' (ρ' l) (F' l) ∧ rt T' ω' = fx K T'.af (r l).ker := (eventually_ge_atTop l0).mono fun l m =>
      allUltraproductTowerFirst_holds p _ K Y.Q _ _ U μ T T' B' ν (G l) (r l) (h l) (R l) (ω · l) s _ _ _ _ D h1 m1 m2 hU (e4.1 l).2 (e6 l).1 (m4 l).1 (.of_forall fun i =>
        ⟨hT i, (hω i l m).2.1, ((e6 l).2 _).1, (hω i l m).1, hD i, (hω i l m).2.2⟩)
    obtain ⟨T0, hT0, hd⟩ := c_towerDescent p k K Y.Q _ _ h1 m3 x T' G r hT' e4 (hL.mono fun l ⟨ω', w1, w2⟩ => by
      obtain ⟨ρ0, P, he⟩ := model_over_subfield_of_relations k (G l) (h l) (R l) (e6 l).1 K x (ρ' l) (F' l) (m4 l).2.1 (m4 l).2.2.2
      obtain ⟨ω2, v1, v2⟩ := (allTowerFirstProperty_holds K Y.Q T' (G l) (r l) _ ω' _ _ (e6 l).1 w1).2.2 _ _ he
      refine ⟨_, ω2, v2.trans w2, fun τ hτ => ?_⟩
      have e : map (τ : K →+* K) (map x P) = map x P := by
        rw [MvPolynomial.map_map]
        exact congrArg (MvPolynomial.map · P) (RingHom.ext hτ)
      obtain ⟨θ, t1, t2⟩ := limitTowerFirstIsomorphism_holds K Y.Q T' (G l) (r l) _ ω2 ω2 _ _ _ τ id (e6 l).1 v1 (e.symm ▸ v1) (v2.trans w2) (v2.trans w2)
        fun q => Matrix.ext fun i i' => (hτ _).symm
      exact ⟨θ, t1, fun i i' z hz => Subtype.ext ((t2 i i' z hz).trans hz.symm)⟩)
    refine allTowerFiniteness_holds p k Y.Q _ _ F0 E j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 T0 hT0 fun e => ?_
    obtain ⟨τ, t1, t2⟩ := m5 e
    obtain ⟨τ', t3, -⟩ := aISO_holds₂ p K Y.Q _ _ h1 m3 T' G r τ (κ e) hT' e4 (fun l q => by rw [e5, map_eq_one_iff _ (κ' l e).injective])
      (hL.mono fun l ⟨ω', w1, w2⟩ => by
        obtain ⟨ω2, v1, v2⟩ := (allTowerFirstProperty_holds K Y.Q T' (G l) (r l) _ ω' _ _ (e6 l).1 w1).2.2 _ _ (eqv_symm_equiv (κ' l e).toEquiv (t2 l))
        obtain ⟨θ, t1, -⟩ := limitTowerFirstIsomorphism_holds K Y.Q T' (G l) (r l) _ ω' ω2 _ _ _ τ (κ e) (e6 l).1 w1 v1 w2 (v2.trans w2) fun q => by
          rw [e5]
          exact congrArg (fun y => (ρ' l y).map τ) ((κ' l e).symm_apply_apply _)
        exact ⟨θ, t1⟩)
    exact hd (π e).toRingEquiv τ τ' (κ e) t1 t3
  refine absurd nf ?_
  have hF := m4
  have hτ := m5
  clear m4 m5
  rename' x => ξ
  choose x hx0 hx using fun i => (V i).2
  dsimp only at x hx0 hx
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map x) (by simp)
  have hz : Tendsto x U (𝓝 z) := hz
  have hl : ∀ l, ∀ᶠ w in U, ∀ i, r l (x w i) = r l (z i) := fun l => eventually_all.2 fun i =>
    (((continuous_apply i).tendsto z).comp hz).eventually (eventually_nhds_map_eq_of_isOpen_ker (e4.1 l).2 (z i))
  refine allTowerNodes_holds₂ p k Y.Q _ _ F0 E j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 G r n z (fun l => ProjectiveFixedPointElements (ρ' l) (F' l)) e4
    (fun l e q hq => by rw [e5, hq, map_one]) ⟨i0, fun h0 => ?_⟩ ?_ fun l => ?_
  · obtain ⟨w, hw⟩ := (hl l0).exists
    exact hx0 w (by rw [hw, h0, map_one])
  · filter_upwards [eventually_ge_atTop d] with l hd
    refine ⟨fun i => ((hF l).2.2.1 _).2 ?_, fun e q hq => ?_⟩
    · filter_upwards [hl l] with w hw
      exact hw i ▸ (hx w l hd).1 i
    · obtain ⟨τ, -, hE⟩ := hτ e
      rw [e5]
      have := mem_fx_of_eqv (hE l) (mem_fx_map_ringEquiv τ hq)
      exact this
  · obtain ⟨d', hd'⟩ := eventually_atTop.1 ((eventually_ker_le_ker_of_cf e4 l).and (eventually_ge_atTop d))
    refine eventually_atTop.2 ⟨d' + 1, fun l' hl' q hq => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, l' = m + 1 := ⟨l' - 1, by omega⟩
    obtain ⟨k1, k2⟩ := hd' m (by omega)
    obtain ⟨w, hw, hw'⟩ := ((((hF (m + 1)).2.2.1 _).1 hq).and (hl l)).exists
    obtain ⟨i, hi⟩ := (hx w m k2).2 q hw
    obtain ⟨u, hu⟩ := isPowerOfConjModKer_mono k1 hi
    exact ⟨i, u, by simpa only [map_mul, hw' i] using hu⟩

theorem finiteQuotientEquivariance_of_fl_periodMatrix_rig_trn (fl : SurfaceActionWeightCriterion.CornerKernelWeightZero) (amx : PeriodMatrixExists) (rig : PeriodRigidity) (trn : DeepLayerFormTransport) : FiniteQuotientEquivariance := by
  intro p _ Y Z A0 hlo G _ _ h r x X t₀ e A' κ' S S' ω ω' ρ ρ' F F' n hL hde lo' we h2' hκ hS hS' hC hC'
  have jb := tower_gridRelationsBaseChange
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨ρ₀, -, hA⟩ := amx p Y.Q G Y.g h r x Y.pro hL ⟨Y.a, Y.b, Y.sf⟩
  obtain ⟨A, -, hAm, -⟩ := hA S ω ρ F hC
  obtain ⟨S₁, ω₁, ρ₁, -, -, -, hS₁, hρ₁, hC₁, -⟩ := trn p Y Z _ hlo G h r x X t₀ S e κ' ω ρ F A hL hS hκ hC hAm
  rw [← hde] at hS₁
  obtain ⟨A₁, F₁, hA₁, hP₁, -, hs₁, -, he₁⟩ := hA S₁ ω₁ ρ₁ _ hC₁
  obtain ⟨A₂, F₂, hA₂, hP₂, -, hs₂, -, he₂⟩ := hA S' ω' ρ' _ hC'
  have hsy : Y.IsSurfaceSystemOf r.ker x := ⟨hL.2.1, hL.2.2.1⟩
  have h2 : 2 ≤ h := by obtain ⟨x', -, hx⟩ := hL.2.2.1; exact hx.1
  obtain ⟨f₁, d₁⟩ := fl p Y Z A' lo' r.ker h x S₁ hsy we h2' hS₁.2.1
  obtain ⟨f₂, -⟩ := fl p Y Z A' lo' r.ker h x S' hsy we h2' hS'.2.1
  obtain ⟨u, hu, hF⟩ := rig p Y.Q G Y.g h r x Y.pro hL S₁ S' F₁ F₂ d₁ (fun m ζ hζ => (f₁ m ζ hζ).trans (f₂ m ζ hζ).symm)
    ⟨_, _, _, _, hC₁, hA₁, hP₁⟩ ⟨_, _, _, _, hC', hA₂, hP₂⟩
  obtain ⟨c₁, hc₁, hv₁⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₁
  obtain ⟨c₂, hc₂, hv₂⟩ := eval_eq_mul_eval_of_isNormalisedPullback hP₂
  have J := (jb ℂ_[p] G h (4 * h - 4) h2 (Ix h) (fun q => ρ₀ (κ' q)) F₂ n).2 (Fin h)
  have E₁ := J (fun q => (ρ₁ (κ' q)).map (algebraMap _ ℂ_[p])) _ A₁ (u * c₁) (mul_ne_zero hu hc₁) hs₁ (fun q => he₁ _)
    (fun a b => by rw [hF, smul_eval, hv₁, mul_assoc])
  have E₂ := J (fun q => (ρ' (κ' q)).map (algebraMap _ ℂ_[p])) _ A₂ c₂ hc₂ hs₂ (fun q => he₂ _) hv₂
  have E := E₁.symm.trans E₂
  rw [(jb (Qb p) G h (4 * h - 4) h2 (Fin h) (fun q => ρ₁ (κ' q)) _ n).1 ℂ_[p] (algebraMap _ _),
    (jb (Qb p) G h (4 * h - 4) h2 (Fin h) (fun q => ρ' (κ' q)) _ n).1 ℂ_[p] (algebraMap _ _)] at E
  have E' := le_antisymm (eq_desc_le _ _ E.le) (eq_desc_le _ _ E.ge)
  simp only [hρ₁] at E'
  exact E'
end ProPGrothendieck.SurfaceActionLimitTower.M
