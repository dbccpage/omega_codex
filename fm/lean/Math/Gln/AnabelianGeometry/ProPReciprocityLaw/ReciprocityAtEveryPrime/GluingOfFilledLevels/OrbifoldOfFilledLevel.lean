import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Unique
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.RamifiedCoverDefs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Cusps Descent

open AnabelianReciprocityLaw (Extension)

open scoped Pointwise

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g : ℕ} {K : Type} [Field K] {X : Extension K} {N : OpenNormalSubgroup X.E} {A : Filling N}
  {Z Z' Z'' : UniversalCover p (AlgebraicClosure K) A.P} {e d : X.E}

namespace OrbifoldOfFilledLevel

theorem fg_fixedPoints {k E G : Type} [Field k] [Field E] [Algebra k E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [MulSemiringAction G E] [SMulCommClass G k E]
    (isOpen : ∀ y : E, IsOpen (stabilizer G y : Set G)) (L : IntermediateField k E) [IsFunctionField k L]
    (le : FixedPoints.intermediateField G ≤ L) : (FixedPoints.intermediateField G : IntermediateField k E).FG := by
  let F : IntermediateField k E := FixedPoints.intermediateField G
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have : ContinuousSMul G E := continuousSMul_iff_stabilizer_isOpen.2 isOpen
  have : SMulCommClass G F E := ⟨fun γ c y => by simp [Algebra.smul_def, show γ • c.1 = c from c.2 γ]⟩
  have : Algebra.IsInvariant F E G := ⟨fun y h => ⟨⟨y, h⟩, rfl⟩⟩
  have : Algebra.IsIntegral F E := Algebra.IsInvariant.isIntegral_of_profinite (G := G)
  let L' : IntermediateField F E := .extendScalars le
  have : IsFunctionField k L' := ‹IsFunctionField k L›
  exact IntermediateField.essFiniteType_iff.1 ((isFunctionField_iff k F).1 (.of_isAlgebraic k F L')).1

structure LiesOver (ε : Z.E ≃+* Z'.E) (e : X.E) : Prop where
  map_algebraMap : ∀ c, ε (algebraMap _ Z.E c) = algebraMap _ Z'.E (X.proj e c)
  map_smul : ∀ (γ : A.P) z, ε (γ • z) = A.conj e γ • ε z

variable {ε ε' : Z.E ≃+* Z'.E} {η : Z'.E ≃+* Z''.E}

theorem LiesOver.trans (h : LiesOver ε e) (h' : LiesOver η d) : LiesOver (ε.trans η) (d * e) :=
  ⟨fun c => by simp [h.1, h'.1], fun γ z => by simp [h.2, h'.2]⟩

theorem LiesOver.symm (h : LiesOver ε e) : LiesOver ε.symm e⁻¹ :=
  ⟨fun c => ε.injective (by simp [h.1]), fun γ z => ε.injective (by simp [h.2])⟩

theorem LiesOver.unique [RiemannExistence] [Fact p.Prime] [CharZero K] (h : LiesOver ε e) (h' : LiesOver ε' e) (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g A.P) : ε = ε' :=
  Z.ringEquiv_ext Z' hg hP (fun c => (h.1 c).trans (h'.1 c).symm) h.2 h'.2

variable (Z) in
theorem liesOver_deck (x : (geometricPart N).toSubgroup) :
    LiesOver (MulSemiringAction.toRingEquiv A.P Z.E (A.q x)) x.1.1 := by
  refine ⟨fun c => by simp [MonoidHom.mem_ker.1 x.1.2], A.surjective_q.forall.2 fun y z => ?_⟩
  have : A.conj x.1.1 (A.q y) = A.q (x * y * x⁻¹) := A.conj_q _ y
  simp [this, mul_smul]

theorem LiesOver.hasGermOfActionOnFilledLevel_of_liesOver (hε : LiesOver ε e) (h : HasGermOfActionOnFilledLevel A Z) : HasGermOfActionOnFilledLevel A Z' := fun S => by
  classical
  filter_upwards [((IsTopologicalGroup.continuous_conj e⁻¹).tendsto' 1 1 (by simp)).eventually (h (S.image ε.symm))]
    with d ⟨η, const, deck, fixed⟩
  have : LiesOver ((ε.symm.trans η).trans ε) d := by simpa using (hε.symm.trans ⟨const, deck⟩).trans hε
  exact ⟨_, this.1, this.2, fun z hz => by simp [fixed _ (S.mem_image_of_mem _ hz)]⟩

variable (A) in
theorem exists_universalCover {R : RamifiedRealization p X} (h : R.IsFilled N) :
    ∃ (Z : UniversalCover p (AlgebraicClosure K) A.P) (φ : R.E ≃ₐ[AlgebraicClosure K] Z.E), HasGermOfActionOnFilledLevel A Z ∧
      ∀ e, ∃ ε : Z.E ≃+* Z.E, LiesOver ε e ∧ ∀ y, φ (R.act e y) = ε (φ y) := by
  obtain ⟨_, smul⟩ : ∃ _ : MulSemiringAction A.P R.E, ∀ x (y : R.E), A.q x • y = x.1 • y := by
    let r : (geometricPart N).toSubgroup →* RingAut R.E := (MulSemiringAction.toRingAut X.Δ R.E).comp (Subgroup.subtype _)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : A.P →* RingAut R.E, ∀ x, ρ (A.q x) = r x :=
      ⟨A.q.liftOfSurjective A.surjective_q ⟨r, fun x hx => RingEquiv.ext (h.smul_eq x.1 (A.q_eq_one.1 hx))⟩,
        fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
    exact ⟨.compHom R.E ρ, fun x => RingEquiv.congr_fun (hρ x)⟩
  have : SMulCommClass A.P (AlgebraicClosure K) R.E := ⟨A.surjective_q.forall.2 fun x c y => by rw [smul, smul, smul_comm]⟩
  have deck (e : X.E) : ∀ (γ : A.P) y, R.act e (γ • y) = A.conj e γ • R.act e y := A.surjective_q.forall.2 fun x y => by
    rw [A.conj_q, smul, smul, ← R.act_coe, ← R.act_coe]
    simp
  refine ⟨⟨R.E, fun y => ?_, R.trdeg, ?_, fun V top hk => A.surjective_q.forall.2 fun x hx => ?_,
      fun f hf => R.exists_root f fun w => hf w.1 w.2 w.3⟩, .refl,
    fun S => (S.eventually_all.2 fun y _ => R.eventually_act_eq y).mono fun e he => ⟨R.act e, R.act_algebraMap e, deck e, he⟩,
    fun e => ⟨R.act e, ⟨R.act_algebraMap e, deck e⟩, fun _ => rfl⟩⟩
  · rw [← (A.continuous_q.isClosedMap.isQuotientMap A.continuous_q A.surjective_q).isOpen_preimage]
    convert (R.isOpen y).preimage (continuous_subtype_val (p := (· ∈ (geometricPart N).toSubgroup))) using 1
    exact Set.ext fun x => (smul x y).congr_left
  · convert R.fg (geometricPart N).toOpenSubgroup using 1
    exact SetLike.ext fun y => A.surjective_q.forall.trans (forall_congr' fun x => (smul x y).congr_left)
  · exact A.q_eq_one.2 <| h.mem_cuspidalPart x.1 ⟨⟨V, top, hk⟩, by simpa only [smul_valuationSubring_eq_iff, smul] using hx⟩ x.2

end OrbifoldOfFilledLevel

open OrbifoldOfFilledLevel

variable [RiemannExistence] [Fact p.Prime] [NumberField K]

theorem HasGermOfActionOnFilledLevel.exists_algEquiv (h : HasGermOfActionOnFilledLevel A Z) (h' : HasGermOfActionOnFilledLevel A Z') (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g A.P) :
    ∃ ε : Z.E ≃ₐ[AlgebraicClosure K] Z'.E, LiesOver ε.toRingEquiv 1 := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  refine (exists_algEquiv_of_lifts hg hP Z Z' fun S S' => ?_).imp fun ε hε => ⟨by simp, by simpa using hε⟩
  filter_upwards [eventually_exists_lift X (.id _) ((h S).and (h' S'))] with σ ⟨e, lifts, above⟩
  obtain rfl : (X.proj e).toRingEquiv = σ := RingEquiv.ext above
  exact ⟨continuousAut _ (A.continuous_conj e), lifts⟩

theorem HasGermOfActionOnFilledLevel.exists_liesOver (h : HasGermOfActionOnFilledLevel A Z) (h' : HasGermOfActionOnFilledLevel A Z') (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g A.P)
    (e : X.E) : ∃ ε : Z.E ≃+* Z'.E, LiesOver ε e := by
  have twist : LiesOver (Z.transportEquiv (X.proj e).toRingEquiv (continuousAut _ (A.continuous_conj e))) e :=
    ⟨Z.transportEquiv_algebraMap _ _, Z.transportEquiv_smul _ _⟩
  obtain ⟨ε, hε⟩ := (twist.hasGermOfActionOnFilledLevel_of_liesOver h).exists_algEquiv h' hg hP
  have := twist.trans hε
  exact one_mul e ▸ ⟨_, this⟩

theorem HasGermOfActionOnFilledLevel.exists_realization (h : HasGermOfActionOnFilledLevel A Z) (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g A.P) :
    ∃ R : RamifiedRealization p X, R.IsFilled N := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.E →* Z.E ≃+* Z.E, ∀ e, LiesOver (ρ e) e := by
    choose ρ hρ using h.exists_liesOver h hg hP
    exact ⟨.mk' ρ fun e d => (hρ _).unique ((hρ d).trans (hρ e)) hg hP, hρ⟩
  have small (y : Z.E) : ∀ᶠ e in 𝓝 1, ρ e y = y := (h {y}).mono fun e ⟨ε, const, deck, fixed⟩ => by
    rw [(hρ e).unique ⟨const, deck⟩ hg hP, fixed y (by simp)]
  obtain ⟨_, coe⟩ : ∃ _ : MulSemiringAction X.Δ Z.E, ∀ (δ : X.Δ) y, ρ δ y = δ • y :=
    ⟨.compHom Z.E (ρ.comp X.Δ.subtype), fun _ _ => rfl⟩
  have smul (x) (y : Z.E) : A.q x • y = x.1 • y :=
    (RingEquiv.congr_fun ((liesOver_deck Z x).unique (hρ _) hg hP) y).trans (coe _ y)
  have : SMulCommClass X.Δ (AlgebraicClosure K) Z.E := ⟨fun δ c y => by
    simp [← coe, Algebra.smul_def, (hρ δ).1, MonoidHom.mem_ker.1 δ.2]⟩
  have isOpen (y : Z.E) : IsOpen (stabilizer X.Δ y : Set X.Δ) := Subgroup.isOpen_of_mem_nhds _ <|
    ((continuous_subtype_val.tendsto (1 : X.Δ)).eventually (small y)).mono fun δ hδ => (coe δ y).symm.trans hδ
  refine ⟨⟨⟨Z.E, isOpen, Z.trdeg, fun U => ?_, fun f hf => Z.exists_root f fun V top hk => hf ⟨V, top, hk⟩⟩,
    ρ, coe, fun e => (hρ e).1, small⟩, fun γ hγ (y : Z.E) => ?_, fun γ hγ hN => ?_⟩
  · let V : OpenSubgroup A.P := ⟨(U.toSubgroup.subgroupOf _).map A.q,
      A.q.isOpenMap_of_sigmaCompact A.surjective_q A.continuous_q _ (U.isOpen.preimage continuous_subtype_val)⟩
    have := Z.isFunctionField_level V
    refine fg_fixedPoints (G := U.toSubgroup) (fun y => (isOpen y).preimage continuous_subtype_val) (Z.level V.toSubgroup) ?_
    rintro y hy ⟨_, x, hx, rfl⟩
    exact (smul x y).trans (hy ⟨x.1, hx⟩)
  · refine (smul ⟨γ, cuspidalPart_le_self hγ⟩ y).symm.trans ?_
    rw [A.q_eq_one.2 hγ, one_smul]
  · obtain ⟨w, hw⟩ : ∃ w : Place (AlgebraicClosure K) Z.E, γ • w.ring = w.ring := hγ
    refine (A.q_eq_one (x := ⟨γ, hN⟩)).1 (Z.unramified w.1 w.2 w.3 _ (smul_valuationSubring_eq_iff.2 fun y => ?_))
    rw [smul]
    exact smul_valuationSubring_eq_iff.1 hw y

variable (A) in
theorem exists_equiv_of_isFilled (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g A.P) {R R' : RamifiedRealization p X}
    (h : R.IsFilled N) (h' : R'.IsFilled N) :
    ∃ ε : R.E ≃ₐ[AlgebraicClosure K] R'.E, ∀ e y, ε (R.act e y) = R'.act e (ε y) := by
  obtain ⟨Z, φ, germ, act⟩ := exists_universalCover A h
  obtain ⟨Z', φ', germ', act'⟩ := exists_universalCover A h'
  obtain ⟨ε, hε⟩ := germ.exists_algEquiv germ' hg hP
  refine ⟨(φ.trans ε).trans φ'.symm, fun e y => φ'.injective ?_⟩
  obtain ⟨η, hη, eq⟩ := act e
  obtain ⟨η', hη', eq'⟩ := act' e
  suffices ε (η (φ y)) = η' (ε (φ y)) by simpa [eq, eq']
  exact RingEquiv.congr_fun ((hη.trans hε).unique ((Commute.one_left e).eq ▸ hε.trans hη') hg hP) (φ y)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
