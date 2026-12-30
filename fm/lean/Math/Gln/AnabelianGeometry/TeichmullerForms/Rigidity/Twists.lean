import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.DifferentialTransport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Rigidity
open scoped Pointwise

variable {g : ℕ} {P : ProfiniteGrp.{0}}

namespace Curve
variable {C C' C'' : Curve g} {e : C.F ≃+* C'.F} {σ : Qbar ≃+* Qbar}

theorem existsUnique_constants (e : C.F ≃+* C'.F) :
    ∃! σ : Qbar ≃+* Qbar, ∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c) := by
  have (C : Curve g) : CharZero C.F := Algebra.charZero_of_charZero Qbar C.F
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  have h := e.toRingHom.toRatAlgHom.restrictNormal_commutes Qbar
  exact ⟨(e.toRingHom.toRatAlgHom.restrictNormal' Qbar).toRingEquiv, fun c => (h c).symm,
    fun τ hτ => RingEquiv.ext fun c => (algebraMap Qbar C'.F).injective ((h c).trans (hτ c)).symm⟩

@[simps] def Frame.map (q : C.Frame) (e : C.F ≃+* C'.F) : C'.Frame where
  x := e q.x
  u := e ∘ q.u
  independent := by
    obtain ⟨σ, he, -⟩ := existsUnique_constants e
    simpa [Function.comp_def] using q.independent.map_of_surjective_injectiveₛ σ
      (Transport.map he).toAddMonoidHom σ.surjective (Transport.map_injective he)
      (Transport.map he).map_smulₛₗ
  span := by
    obtain ⟨σ, he, -⟩ := existsUnique_constants e
    rw [← Transport.map_holomorphic he, ← q.span, Submodule.map_span, ← Set.range_comp]
    simp [Function.comp_def]

@[ext] theorem Frame.ext {q q' : C.Frame} (hx : q.x = q'.x) (hu : q.u = q'.u) : q = q' := by
  cases q; cases q'; congr

@[simp] theorem Frame.map_refl (q : C.Frame) : q.map (.refl _) = q := rfl

@[simp] theorem Frame.map_map (q : C.Frame) (e : C.F ≃+* C'.F) (e' : C'.F ≃+* C''.F) :
    (q.map e).map e' = q.map (e.trans e') := rfl

theorem Frame.map_surjective (e : C.F ≃+* C'.F) : Function.Surjective fun q : C.Frame => q.map e :=
  fun q => ⟨q.map e.symm, by simp⟩

theorem Frame.InUnitBall.map {q : C.Frame} {𝕜 : Type} [NormedField 𝕜] {ι ι' : Qbar →+* 𝕜}
    (hq : q.InUnitBall ι) (he : ∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c))
    (hι : ∀ c, ι' (σ c) = ι c) : (q.map e).InUnitBall ι' := fun φ hφ =>
  hq ⟨φ.1.comp e.toRingHom, fun c => by simp [he, φ.2, hι]⟩ fun y => hφ (e y)

theorem Frame.inUnitBall_map (he : ∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c))
    (q : C.Frame) {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) :
    (q.map e).InUnitBall ι ↔ q.InUnitBall (ι.comp σ) :=
  ⟨fun h => by simpa using h.map (ι' := ι.comp σ) (Transport.symm_algebraMap he) (by simp),
    fun h => h.map he fun _ => rfl⟩

def twist (C : Curve g) (σ : Qbar ≃+* Qbar) : Curve g :=
  let ι := (algebraMap Qbar C.F).comp σ.symm.toRingHom
  have he (c : Qbar) : algebraMap Qbar C.F c = ι (σ c) := by simp [ι]
  { F := C.F
    algebra := ι.toAlgebra
    finite := @Transport.exists_transcendental _ _ _ C.algebra _ ι.toAlgebra (.refl _) σ he C.finite
    genus := (@Transport.rank_holomorphic _ _ _ C.algebra _ ι.toAlgebra (.refl _) σ he 1).trans C.genus }

end Curve

theorem Rigidity.continuous_of_isOpen_stabilizer {G F E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Field F] [Field E] [Algebra F E] (ρ : G →* E ≃ₐ[F] E)
    (h : ∀ y, IsOpen {γ | ρ γ y = y}) : Continuous ρ := by
  refine continuous_of_continuousAt_one ρ fun U hU => ?_
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff F E U).1 (map_one ρ ▸ hU)
  let b := Module.finBasis F L
  refine Filter.mem_map.2 <| Filter.mem_of_superset
    (Filter.iInter_mem.2 fun i => (h (b i)).mem_nhds (by simp)) fun γ hγ => hL fun y => ?_
  exact LinearMap.congr_fun (b.ext (f₁ := (ρ γ).toLinearMap ∘ₗ L.val.toLinearMap)
    (f₂ := L.val.toLinearMap) (Set.mem_iInter.1 hγ)) y

namespace MarkedCurve
variable {X Y Z : MarkedCurve g P} {e : X.F ≃+* Y.F} {e' : Y.F ≃+* Z.F} {α β : P ≃ₜ* P}
  {σ τ : Qbar ≃+* Qbar}

instance algebraCover (X : MarkedCurve g P) : Algebra Qbar X.E :=
  ((algebraMap X.F X.E).comp (algebraMap Qbar X.F)).toAlgebra

instance isScalarTower (X : MarkedCurve g P) : IsScalarTower Qbar X.F X.E := .of_algebraMap_eq' rfl

instance smulCommClass (X : MarkedCurve g P) : SMulCommClass P Qbar X.E :=
  ⟨fun γ c y => by simpa using smul_comm γ (algebraMap Qbar X.F c) y⟩

instance faithfulSMul (X : MarkedCurve g P) : FaithfulSMul P X.E := X.isGaloisGroup.faithful

theorem finite_orbit (X : MarkedCurve g P) (y : X.E) : (MulAction.orbit P y).Finite :=
  have := Subgroup.quotient_finite_of_isOpen _ (X.isOpen y)
  Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer P y).symm

instance isGalois (X : MarkedCurve g P) : IsGalois X.F X.E := by
  have := Algebra.charZero_of_charZero Qbar X.F
  suffices Normal X.F X.E from {}
  refine normal_iff.2 fun y => ?_
  have := (X.finite_orbit y).fintype
  let f : Polynomial X.E := ∏ z : MulAction.orbit P y, (.X - .C z.1)
  have hf (γ : P) : γ • f = f := Finset.smul_prod'.trans <|
    Fintype.prod_equiv (MulAction.toPerm γ) _ _ fun z => by simp [smul_sub]
  have hm : f.Monic := Polynomial.monic_prod_X_sub_C _ _
  obtain ⟨f₀, h₀, -, hm₀⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts f).2 fun n => X.isGaloisGroup.isInvariant.isInvariant _
      fun γ => by rw [← Polynomial.coeff_smul, hf]) hm
  have hy : f₀.aeval y = 0 := by
    rw [← Polynomial.eval_map_algebraMap, h₀, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨y, MulAction.mem_orbit_self y⟩) (by simp)
  exact ⟨⟨f₀, hm₀, hy⟩, .of_dvd (g := f) (.prod fun _ _ => .X_sub_C _) hm.ne_zero
    (h₀ ▸ Polynomial.map_dvd _ (minpoly.dvd _ _ hy))⟩

def cover (X : MarkedCurve g P) (N : Subgroup P) : IntermediateField X.F X.E :=
  FixedPoints.intermediateField N

theorem mem_cover {N : Subgroup P} {y : X.E} : y ∈ X.cover N ↔ ∀ γ ∈ N, γ • y = y := by
  simp [cover]

theorem fixingSubgroup_cover (X : MarkedCurve g P) {N : Subgroup P} (hN : IsClosed (N : Set P)) :
    (X.cover N).fixingSubgroup = N.map (MulSemiringAction.toAlgAut P X.F X.E) := by
  have h := continuous_of_isOpen_stabilizer (MulSemiringAction.toAlgAut P X.F X.E) X.isOpen
  refine .trans ?_ (InfiniteGalois.fixingSubgroup_fixedField ⟨N.map _, h.isClosedMap _ hN⟩)
  congr 1
  ext y
  simp [mem_cover]

theorem toAlgAut_bijective (X : MarkedCurve g P) :
    Function.Bijective (MulSemiringAction.toAlgAut P X.F X.E) := by
  refine ⟨MulSemiringAction.toAlgEquiv_injective X.F X.E, ?_⟩
  rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← X.fixingSubgroup_cover isClosed_univ, cover,
    IsGaloisGroup.fixedPoints_top, IntermediateField.fixingSubgroup_bot]

theorem exists_galoisEquiv (X : MarkedCurve g P) :
    ∃ ψ : P ≃ₜ* (X.E ≃ₐ[X.F] X.E), ∀ γ y, ψ γ y = γ • y :=
  let ψ := MulEquiv.ofBijective _ X.toAlgAut_bijective
  have h : Continuous ψ.toEquiv := continuous_of_isOpen_stabilizer ψ.toMonoidHom X.isOpen
  ⟨⟨ψ, h, h.continuous_symm_of_equiv_compact_to_t2⟩, fun _ _ => rfl⟩

theorem exists_smul_eq (X : MarkedCurve g P) (ε : X.E ≃+* X.E)
    (h : ∀ y, ε (algebraMap X.F _ y) = algebraMap X.F _ y) : ∃ γ : P, ∀ y, γ • y = ε y :=
  (X.toAlgAut_bijective.2 (.ofRingEquiv h)).imp fun _ => AlgEquiv.congr_fun

theorem finrank_cover (X : MarkedCurve g P) (N : OpenSubgroup P) :
    Module.finrank X.F (X.cover N.toSubgroup) = N.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, X.fixingSubgroup_cover N.isClosed,
    Subgroup.index_map_of_bijective X.toAlgAut_bijective]

instance instFiniteDimensionalFSubtypeEMemIntermediateFieldCover (X : MarkedCurve g P) (N : OpenSubgroup P) : FiniteDimensional X.F (X.cover N.toSubgroup) :=
  .of_finrank_pos <| X.finrank_cover N ▸ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

theorem mem_of_smul_eq (X : MarkedCurve g P) (N : OpenSubgroup P) {γ : P}
    (h : ∀ y ∈ X.cover N.toSubgroup, γ • y = y) : γ ∈ N :=
  (Subgroup.mem_map_iff_mem X.toAlgAut_bijective.1).1 <|
    (X.fixingSubgroup_cover N.isClosed).le fun y => h y y.2

theorem exists_subset_cover (X : MarkedCurve g P) (s : Finset X.E) :
    ∃ N : OpenNormalSubgroup P, ∀ y ∈ s, y ∈ X.cover N.toSubgroup := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_biInter_finset (s := s) fun y _ => X.isOpen y) (by simp)
  exact ⟨N, fun y hy => mem_cover.2 fun γ hγ => Set.mem_iInter₂.1 (hN hγ) y hy⟩

theorem exists_equivariant (ε : X.E ≃+* Y.E)
    (h : ∀ y, ε (algebraMap X.F _ y) = algebraMap Y.F _ (e y)) :
    ∃ α : P ≃ₜ* P, ∀ (γ : P) y, ε (γ • y) = α γ • ε y := by
  choose a ha using fun γ : P => Y.exists_smul_eq
    (ε.symm.trans ((MulSemiringAction.toRingEquiv P X.E γ).trans ε))
    (e.surjective.forall.2 fun y => by simp [← h])
  choose b hb using fun γ : P => X.exists_smul_eq
    (ε.trans ((MulSemiringAction.toRingEquiv P Y.E γ).trans ε.symm))
    fun y => by simp [h, ε.symm_apply_eq]
  let α : P ≃* P :=
    { toFun := a
      invFun := b
      left_inv γ := eq_of_smul_eq_smul fun y : X.E => by simp [ha, hb]
      right_inv γ := eq_of_smul_eq_smul fun y : Y.E => by simp [ha, hb]
      map_mul' γ δ := eq_of_smul_eq_smul fun y : Y.E => by simp [ha, mul_smul] }
  obtain ⟨ψ, hψ⟩ := Y.exists_galoisEquiv
  have hα : Continuous α.toEquiv := ψ.toHomeomorph.comp_continuous_iff.1 <|
    continuous_of_isOpen_stabilizer (α.trans ψ.toMulEquiv).toMonoidHom fun y => by
      convert X.isOpen (ε.symm y) using 1
      ext γ
      change ψ (a γ) y = y ↔ _
      simp [hψ, ha, ε.eq_symm_apply]
  exact ⟨⟨α, hα, hα.continuous_symm_of_equiv_compact_to_t2⟩,
    fun γ y => .trans (by simp) (ha γ (ε y)).symm⟩

theorem Induces.refl (X : MarkedCurve g P) : X.Induces X (.refl _) (.refl P) (.refl Qbar) :=
  ⟨fun _ => rfl, .refl _, fun _ => rfl, fun _ _ => rfl⟩

theorem Induces.symm (h : X.Induces Y e α σ) : Y.Induces X e.symm α.symm σ.symm := by
  obtain ⟨he, ε, hε, hα⟩ := h
  exact ⟨Transport.symm_algebraMap he, ε.symm, by simp [ε.symm_apply_eq, hε],
    by simp [ε.symm_apply_eq, hα]⟩

theorem Induces.trans (h : X.Induces Y e α σ) (h' : Y.Induces Z e' β τ) :
    X.Induces Z (e.trans e') (α.trans β) (σ.trans τ) := by
  obtain ⟨he, ε, hε, hα⟩ := h
  obtain ⟨he', ε', hε', hβ⟩ := h'
  exact ⟨by simp [he, he'], ε.trans ε', by simp [hε, hε'], by simp [hα, hβ]⟩

theorem Induces.induces_iff (h : X.Induces Y e α σ) :
    X.Induces Y e β τ ↔ τ = σ ∧ ∃ δ : P, ∀ γ, β γ = δ * α γ * δ⁻¹ := by
  obtain ⟨he, ε, hε, hα⟩ := h
  constructor
  · rintro ⟨he', ε', hε', hβ⟩
    obtain ⟨δ, hδ⟩ := Y.exists_smul_eq (ε.symm.trans ε') <| e.surjective.forall.2 fun y => by
      simpa [← hε] using hε' y
    refine ⟨(Curve.existsUnique_constants e).unique he' he, δ, fun γ => eq_mul_inv_of_mul_eq ?_⟩
    exact eq_of_smul_eq_smul (α := Y.E) <| ε.surjective.forall.2 fun y => by
      simp [mul_smul, hδ, ← hα, hβ]
  · rintro ⟨rfl, δ, hδ⟩
    exact ⟨he, ε.trans (MulSemiringAction.toRingEquiv P Y.E δ), by simp [hε],
      by simp [hδ, hα, mul_smul]⟩

theorem Isomorphic.equivalence : Equivalence (Isomorphic (g := g) (P := P)) :=
  ⟨fun X => ⟨_, .refl X⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩

theorem exists_twist (X : MarkedCurve g P) (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) :
    ∃ Y e, X.Induces Y e α σ := by
  refine ⟨{
    toCurve := X.toCurve.twist σ
    E := X.E
    coverAlgebra := X.coverAlgebra
    action := MulSemiringAction.compHom X.E α.symm.toMonoidHom
    isGaloisGroup := @IsGaloisGroup.of_mulEquiv P X.F X.E _ _ _ _ X.action X.isGaloisGroup P _
      (MulSemiringAction.compHom X.E α.symm.toMonoidHom) α.symm.toMulEquiv fun _ _ => rfl
    isOpen y := (X.isOpen y).preimage α.symm.continuous
    unramified V hV hc γ hγ := (map_eq_one_iff _ α.symm.injective).1 <|
      X.unramified V hV (σ.symm.surjective.forall.2 hc) (α.symm γ) hγ },
    .refl X.F, fun c => ?_, .refl X.E, fun _ => rfl, fun γ y => ?_⟩
  · exact congrArg (algebraMap Qbar X.F) (σ.symm_apply_apply c).symm
  · exact congrArg (fun δ : P => δ • y) (α.symm_apply_apply γ).symm

end MarkedCurve
end MainClauses.AnabelianReciprocity.Forms
