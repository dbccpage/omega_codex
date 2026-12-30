import Gln.AnabelianGeometry.TeichmullerForms.Ihara.DrinfeldPairs
import Gln.AnabelianGeometry.TeichmullerForms.Ihara.Marking

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
open Function Polynomial Markings Curves AnabelianReciprocityLaw.Layers.Places
open PadicSections.GrothendieckTeichmullerTheory (RatFuncClosure₂ Qb RatFuncAbsoluteGaloisGroup GeometricGaloisGroup₂ tt)

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {u : ℚ →+* k}

variable (Ω) in
theorem exists_fieldEquiv [IsAlgClosed k] (hu : u.IsIntegral) : ∃ (J : RatFuncClosure₂ ≃+* Ω) (i : Qb ≃+* k),
    Semilinear u (J : RatFuncClosure₂ →+* Ω) ∧ ∀ z : Qb, J z = algebraMap k[X] Ω (C (i z)) := by
  obtain ⟨J, hJ⟩ := exists_semilinear RatFuncClosure₂ Ω u
  have bijective : Bijective J := by
    algebraize [u]
    let _ := Polynomial.algebra ℚ k
    let _ := ((algebraMap k[X] Ω).comp (algebraMap ℚ[X] k[X])).toAlgebra
    let _ := J.toAlgebra
    have : IsScalarTower ℚ[X] k[X] Ω := .of_algebraMap_eq' rfl
    have : IsScalarTower ℚ[X] RatFuncClosure₂ Ω := .of_algebraMap_eq fun p => (hJ p).symm
    have : Algebra.IsAlgebraic k[X] Ω := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).2 inferInstance
    have : Algebra.IsAlgebraic ℚ[X] Ω := .trans _ k[X] _
    have : Algebra.IsAlgebraic RatFuncClosure₂ Ω := .extendScalars (Markings.algebraMap_injective (k := ℚ))
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := RatFuncClosure₂) (K := Ω)
  let e := RingEquiv.ofBijective J bijective
  let v : k →+* RatFuncClosure₂ := e.symm.toRingHom.comp ((algebraMap k[X] Ω).comp C)
  let i : k →+* Qb := v.codRestrict (algebraicClosure ℚ RatFuncClosure₂) fun z =>
    (congrArg (·.IsIntegralElem (v z)) (Subsingleton.elim (v.comp u) _)).mp ((hu z).map v)
  have hi : Bijective i := IsAlgClosed.ringHom_bijective_of_isIntegral i <| .tower_top u i <|
    (congrArg RingHom.IsIntegral (Subsingleton.elim _ _)).mp (algebraicClosure.isAlgebraic ℚ RatFuncClosure₂).isIntegral.1
  refine ⟨e, (RingEquiv.ofBijective i hi).symm, hJ, (RingEquiv.ofBijective i hi).surjective.forall.2 fun z => ?_⟩
  rw [RingEquiv.symm_apply_apply]
  exact e.apply_symm_apply _

variable {J : RatFuncClosure₂ ≃+* Ω} {i : Qb ≃+* k} (hJ : Semilinear u (J : RatFuncClosure₂ →+* Ω))
  (hi : ∀ z : Qb, J z = algebraMap k[X] Ω (C (i z)))
include hJ hi

omit [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem semilinear_conj (a : RatFuncAbsoluteGaloisGroup) {σ : k →+* k} (h : ∀ z : Qb, a z = i.symm (σ (i z))) :
    Semilinear σ (J.symm.trans (a.toRingEquiv.trans J) : Ω →+* Ω) := by
  have hX : algebraMap k[X] Ω X = J (algebraMap ℚ[X] RatFuncClosure₂ X) := by simpa using (hJ X).symm
  refine RingHom.congr_fun (f := (J.symm.trans (a.toRingEquiv.trans J) : Ω →+* Ω).comp (algebraMap k[X] Ω))
    (g := (algebraMap k[X] Ω).comp (mapRingHom σ)) (ringHom_ext (i.surjective.forall.2 fun z => ?_) ?_)
  · simpa [← hi, h] using hi (i.symm (σ (i z)))
  · simp [hX]

def geometric : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* GeometricGaloisGroup₂ :=
  ⟨hJ.restrict.1.codRestrict GeometricGaloisGroup₂ fun γ z => J.injective ((hJ.apply_restrict γ z).trans (by simp [hi])),
    hJ.restrict.continuous.subtype_mk _⟩

theorem apply_geometric (γ : Ω ≃ₐ[RatFunc k] Ω) (x : RatFuncClosure₂) : J ((geometric hJ hi γ).1 x) = γ (J x) :=
  hJ.apply_restrict γ x

theorem geometric_surjective : Surjective (geometric hJ hi) := fun a => by
  obtain ⟨γ, hγ⟩ := Semilinear.exists_eq (σ := .id k) (J := .id Ω) (by simp [Semilinear])
    (semilinear_conj hJ hi a.1 fun z => by simpa using a.2 z)
  exact ⟨γ, Subtype.ext (AlgEquiv.ext fun x => J.injective (by simpa [apply_geometric] using (hγ (J x)).symm))⟩

theorem inertiaOff_le_comap : inertiaOff Ω {none, some 0, some 1} ≤ PadicSections.GrothendieckTeichmullerTheory.InertiaOutsideCusps.comap (geometric hJ hi).1 := by
  refine inertiaOff_le ((Subgroup.isClosed_topologicalClosure _).preimage (geometric hJ hi).continuous) ?_
  rintro (_ | z) hz V hV γ hγ
  · simp at hz
  obtain ⟨h₀, h₁⟩ : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
  have unit (p : ℚ[X]) (h : (p.map u).eval z ≠ 0) : (V.comap (J : RatFuncClosure₂ →+* Ω)).valuation (algebraMap _ _ p) = 1 := by
    refine eq_of_le_of_not_lt ?_ ?_
    · rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, hJ]; exact hV.mem _
    · rwa [valuation_comap_lt_one_iff, hJ, hV.valuation_lt_one]
  have ht : algebraMap ℚ[X] RatFuncClosure₂ X = tt := IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) RatFuncClosure₂ X
  refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_biUnion (x := V.comap (J : RatFuncClosure₂ →+* Ω))
    ⟨fun z => ?_, ht ▸ unit X (by simpa), ?_⟩ (hJ.restrict_mem_inertiaAt hγ)))
  · simpa [hi] using hV.constants (i z)
  · have := unit (1 - X) (by simpa [sub_eq_zero] using h₁.symm)
    rwa [RingHom.map_sub, RingHom.map_one, ht] at this

omit hJ hi in
theorem surjectiveForSomeMarking (h : PadicSections.GrothendieckTeichmullerTheory.Main) : SurjectiveForSomeMarking := by
  obtain ⟨J, i, hJ, hi⟩ := exists_fieldEquiv (AlgebraicClosure (RatFunc (AlgebraicClosure ℚ)))
    (AlgebraicClosure.isAlgebraic ℚ).isIntegral.1
  obtain ⟨θ⟩ := nonempty_orientation ℚ
  obtain ⟨π, hπ, -, onto⟩ := h ((algebraMap _ ℂ).comp
    (i.trans (RingEquiv.ofBijective θ ⟨θ.injective, surjective_embedding θ⟩).symm).toRingHom)
  refine ⟨toTripod.comp (π.comp (geometric hJ hi)),
    toTripod_word.surjective.comp (hπ.onto.comp (geometric_surjective hJ hi)),
    fun γ hγ => (congrArg toTripod (hπ.ker.ge (inertiaOff_le_comap hJ hi hγ))).trans (map_one _), ?_⟩
  rintro _ ⟨φ, ⟨m, f, pair⟩, rfl⟩
  obtain ⟨σ, ⟨a, ha, acts⟩, -⟩ := onto _ _ (isGT pair)
  let τ := i.symm.trans (σ.toRingEquiv.trans i)
  refine ⟨{ τ with commutes' := by simp }, Induces.actsBy (σ := τ) (fun γ γ' hγ => ?_)
    (semilinear_conj hJ hi a (by simpa [τ] using ha))⟩
  change φ (toTripod (π (geometric hJ hi γ))) = toTripod (π (geometric hJ hi γ'))
  rw [acts (geometric hJ hi γ) (geometric hJ hi γ'), act_eq pair]
  · exact (toTripod_word _).symm
  · exact eq_mul_inv_of_mul_eq (AlgEquiv.ext fun x => by simpa [← apply_geometric hJ hi] using (hγ (J x)).symm)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Ihara
