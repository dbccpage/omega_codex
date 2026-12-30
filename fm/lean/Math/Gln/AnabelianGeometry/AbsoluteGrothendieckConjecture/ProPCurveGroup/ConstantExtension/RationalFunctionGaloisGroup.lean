import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.ConstantAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section

theorem continuous_galoisHom_of_fixed_mem_nhds {G K L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K] [Field L] [Algebra K L]
    (f : G →* (L ≃ₐ[K] L)) (h : ∀ x : L, {g : G | f g x = x} ∈ 𝓝 (1 : G)) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hs⟩ := hs
  let b := Module.finBasis K E
  have h1 : (⋂ i, {g : G | f g (b i) = b i}) ∈ 𝓝 (1 : G) := Filter.iInter_mem.2 fun i => h _
  refine Filter.mem_map.2 (Filter.mem_of_superset h1 fun g hg => hs ?_)
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have h2 : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : L) := by
    have := congrArg E.val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => map_smul E.val _ _)
  rw [h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Set.mem_iInter.1 hg i]

variable (p : ℕ) [Fact p.Prime]

abbrev padicRatFuncSubfield : Type := IntermediateField.adjoin ℚ_[p] ({RatFunc.X} : Set (RatFunc (Qb p)))

theorem algebraMap_padic_ratFunc_apply (c : ℚ_[p]) : algebraMap ℚ_[p] (RatFunc (Qb p)) c =
    algebraMap (Qb p) (RatFunc (Qb p)) (algebraMap ℚ_[p] (Qb p) c) := rfl

theorem isAlgebraic_padicRatFuncSubfield : Algebra.IsAlgebraic (padicRatFuncSubfield p) (RatFunc (Qb p)) := by
  let S := algebraicClosure (padicRatFuncSubfield p) (RatFunc (Qb p))
  let Ch : Qb p →ₐ[ℚ_[p]] RatFunc (Qb p) := ⟨RatFunc.C, fun c => (algebraMap_padic_ratFunc_apply p c).symm⟩
  have hC : ∀ c : Qb p, RatFunc.C c ∈ S := fun c => mem_algebraicClosure_iff'.2
    ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map Ch).tower_top
  have hX : RatFunc.X ∈ S := S.algebraMap_mem ⟨RatFunc.X, IntermediateField.subset_adjoin _ _ rfl⟩
  have hP : ∀ f : Polynomial (Qb p), algebraMap _ (RatFunc (Qb p)) f ∈ S := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact mul_mem (hC a) (pow_mem hX n)
  refine ⟨fun f => mem_algebraicClosure_iff.1 (show f ∈ S from ?_)⟩
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hP _) (hP _)

variable (Ω : Type) [Field Ω] [Algebra (RatFunc (Qb p)) Ω] [IsAlgClosure (RatFunc (Qb p)) Ω]

theorem isGalois_padicRatFuncSubfield : IsGalois (padicRatFuncSubfield p) Ω := by
  haveI := isAlgebraic_padicRatFuncSubfield p
  haveI : Algebra.IsAlgebraic (padicRatFuncSubfield p) Ω := Algebra.IsAlgebraic.trans (padicRatFuncSubfield p) (RatFunc (Qb p)) Ω
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc (Qb p))
  have : IsAlgClosure (padicRatFuncSubfield p) Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero (padicRatFuncSubfield p) := algebraRat.charZero _
  exact IsGalois.mk

def constantInClosure (c : Qb p) : Ω := algebraMap (RatFunc (Qb p)) Ω (algebraMap (Qb p) (RatFunc (Qb p)) c)

omit [IsAlgClosure (RatFunc (Qb p)) Ω] in
theorem constantInClosure_injective : Function.Injective (constantInClosure p Ω) := fun _ _ h =>
  (algebraMap (Qb p) (RatFunc (Qb p))).injective ((algebraMap (RatFunc (Qb p)) Ω).injective h)

omit [IsAlgClosure (RatFunc (Qb p)) Ω] in
theorem exists_restrict_constantInClosure (T : Ω ≃ₐ[padicRatFuncSubfield p] Ω) : ∃ σ : padicAbsGaloisGroup p, ∀ c, T (constantInClosure p Ω c) = constantInClosure p Ω (σ c) := by
  letI : Algebra (Qb p) Ω :=
    ((algebraMap (RatFunc (Qb p)) Ω).comp (algebraMap (Qb p) (RatFunc (Qb p)))).toAlgebra
  letI : Algebra ℚ_[p] Ω := ((algebraMap (RatFunc (Qb p)) Ω).comp (algebraMap ℚ_[p] (RatFunc (Qb p)))).toAlgebra
  haveI : IsScalarTower ℚ_[p] (Qb p) Ω := IsScalarTower.of_algebraMap_eq fun c => rfl
  haveI : IsScalarTower ℚ_[p] (padicRatFuncSubfield p) Ω := IsScalarTower.of_algebraMap_eq fun c => rfl
  exact ⟨(T.restrictScalars ℚ_[p]).restrictNormal (Qb p),
    fun c => ((T.restrictScalars ℚ_[p]).restrictNormal_commutes (Qb p) c).symm⟩

theorem exists_continuous_restriction_to_constants₂ : ∃ r : (Ω ≃ₐ[padicRatFuncSubfield p] Ω) →* padicAbsGaloisGroup p, Continuous r ∧ Function.Surjective r ∧
    (∀ T c, T (constantInClosure p Ω c) = constantInClosure p Ω (r T c)) ∧ ∀ T g, T (algebraMap (RatFunc (Qb p)) Ω g) =
      algebraMap (RatFunc (Qb p)) Ω (ratFuncConstantMap (r T) g) := by
  haveI := isGalois_padicRatFuncSubfield p Ω
  choose r hr using exists_restrict_constantInClosure p Ω
  let r' : (Ω ≃ₐ[padicRatFuncSubfield p] Ω) →* padicAbsGaloisGroup p := MonoidHom.mk' r fun a b => AlgEquiv.ext fun c =>
    constantInClosure_injective p Ω (by rw [← hr, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr, hr])
  refine ⟨r', continuous_galoisHom_of_fixed_mem_nhds _ fun c => Filter.mem_of_superset
    ((stabilizer_isOpen_of_isIntegral (K := padicRatFuncSubfield p) (constantInClosure p Ω c)).mem_nhds (Subgroup.one_mem _))
    fun g hg => constantInClosure_injective p Ω ((hr g c).symm.trans hg), fun σ => ?_, hr, fun T g => ?_⟩
  · let e : RatFunc (Qb p) ≃+* RatFunc (Qb p) := RingEquiv.ofRingHom (ratFuncConstantMap σ) (ratFuncConstantMap σ⁻¹)
      (by rw [← sR_mul, mul_inv_cancel, ratFuncConstantMap_one]) (by rw [← sR_mul, inv_mul_cancel, ratFuncConstantMap_one])
    have h1 : ∀ f ∈ IntermediateField.adjoin ℚ_[p] ({RatFunc.X} : Set (RatFunc (Qb p))), ratFuncConstantMap σ f = f := by
      intro f hf
      induction hf using IntermediateField.adjoin_induction with
      | mem x hx => rw [hx]; exact ratFuncConstantMap_X σ
      | algebraMap c => rw [algebraMap_padic_ratFunc_apply, sR_C, σ.commutes]
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    have hT : ∀ g, IsAlgClosure.equivOfEquiv Ω Ω e (algebraMap _ Ω g) = algebraMap _ Ω (ratFuncConstantMap σ g) :=
      fun g => IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e g
    let T1 : Ω ≃ₐ[padicRatFuncSubfield p] Ω := AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv Ω Ω e) fun f =>
      (hT f.1).trans (congrArg (algebraMap _ Ω) (h1 f.1 f.2))
    refine ⟨T1, AlgEquiv.ext fun c => constantInClosure_injective p Ω ((hr T1 c).symm.trans ?_)⟩
    exact (hT _).trans (congrArg (algebraMap _ Ω) (sR_C σ c))
  · refine RingHom.congr_fun (ratFunc_ringHom_ext_const_X₂ ((T : Ω →+* Ω).comp (algebraMap _ Ω))
      ((algebraMap _ Ω).comp (ratFuncConstantMap (r T))) (fun c => ?_) ?_) g
    · exact (hr T c).trans (congrArg (algebraMap _ Ω) (sR_C (r T) c).symm)
    · exact (T.commutes ⟨RatFunc.X, IntermediateField.subset_adjoin _ _ rfl⟩).trans
        (congrArg (algebraMap _ Ω) (ratFuncConstantMap_X (r T)).symm)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
