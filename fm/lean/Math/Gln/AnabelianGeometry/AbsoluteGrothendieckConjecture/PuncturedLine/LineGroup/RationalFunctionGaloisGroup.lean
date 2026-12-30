import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.MaximalProPExtension

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev padicRationalFunctionField : Type := IntermediateField.adjoin ℚ_[p] ({RatFunc.X} : Set (RatFunc (Qb p)))

theorem algebraMap_padic_ratFunc_eq_C (c : ℚ_[p]) : algebraMap ℚ_[p] (RatFunc (Qb p)) c = RatFunc.C (algebraMap ℚ_[p] (Qb p) c) := rfl

def ratFuncConstantsAlgHom : Qb p →ₐ[ℚ_[p]] RatFunc (Qb p) := ⟨RatFunc.C, fun c => (algebraMap_padic_ratFunc_eq_C p c).symm⟩

theorem isAlgebraic_padicRationalFunctionField_ratFunc : Algebra.IsAlgebraic (padicRationalFunctionField p) (RatFunc (Qb p)) := by
  let S := algebraicClosure (padicRationalFunctionField p) (RatFunc (Qb p))
  have hC : ∀ c : Qb p, RatFunc.C c ∈ S := fun c => mem_algebraicClosure_iff'.2
    ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map (ratFuncConstantsAlgHom p)).tower_top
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

instance lx_alg : Algebra.IsAlgebraic (padicRationalFunctionField p) (RatFuncAlgClosure p) :=
  haveI := isAlgebraic_padicRationalFunctionField_ratFunc p
  Algebra.IsAlgebraic.trans (padicRationalFunctionField p) (RatFunc (Qb p)) (RatFuncAlgClosure p)

instance lx_gal : IsGalois (padicRationalFunctionField p) (RatFuncAlgClosure p) := by
  have : IsAlgClosure (padicRationalFunctionField p) (RatFuncAlgClosure p) := ⟨inferInstance, inferInstance⟩
  have : CharZero (padicRationalFunctionField p) := algebraRat.charZero _
  exact IsGalois.mk

abbrev padicRationalFunctionGaloisGroup : Type := RatFuncAlgClosure p ≃ₐ[padicRationalFunctionField p] RatFuncAlgClosure p

variable {p}

theorem cst_injective : Function.Injective (cst p) := fun _ _ h =>
  RatFunc.C_injective ((algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).injective h)

theorem exists_isConstantsLift_toRingEquiv (T : padicRationalFunctionGaloisGroup p) : ∃ σ : padicAbsGaloisGroup p, isConstantsLift T.toRingEquiv σ := by
  have : IsScalarTower ℚ_[p] (Qb p) (RatFuncAlgClosure p) := IsScalarTower.of_algebraMap_eq fun c => rfl
  exact ⟨(T.restrictScalars ℚ_[p]).restrictNormal (Qb p),
    T.commutes ⟨RatFunc.X, IntermediateField.subset_adjoin _ _ rfl⟩,
    fun c => ((T.restrictScalars ℚ_[p]).restrictNormal_commutes (Qb p) c).symm⟩

theorem isConstantsLift_unique {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ σ' : padicAbsGaloisGroup p} (h : isConstantsLift T σ) (h' : isConstantsLift T σ') : σ = σ' :=
  AlgEquiv.ext fun c => cst_injective ((h.2 c).symm.trans (h'.2 c))

def restrictToConstants₂ : padicRationalFunctionGaloisGroup p →* padicAbsGaloisGroup p :=
  MonoidHom.mk' (fun T => (exists_isConstantsLift_toRingEquiv T).choose) fun a b =>
    isConstantsLift_unique (exists_isConstantsLift_toRingEquiv (a * b)).choose_spec
      (Lift_trans (exists_isConstantsLift_toRingEquiv b).choose_spec (exists_isConstantsLift_toRingEquiv a).choose_spec)

theorem res_Lift (T : padicRationalFunctionGaloisGroup p) : isConstantsLift T.toRingEquiv (restrictToConstants₂ T) := (exists_isConstantsLift_toRingEquiv T).choose_spec

theorem continuous_restrictToConstants : Continuous (restrictToConstants₂ (p := p)) :=
  continuous_galoisHom_of_stabilizer_mem_nhds _ fun c => Filter.mem_of_superset (algEquiv_stabilizer_mem_nhds_one (K := padicRationalFunctionField p) (cst p c)) fun g hg =>
    cst_injective (((res_Lift g).2 c).symm.trans hg)

theorem restrictToConstants_surjective : Function.Surjective (restrictToConstants₂ (p := p)) := fun σ => by
  obtain ⟨T, hT⟩ := exists_isConstantsLift σ
  have h1 : ∀ f ∈ IntermediateField.adjoin ℚ_[p] ({RatFunc.X} : Set (RatFunc (Qb p))), ratFuncCoefficientwiseAction σ f = f := by
    intro f hf
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact ratFuncGaloisAction_X σ
    | algebraMap c => rw [algebraMap_padic_ratFunc_eq_C, ratFuncGaloisAction_C, σ.commutes]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let T1 : padicRationalFunctionGaloisGroup p := AlgEquiv.ofRingEquiv (f := T) fun f =>
    (isConstantsLift_apply_algebraMap hT f.1).trans (congrArg (algebraMap _ (RatFuncAlgClosure p)) (h1 f.1 f.2))
  exact ⟨T1, isConstantsLift_unique (res_Lift T1) hT⟩

def geometricGaloisInclusion : RatFuncAbsGaloisGroup p →* padicRationalFunctionGaloisGroup p := MonoidHom.mk' (fun γ => γ.restrictScalars (padicRationalFunctionField p)) fun _ _ => rfl

theorem continuous_geometricGaloisInclusion : Continuous (geometricGaloisInclusion (p := p)) := continuous_galoisHom_of_stabilizer_mem_nhds _ fun x => algEquiv_stabilizer_mem_nhds_one (K := RatFunc (Qb p)) x

theorem geometricGaloisInclusion_injective : Function.Injective (geometricGaloisInclusion (p := p)) := fun _ _ h =>
  AlgEquiv.ext fun z => DFunLike.congr_fun h z

theorem restrictToConstants_eq_one_iff (T : padicRationalFunctionGaloisGroup p) : restrictToConstants₂ T = 1 ↔ ∃ γ, geometricGaloisInclusion γ = T := by
  constructor
  · intro h
    exact ⟨geometricElementOfIdentityLift (h ▸ res_Lift T : isConstantsLift T.toRingEquiv 1), AlgEquiv.ext fun _ => rfl⟩
  · rintro ⟨γ, rfl⟩
    exact isConstantsLift_unique (res_Lift _) (geometric_automorphism_lifts_one γ)

theorem geometricGaloisInclusion_eq_conj (T : padicRationalFunctionGaloisGroup p) {γ γ' : RatFuncAbsGaloisGroup p} (h : ∀ z, γ' (T.toRingEquiv z) = T.toRingEquiv (γ z)) :
    geometricGaloisInclusion γ' = T * geometricGaloisInclusion γ * T⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact AlgEquiv.ext h

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
