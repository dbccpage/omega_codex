import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section

theorem continuous_galoisHom_of_stabilizer_mem_nhds {G K L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K] [Field L] [Algebra K L]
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

theorem algEquiv_stabilizer_mem_nhds_one {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L] (x : L) :
    {g : L ≃ₐ[K] L | g x = x} ∈ 𝓝 (1 : L ≃ₐ[K] L) :=
  (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (Subgroup.one_mem _)

variable {p : ℕ} [Fact p.Prime]

def isConstantsLift (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p) (σ : padicAbsGaloisGroup p) : Prop :=
  T (tt p) = tt p ∧ ∀ c : Qb p, T (cst p c) = cst p (σ c)

theorem isConstantsLift_symm {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) : isConstantsLift T.symm σ⁻¹ :=
  ⟨T.injective (by rw [T.apply_symm_apply, h.1]), fun c => T.injective (by
    rw [T.apply_symm_apply, h.2]; exact congrArg _ (σ.apply_symm_apply c).symm)⟩

theorem Lift_trans {T T' : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ σ' : padicAbsGaloisGroup p} (h : isConstantsLift T σ) (h' : isConstantsLift T' σ') :
    isConstantsLift (T.trans T') (σ' * σ) :=
  ⟨by rw [RingEquiv.trans_apply, h.1, h'.1], fun c => by rw [RingEquiv.trans_apply, h.2, h'.2]; rfl⟩

def ratFuncCoefficientwiseAction (σ : padicAbsGaloisGroup p) : RatFunc (Qb p) ≃+* RatFunc (Qb p) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)

theorem ratFuncGaloisAction_algebraMap_polynomial (σ : padicAbsGaloisGroup p) (f : Polynomial (Qb p)) :
    ratFuncCoefficientwiseAction σ (algebraMap _ _ f) = algebraMap _ (RatFunc (Qb p)) (f.map σ.toRingEquiv.toRingHom) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

theorem ratFuncGaloisAction_X (σ : padicAbsGaloisGroup p) : ratFuncCoefficientwiseAction σ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncGaloisAction_algebraMap_polynomial, Polynomial.map_X]

theorem ratFuncGaloisAction_C (σ : padicAbsGaloisGroup p) (c : Qb p) : ratFuncCoefficientwiseAction σ (RatFunc.C c) = RatFunc.C (σ c) := by
  rw [← RatFunc.algebraMap_C, ratFuncGaloisAction_algebraMap_polynomial, Polynomial.map_C, RatFunc.algebraMap_C]; rfl

theorem ratFunc_ringHom_ext {M : Type} [Field M] (f g : RatFunc (Qb p) →+* M) (h1 : f RatFunc.X = g RatFunc.X)
    (h2 : ∀ c, f (RatFunc.C c) = g (RatFunc.C c)) : f = g := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (Qb p))) (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · simpa using h2 c
  · simpa using h1

theorem isConstantsLift_apply_algebraMap {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) (f : RatFunc (Qb p)) :
    T (algebraMap _ _ f) = algebraMap _ (RatFuncAlgClosure p) (ratFuncCoefficientwiseAction σ f) :=
  RingHom.congr_fun (ratFunc_ringHom_ext (T.toRingHom.comp (algebraMap _ _)) ((algebraMap _ (RatFuncAlgClosure p)).comp (ratFuncCoefficientwiseAction σ).toRingHom)
    (h.1.trans (congrArg (algebraMap _ (RatFuncAlgClosure p)) (ratFuncGaloisAction_X σ).symm))
    fun c => (h.2 c).trans (congrArg (algebraMap _ (RatFuncAlgClosure p)) (ratFuncGaloisAction_C σ c).symm)) f

theorem isConstantsLift_one_apply_algebraMap {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} (h : isConstantsLift T 1) (f : RatFunc (Qb p)) :
    T (algebraMap _ _ f) = algebraMap _ (RatFuncAlgClosure p) f :=
  RingHom.congr_fun (ratFunc_ringHom_ext (T.toRingHom.comp (algebraMap _ _)) (algebraMap _ (RatFuncAlgClosure p)) h.1 fun c => h.2 c) f

theorem exists_isConstantsLift (σ : padicAbsGaloisGroup p) : ∃ T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p, isConstantsLift T σ :=
  ⟨IsAlgClosure.equivOfEquiv (RatFuncAlgClosure p) (RatFuncAlgClosure p) (ratFuncCoefficientwiseAction σ), by
    rw [tt, IsAlgClosure.equivOfEquiv_algebraMap, ratFuncGaloisAction_X], fun c => by
    rw [cst, IsAlgClosure.equivOfEquiv_algebraMap, ratFuncGaloisAction_C, cst]⟩

def geometricElementOfIdentityLift {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} (h : isConstantsLift T 1) : RatFuncAbsGaloisGroup p := AlgEquiv.ofRingEquiv (f := T) (isConstantsLift_one_apply_algebraMap h)

theorem geometric_automorphism_lifts_one (γ : RatFuncAbsGaloisGroup p) : isConstantsLift γ.toRingEquiv 1 := ⟨γ.commutes _, fun _ => γ.commutes _⟩

def constantsLiftConj {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) : RatFuncAbsGaloisGroup p →* RatFuncAbsGaloisGroup p :=
  MonoidHom.mk' (fun γ => geometricElementOfIdentityLift (T := (T.symm.trans γ.toRingEquiv).trans T) (by
    simpa using Lift_trans (Lift_trans (isConstantsLift_symm h) (geometric_automorphism_lifts_one γ)) h))
    fun a b => AlgEquiv.ext fun z => by
      change T (a (b (T.symm z))) = T (a (T.symm (T (b (T.symm z)))))
      rw [T.symm_apply_apply]

theorem constantsLiftConj_apply {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) (γ : RatFuncAbsGaloisGroup p) (z : RatFuncAlgClosure p) :
    constantsLiftConj h γ z = T (γ (T.symm z)) := rfl

theorem conj_spec {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) (γ : RatFuncAbsGaloisGroup p) (z : RatFuncAlgClosure p) :
    constantsLiftConj h γ (T z) = T (γ z) := by rw [constantsLiftConj_apply, T.symm_apply_apply]

theorem continuous_constantsLiftConj {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) : Continuous (constantsLiftConj h) :=
  continuous_galoisHom_of_stabilizer_mem_nhds _ fun x => Filter.mem_of_superset (algEquiv_stabilizer_mem_nhds_one (K := RatFunc (Qb p)) (T.symm x)) fun g hg => by
    change T (g (T.symm x)) = x
    rw [hg, T.apply_symm_apply]

theorem conj_surj {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p} (h : isConstantsLift T σ) : Function.Surjective (constantsLiftConj h) :=
  fun γ => ⟨constantsLiftConj (isConstantsLift_symm h) γ, AlgEquiv.ext fun z => by
    rw [constantsLiftConj_apply, constantsLiftConj_apply]; simp⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
