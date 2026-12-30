import Mathlib

noncomputable section

namespace PadicSections.G
namespace GenBCResMap

variable {F F' E E' : Type} [Field F] [Field F'] [Field E] [Field E'] [Algebra F E]
  [Algebra F' E'] (jF : F →+* F') (j : E →+* E')

theorem pres (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    (σ : E' ≃ₐ[F'] E') (a : E) : ∃ b, σ (j a) = j b := by
  set f := minpoly F a with hf
  have hf0 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have hs := Normal.splits (F := F) (K := E) inferInstance a
  have key : (f.map (algebraMap F E)).map j = (f.map jF).map (algebraMap F' E') := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext hj
  have hroot : ((f.map (algebraMap F E)).map j).IsRoot (σ (j a)) := by
    rw [key, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_algEquiv]
    have h0 : ((f.map jF).map (algebraMap F' E')).eval (j a) = 0 := by
      rw [← key, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Polynomial.eval_map_algebraMap, hf, minpoly.aeval, map_zero]
    rw [Polynomial.eval_map_algebraMap] at h0
    simp [AlgHom.comp_apply, h0]
  obtain ⟨b, hb⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hf0) hroot
  exact ⟨b, hb.symm⟩

variable {jF j}

def restrictAutFun (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    (σ : E' ≃ₐ[F'] E') (a : E) : E := (pres jF j hj σ a).choose

theorem map_rfun_eq (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    (σ : E' ≃ₐ[F'] E') (a : E) : j (restrictAutFun hj σ a) = σ (j a) :=
  (pres jF j hj σ a).choose_spec.symm

def restrictAutAlgHom (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    (σ : E' ≃ₐ[F'] E') : E →ₐ[F] E where
  toFun := restrictAutFun hj σ
  map_one' := j.injective (by rw [map_rfun_eq, map_one, map_one])
  map_mul' a b := j.injective (by rw [map_rfun_eq, map_mul, map_mul, map_mul, map_rfun_eq, map_rfun_eq])
  map_zero' := j.injective (by rw [map_rfun_eq, map_zero, map_zero])
  map_add' a b := j.injective (by rw [map_rfun_eq, map_add, map_add, map_add, map_rfun_eq, map_rfun_eq])
  commutes' x := j.injective (by rw [map_rfun_eq, hj, AlgEquiv.commutes])

theorem ralg_bijective (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    (σ : E' ≃ₐ[F'] E') : Function.Bijective (restrictAutAlgHom hj σ) := by
  refine ⟨fun a b h => ?_, fun b => ⟨restrictAutFun hj σ.symm b, ?_⟩⟩
  · have h2 := congrArg j h
    change j (restrictAutFun hj σ a) = j (restrictAutFun hj σ b) at h2
    rw [map_rfun_eq, map_rfun_eq] at h2
    exact j.injective (σ.injective h2)
  · apply j.injective
    change j (restrictAutFun hj σ (restrictAutFun hj σ.symm b)) = j b
    rw [map_rfun_eq, map_rfun_eq, AlgEquiv.apply_symm_apply]

def res (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E] :
    (E' ≃ₐ[F'] E') →* (E ≃ₐ[F] E) where
  toFun σ := AlgEquiv.ofBijective (restrictAutAlgHom hj σ) (ralg_bijective hj σ)
  map_one' := by
    ext a
    apply j.injective
    change j (restrictAutFun hj 1 a) = j a
    rw [map_rfun_eq]
    rfl
  map_mul' σ τ := by
    ext a
    apply j.injective
    change j (restrictAutFun hj (σ * τ) a) = j (restrictAutFun hj σ (restrictAutFun hj τ a))
    rw [map_rfun_eq, map_rfun_eq, map_rfun_eq]
    rfl

theorem res_spec (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    (σ : E' ≃ₐ[F'] E') (a : E) : j (res hj σ a) = σ (j a) :=
  map_rfun_eq hj σ a

open scoped Topology in
theorem res_cont (hj : ∀ x, j (algebraMap F E x) = algebraMap F' E' (jF x)) [Normal F E]
    [Algebra.IsIntegral F' E'] : Continuous (res hj) := by
  apply continuous_of_continuousAt_one
  intro s hs
  rw [map_one] at hs
  obtain ⟨K0, hK0, hsub⟩ := (krullTopology_mem_nhds_one_iff F E s).1 hs
  let B := Module.finBasis F K0
  let U : Set (E' ≃ₐ[F'] E') :=
    ⋂ i, (MulAction.stabilizer (E' ≃ₐ[F'] E') (j (B i : E)) : Set (E' ≃ₐ[F'] E'))
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  have h1 : (1 : E' ≃ₐ[F'] E') ∈ U := Set.mem_iInter.2 fun i => Subgroup.one_mem _
  refine Filter.mem_map.2 (Filter.mem_of_superset (hU.mem_nhds h1) fun σ hσ => hsub ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  have hb : ∀ i, res hj σ (B i : E) = B i := fun i => by
    have := Set.mem_iInter.1 hσ i
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    apply j.injective
    rw [res_spec, this]
  have hext : (((res hj σ : E ≃ₐ[F] E) : E →ₐ[F] E).comp K0.val).toLinearMap =
      K0.val.toLinearMap := B.ext fun i => hb i
  intro x hx
  exact congrArg (fun f : K0 →ₗ[F] E => f ⟨x, hx⟩) hext

end GenBCResMap
end PadicSections.G
