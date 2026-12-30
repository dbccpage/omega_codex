import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.RootOrder

namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem isGalois_intermediateField_of_isAlgClosed {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] : IsGalois F Ω :=
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  {}
theorem padicConstantFieldCriterion_holds : PadicConstantFieldCriterion := by
  intro p _ K _ _ p2 gs mi Ω Ω' _ _ _ _ _ _ F _ F' _ e α fg fg' tr h
  have := isGalois_intermediateField_of_isAlgClosed F
  have := isGalois_intermediateField_of_isAlgClosed F'
  have t2 : T2Space (Ω' ≃ₐ[F'] Ω') := krullTopology_t2
  have := t2.t1Space
  have nw : ⊥ = HyperbolicCurves.MaximalProPKernel F' Set.univ := (eq_bot_iff.2 fun u m => by
    by_contra n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := u.1)) fun q => n (Subtype.ext (Eq.symm q))
    exact hN (Subgroup.mem_sInf.1 m (N.toSubgroup.comap (Ge F').subtype) ⟨inferInstance, N.isOpen.preimage continuous_subtype_val, fun _ _ _ => trivial⟩) rfl).symm
  obtain ⟨f, ⟨θ, a, b, c⟩, -⟩ := HyperbolicCurves.and_surfaceFunctionFieldExample.2.2.1 p .univ K Ω Ω' _ F F' ⊥ e α.toMonoidHom (.id _) p2 trivial gs fg fg' continuous_id Function.surjective_id (by simp) α.continuous
    (by rw [MonoidHom.range_eq_top.2 α.surjective]; exact isOpen_univ) (fun s t q x y k => h s x y (k.trans (DFunLike.congr_fun q.symm _))) tr nw (.inr ⟨rfl, mi⟩)
  let : Algebra Ω' Ω := θ.toRingHom.toAlgebra
  have k (s : Ω ≃ₐ[F] Ω) (x : Ω') : θ (α s x) = s (θ x) := by
    let s' : Ω ≃ₐ[F'] Ω := { s with commutes' := fun z => show s (θ z) = θ z from b z ▸ s.commutes (f z) }
    have q := s'.restrictNormal_commutes Ω'
    exact (show s'.restrictNormal Ω' = α s from c s _ q) ▸ q x
  obtain ⟨S, hS⟩ := fg
  have le : ∀ x ∈ F, x ∈ adjoin Ω' (S : Set Ω) := fun x m => (adjoin_le_iff (F := K) (T := (adjoin Ω' (S : Set Ω)).toSubfield.toIntermediateField
    fun y => θ.commutes y ▸ (adjoin Ω' (S : Set Ω)).algebraMap_mem (algebraMap K Ω' y))).2 (subset_adjoin Ω' _) (hS.ge m)
  have tp : adjoin Ω' (S : Set Ω) = ⊤ := eq_top_iff.2 fun x _ => by
    let M : IntermediateField F Ω := (adjoin Ω' (S : Set Ω)).toSubfield.toIntermediateField fun y => le _ y.2
    show x ∈ M
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    intro s m
    rw [α.injective ((c s 1 fun y => ((mem_fixingSubgroup_iff _ _).1 m _ ((adjoin Ω' (S : Set Ω)).algebraMap_mem y)).symm).symm.trans (map_one α).symm)]
    rfl
  have : Algebra.IsAlgebraic Ω' Ω := ⟨fun x => HyperbolicCurves.rootOrder_holds 2 Ω' Ω one_lt_two ⟨S, tp⟩ x fun n => IsAlgClosed.exists_pow_nat_eq x (by positivity)⟩
  exact ⟨.ofBijective (algebraMap Ω' Ω) IsAlgClosed.algebraMap_bijective_of_isIntegral, a, k⟩
end ProPGrothendieck.Birational₂
