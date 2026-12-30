import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u v w w'

namespace PadicSections
namespace B
namespace UnivA

section Rank

variable {K : Type u} {K' : Type v} [Field K] [Field K'] {M : Type w} {M' : Type w'}
  [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K' M']

theorem finrank_semi (eK : K ≃+* K') (j : M ≃+ M') (hc : ∀ (r : K) (m : M), j (r • m) = eK r • j m) :
    Module.finrank K M = Module.finrank K' M' := by
  have e := congrArg Cardinal.toNat (lift_rank_eq_of_equiv_equiv (eK : K → K') j eK.bijective hc)
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at e
  exact e

theorem finite_semi (eK : K ≃+* K') (j : M ≃+ M') (hc : ∀ (r : K) (m : M), j (r • m) = eK r • j m)
    [Module.Finite K M] : Module.Finite K' M' := by
  have e := lift_rank_eq_of_equiv_equiv (eK : K → K') j eK.bijective hc
  have h1 : Module.rank K M < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.2 inferInstance
  have h2 : Cardinal.lift.{w} (Module.rank K' M') < Cardinal.aleph0 := by
    rw [← e]; exact Cardinal.lift_lt_aleph0.2 h1
  exact Module.rank_lt_aleph0_iff.1 (Cardinal.lift_lt_aleph0.1 h2)

end Rank

variable {K F : Type u} {K' F' : Type v} [Field K] [Field F] [Algebra K F]
  [Field K'] [Field F'] [Algebra K' F']

theorem ringEquiv_symm_algebraMap (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) (c : K') :
    eF.symm (algebraMap K' F' c) = algebraMap K F (eK.symm c) := by
  apply eF.injective
  rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]

theorem algebraMap_comp_ringEquiv_eq (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) :
    RingHom.comp (algebraMap K' F') (eK : K →+* K') =
      RingHom.comp (eF : F →+* F') (algebraMap K F) :=
  RingHom.ext fun c => (h c).symm

theorem ringEquiv_map_smul_of_algebraMap_comm (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) (c : K) (x : F) :
    eF (c • x) = eK c • eF x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, h]

theorem mem_adjoin_map (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) (S : Set F) {y : F}
    (hy : y ∈ IntermediateField.adjoin K S) :
    eF y ∈ IntermediateField.adjoin K' (eF '' S) := by
  let T : IntermediateField K F :=
    ((IntermediateField.adjoin K' (eF '' S)).toSubfield.comap (eF : F →+* F')).toIntermediateField
      (fun c => by
        show eF (algebraMap K F c) ∈ IntermediateField.adjoin K' (eF '' S)
        rw [h]
        exact (IntermediateField.adjoin K' (eF '' S)).algebraMap_mem (eK c))
  have hle : IntermediateField.adjoin K S ≤ T :=
    IntermediateField.adjoin_le_iff.2 (fun s hs =>
      show eF s ∈ IntermediateField.adjoin K' (eF '' S) from
        IntermediateField.subset_adjoin K' _ ⟨s, hs, rfl⟩)
  exact hle hy

theorem isFunField_transfer (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) (hF : IsFunField K F) :
    IsFunField K' F' := by
  classical
  obtain ⟨⟨S, hS⟩, ⟨x, hx, halg⟩, hcl⟩ := hF
  have hc := algebraMap_comp_ringEquiv_eq eK eF h
  refine ⟨⟨S.image eF, ?_⟩, ⟨eF x, ?_, ?_⟩, ?_⟩
  · rw [Finset.coe_image]
    refine eq_top_iff.2 (fun z _ => ?_)
    obtain ⟨y, rfl⟩ := eF.surjective z
    have hy : y ∈ IntermediateField.adjoin K (S : Set F) := by
      rw [hS]; exact IntermediateField.mem_top
    exact mem_adjoin_map eK eF h _ hy
  · exact (transcendental_ringHom_iff_of_comp_eq eK eF eF.injective hc).2 hx
  · have hmem : ∀ a : IntermediateField.adjoin K ({x} : Set F),
        eF a ∈ IntermediateField.adjoin K' ({eF x} : Set F') := by
      intro a
      have := mem_adjoin_map eK eF h ({x} : Set F) a.2
      rwa [Set.image_singleton] at this
    let f : IntermediateField.adjoin K ({x} : Set F) →+*
        IntermediateField.adjoin K' ({eF x} : Set F') :=
      { toFun := fun a => ⟨eF a, hmem a⟩
        map_one' := Subtype.ext (map_one eF)
        map_mul' := fun a b => Subtype.ext (map_mul eF (a : F) (b : F))
        map_zero' := Subtype.ext (map_zero eF)
        map_add' := fun a b => Subtype.ext (map_add eF (a : F) (b : F)) }
    have hf : Function.Injective f := fun a b hab =>
      Subtype.ext (eF.injective (congrArg Subtype.val hab))
    exact Algebra.IsAlgebraic.ringHom_of_comp_eq f eF hf eF.surjective (RingHom.ext fun a => rfl)
  · intro a ha
    obtain ⟨b, rfl⟩ := eF.surjective a
    have hb : IsAlgebraic K b := (isAlgebraic_ringHom_iff_of_comp_eq eK eF eF.injective hc).1 ha
    obtain ⟨c, hc'⟩ := hcl b hb
    exact ⟨eK c, by rw [← h, hc']⟩

end UnivA
end B
end PadicSections
