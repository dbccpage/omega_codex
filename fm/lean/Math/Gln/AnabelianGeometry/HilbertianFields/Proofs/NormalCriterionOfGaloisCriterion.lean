import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField

theorem normal_criterion_of_galois_criterion : HilbertianFields.NormalCriterionOfGaloisCriterion := by
  classical
  intro crt pin iff K E _ _ _ _ M S hK hS h
  obtain ⟨q, _⟩ := ExpChar.exists K
  have : ExpChar E q := expChar_of_injective_algebraMap (algebraMap K E).injective q
  have : ExpChar (separableClosure K E) q := expChar_of_injective_algebraMap (algebraMap K _).injective q
  choose n π hπ using (isPurelyInseparable_iff_pow_mem (separableClosure K E) (E := E) q).1 inferInstance
  have fx : ∀ (c : Gal(E/K)) (y : E), c (algebraMap _ E (π y)) = algebraMap _ E (π y) → c y = y := by
    intro c y e
    rw [hπ, map_pow, ← sub_eq_zero, ← sub_pow_expChar_pow] at e
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (expChar_pos E q).ne') |>.1 e)
  have inj := (algebraMap (separableClosure K E) E).injective
  have mem : ∀ y ∈ M, π y ∈ M.comap (separableClosure K E).val := fun y hy => by
    show algebraMap _ E (π y) ∈ M
    rw [hπ]
    exact pow_mem hy _
  have n1 : RootlessHilbertian (M.comap (separableClosure K E).val) := by
    refine crt K (separableClosure K E) _ (S.image π) ((iff K).1 hK) (fun y hy => ?_) fun d => ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact mem z (hS z hz)
    · obtain ⟨L, hL⟩ := h d
      refine ⟨L.image π, fun x hx hd a ha hc => inj ?_⟩
      rw [← AlgEquiv.liftNormal_commutes a E]
      refine hL (algebraMap _ E x) hx (by rwa [minpoly.algebraMap_eq inj]) (a.liftNormal E)
        (fun y hy => fx _ y ?_) fun c ⟨y, hy, ne⟩ => ?_
      · rw [AlgEquiv.liftNormal_commutes, ha _ (Finset.mem_image_of_mem π hy)]
      · rw [← AlgEquiv.restrictNormal_commutes c (separableClosure K E), AlgEquiv.liftNormal_commutes,
          hc _ ⟨π y, Finset.mem_image_of_mem π hy, fun e => ne (fx c y ?_)⟩]
        rw [← AlgEquiv.restrictNormal_commutes c (separableClosure K E), e]
  let f : M.comap (separableClosure K E).val →+* M :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI := f.toAlgebra
  have : ExpChar (M.comap (separableClosure K E).val) q :=
    expChar_of_injective_algebraMap (algebraMap K _).injective q
  have : IsPurelyInseparable (M.comap (separableClosure K E).val) M :=
    (isPurelyInseparable_iff_pow_mem _ q).2 fun y => ⟨n y, ⟨π y, mem y y.2⟩, Subtype.ext (hπ y)⟩
  exact (iff M).2 (pin _ M n1)

end HilbertianFields.HilbertianProofs
