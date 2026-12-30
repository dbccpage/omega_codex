import Mathlib

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section

theorem e3_gl {K L L' I : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (ι : I → L) (ι' : I → L')
    (hrel : ∀ P : MvPolynomial I K, MvPolynomial.aeval ι P = 0 → MvPolynomial.aeval ι' P = 0)
    (hrel' : ∀ P : MvPolynomial I K, MvPolynomial.aeval ι' P = 0 → MvPolynomial.aeval ι P = 0)
    (htop : IntermediateField.adjoin K (Set.range ι) = ⊤) :
    ∃ θ : L →+* L', (∀ c : K, θ (algebraMap K L c) = algebraMap K L' c) ∧ ∀ i, θ (ι i) = ι' i := by
  classical
  set φ : MvPolynomial I K →+* L := (MvPolynomial.aeval ι).toRingHom with hφ
  set φ' : MvPolynomial I K →+* L' := (MvPolynomial.aeval ι').toRingHom with hφ'
  let Aq := MvPolynomial I K ⧸ RingHom.ker φ
  let g : Aq →+* L := RingHom.kerLift φ
  have hg : Function.Injective g := RingHom.kerLift_injective φ
  have hle : RingHom.ker φ ≤ RingHom.ker φ' := fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢; exact hrel a ha
  let g' : Aq →+* L' := Ideal.Quotient.lift (RingHom.ker φ) φ' hle
  have hg' : Function.Injective g' := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq, RingHom.mem_ker]
    have h1 : φ' (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hab
    exact hrel' _ h1
  haveI : IsDomain Aq := Function.Injective.isDomain g hg
  let l1 : FractionRing Aq →+* L := IsFractionRing.lift hg
  let l2 : FractionRing Aq →+* L' := IsFractionRing.lift hg'
  have hl1 : ∀ a : Aq, l1 (algebraMap Aq (FractionRing Aq) a) = g a := fun a => IsFractionRing.lift_algebraMap hg a
  have hl2 : ∀ a : Aq, l2 (algebraMap Aq (FractionRing Aq) a) = g' a := fun a => IsFractionRing.lift_algebraMap hg' a
  have hK : ∀ c : K, algebraMap K L c = l1 (algebraMap Aq (FractionRing Aq) (Ideal.Quotient.mk _ (MvPolynomial.C c))) := by
    intro c; rw [hl1]; show _ = RingHom.kerLift φ _; rw [RingHom.kerLift_mk]; simp [φ]
  have hι : ∀ i, ι i = l1 (algebraMap Aq (FractionRing Aq) (Ideal.Quotient.mk _ (MvPolynomial.X i))) := by
    intro i; rw [hl1]; show _ = RingHom.kerLift φ _; rw [RingHom.kerLift_mk]; simp [φ]
  have hsurj : Function.Surjective l1 := by
    let S : IntermediateField K L := Subfield.toIntermediateField l1.fieldRange
      (fun c => by rw [hK c]; exact RingHom.mem_fieldRange_self _ _)
    have hS : IntermediateField.adjoin K (Set.range ι) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show ι i ∈ l1.fieldRange
      rw [hι i]; exact RingHom.mem_fieldRange_self _ _
    rw [htop] at hS
    intro z
    have hz : z ∈ S := hS IntermediateField.mem_top
    exact (RingHom.mem_fieldRange).1 hz
  let e := RingEquiv.ofBijective l1 ⟨l1.injective, hsurj⟩
  refine ⟨l2.comp e.symm.toRingHom, fun c => ?_, fun i => ?_⟩
  · have h1 : e.symm (algebraMap K L c) = algebraMap Aq (FractionRing Aq) (Ideal.Quotient.mk _ (MvPolynomial.C c)) := by
      rw [RingEquiv.symm_apply_eq]; exact hK c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1, hl2]
    show Ideal.Quotient.lift (RingHom.ker φ) φ' hle _ = _; erw [Ideal.Quotient.lift_mk]; simp [φ']
  · have h1 : e.symm (ι i) = algebraMap Aq (FractionRing Aq) (Ideal.Quotient.mk _ (MvPolynomial.X i)) := by
      rw [RingEquiv.symm_apply_eq]; exact hι i
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1, hl2]
    show Ideal.Quotient.lift (RingHom.ker φ) φ' hle _ = _; erw [Ideal.Quotient.lift_mk]; simp [φ']

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
