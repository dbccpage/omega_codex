import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.SmallPrimes
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisReciprocityTransfer
open ArtinGalois.Fam ArtinGalois.Fam.GaloisReciprocityTransfer
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

structure CompositeFieldPlaceFacts {B : Base} {D : Datum B} (A : F0 D) : Prop where
  cGv : ∀ x ∈ A.Gv, A.c0 x ∈ A.Gv
  cGv' : ∀ x ∈ A.Gv, A.c0⁻¹ x ∈ A.Gv
  cc : A.c0 * A.c0 = 1
  cF : ∀ x ∈ D.F, A.c0 x = x
  ck : ∀ x ∈ compositeField A, A.c0 x ∈ compositeField A
  ck' : ∀ x ∈ compositeField A, A.c0⁻¹ x ∈ compositeField A
  sep : ∀ P P' : Ideal Zb, LieOverSamePlace A.Gv P A.Pv → LieOverSamePlace A.Gv P' (A.c0 • A.Pv) →
    P.under (𝓞 (compositeField A)) ≠ P'.under (𝓞 (compositeField A))
  Gvk : A.Gv ≤ compositeField A
  FieldLe₂ : D.F ≤ compositeField A
  sp : ∀ P : Ideal Zb, P.IsMaximal → LieOverSamePlace A.Gv P A.Pv → ArtinGalois.Data.Over B.p P

section sets
variable {B : Base} {D : Datum B} {A : F0 D} (X : CompositeFieldPlaceFacts A) {v0 : RamanujanSelberg.Pl D.F}
include X

theorem cGal : A.c0 ∈ Gal D.F := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => X.cF x hx

theorem mem_S0 {w : RamanujanSelberg.Pl (compositeField A)} (h : w ∈ S0 A v0) {Q : Ideal Zb} (hQ : Q.under (𝓞 (compositeField A)) = w.asIdeal) :
    LieOverSamePlace A.Gv Q A.Pv ∧ Q.under (𝓞 D.F) = v0.asIdeal := by
  obtain ⟨P, ⟨-, hs, hv⟩, hw⟩ := h
  have e : LieOverSamePlace (compositeField A) Q P := hQ.trans hw.symm
  exact ⟨(under_mono' X.Gvk e).trans hs, (under_mono' X.FieldLe₂ e).trans hv⟩

theorem mem_S1 {w : RamanujanSelberg.Pl (compositeField A)} (h : w ∈ S1 A v0) {Q : Ideal Zb} (hQ : Q.under (𝓞 (compositeField A)) = w.asIdeal) :
    LieOverSamePlace A.Gv Q (A.c0 • A.Pv) ∧ Q.under (𝓞 D.F) = v0.asIdeal := by
  obtain ⟨P, ⟨-, hs, hv⟩, hw⟩ := h
  have e : LieOverSamePlace (compositeField A) Q (A.c0 • P) := hQ.trans hw.symm
  refine ⟨(under_mono' X.Gvk e).trans (samePl_smul _ _ X.cGv X.cGv' hs), ?_⟩
  exact ((under_mono' X.FieldLe₂ e).trans (smul_same' (cGal X) P)).trans hv

theorem disj {w : RamanujanSelberg.Pl (compositeField A)} (h0 : w ∈ S0 A v0) (h1 : w ∈ S1 A v0) : False := by
  obtain ⟨P, ⟨-, hs, -⟩, hw⟩ := h0
  obtain ⟨P', ⟨-, hs', -⟩, hw'⟩ := h1
  exact X.sep P (A.c0 • P') hs (samePl_smul _ _ X.cGv X.cGv' hs') (hw.trans hw'.symm)

theorem not_S {w : RamanujanSelberg.Pl (compositeField A)} {Q : Ideal Zb} (hQ : Q.under (𝓞 (compositeField A)) = w.asIdeal)
    (h1 : ¬ LieOverSamePlace A.Gv Q A.Pv) (h2 : ¬ LieOverSamePlace A.Gv Q (A.c0 • A.Pv)) : w ∉ S0 A v0 ∪ S1 A v0 := by
  rintro (h | h)
  · exact h1 (mem_S0 X h hQ).1
  · exact h2 (mem_S1 X h hQ).1

theorem notMem_union_of_under_ne {w : RamanujanSelberg.Pl (compositeField A)} {Q : Ideal Zb} (hQ : Q.under (𝓞 (compositeField A)) = w.asIdeal) {v : RamanujanSelberg.Pl D.F}
    (hv : Q.under (𝓞 D.F) = v.asIdeal) (hne : v ≠ v0) : w ∉ S0 A v0 ∪ S1 A v0 := by
  rintro (h | h)
  · exact hne (HeightOneSpectrum.ext (hv.symm.trans (mem_S0 X h hQ).2))
  · exact hne (HeightOneSpectrum.ext (hv.symm.trans (mem_S1 X h hQ).2))

theorem p_mem [NumberField (compositeField A)] {w : RamanujanSelberg.Pl (compositeField A)} (h : w ∈ S0 A v0 ∪ S1 A v0) : (B.p : 𝓞 (compositeField A)) ∈ w.asIdeal := by
  rcases h with ⟨P, ⟨hP, hs, -⟩, hw⟩ | ⟨P, ⟨hP, hs, -⟩, hw⟩
  · rw [← hw, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact (X.sp P hP hs).2
  · rw [← hw, Ideal.under_def, Ideal.mem_comap, map_natCast, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      show (A.c0⁻¹ • (B.p : Zb)) = B.p from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb A.c0⁻¹) B.p]
    exact (X.sp P hP hs).2

theorem fin [NumberField (compositeField A)] : (S0 A v0 ∪ S1 A v0).Finite := by
  have h0 : (B.p : 𝓞 (compositeField A)) ≠ 0 := Nat.cast_ne_zero.2 B.fp.out.ne_zero
  refine (Ideal.finite_factors (I := Ideal.span {(B.p : 𝓞 (compositeField A))}) ?_).subset fun w hw => ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact h0
  · show w.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact p_mem X hw
end sets

end ArtinGaloisProofs.GaloisReciprocityTransfer
