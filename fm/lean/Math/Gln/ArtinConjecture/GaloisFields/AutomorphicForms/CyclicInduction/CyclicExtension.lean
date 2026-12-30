import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CocycleCyclicExtension
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGaloisProofs.DescendedBaseChange (gal_sup gal_anti cc_one cc_pow mem_gal F_le_kF stab_of)
variable {B : Base} {D : Datum B} (A : F0 D) {K : Fld}

theorem cc_add (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {a b : AbsGaloisRat} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    A.cc (a * b) = A.cc a + A.cc b := by
  rw [A.cocyc a (gal_anti hF ha) b (gal_anti hF hb), hw a ha, Int.cast_one, one_mul]

def cH (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) : Gal K →* Multiplicative (ZMod B.p) where
  toFun x := Multiplicative.ofAdd (A.cc x)
  map_one' := by simp [cc_one A]
  map_mul' x y := by rw [Subgroup.coe_mul, cc_add A hF hw x.2 y.2, ofAdd_add]

theorem mem_sup (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {g : AbsGaloisRat} :
    g ∈ Gal (K ⊔ A.Mt) ↔ g ∈ Gal K ∧ A.cc g = 0 := by
  rw [gal_sup, A.hMt]
  exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, gal_anti hF h.1, h.2, hw g h.1⟩⟩

theorem cH_eq_one_iff_mem_gal (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) (x : Gal K) :
    cH A hF hw x = 1 ↔ x.1 ∈ Gal (K ⊔ A.Mt) := by
  rw [mem_sup A hF hw]
  show Multiplicative.ofAdd (A.cc x) = 1 ↔ _
  rw [ofAdd_eq_one]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

theorem relIndex_p (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {σ : AbsGaloisRat} (hσ : σ ∈ Gal K) (hc : A.cc σ = 1) :
    (Gal (K ⊔ A.Mt)).relIndex (Gal K) = B.p := by
  have e : (Gal (K ⊔ A.Mt)).subgroupOf (Gal K) = (cH A hF hw).ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, cH_eq_one_iff_mem_gal]
  unfold Subgroup.relIndex
  rw [e, Subgroup.index_ker]
  have h : (cH A hF hw).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    refine ⟨⟨σ ^ (Multiplicative.toAdd y).val, pow_mem hσ _⟩, ?_⟩
    change Multiplicative.ofAdd (A.cc (σ ^ (Multiplicative.toAdd y).val)) = y
    rw [(cc_pow A (gal_anti hF hσ) (hw σ hσ) _).1, hc, mul_one, ZMod.natCast_zmod_val]
    rfl
  rw [h, Subgroup.card_top]
  change Nat.card (ZMod B.p) = B.p
  rw [Nat.card_zmod]

theorem cycExt [NumberField K] (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {σ : AbsGaloisRat} (hσ : σ ∈ Gal K)
    (hc : A.cc σ = 1) : ArtinGalois.Data.CycExt B.p K (K ⊔ A.Mt) := by
  have := A.finiteDimensional_Mt
  have : FiniteDimensional ℚ ↥(K ⊔ A.Mt : Fld) := IntermediateField.finiteDimensional_sup _ _
  refine ⟨le_sup_left, inferInstance, ?_, fun g hg x hx => ?_, σ, hσ, fun g hg => ⟨(A.cc g).val, fun x hx => ?_⟩⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
    change (Gal (K ⊔ A.Mt)).index = B.p * (Gal K).index
    rw [← Subgroup.relIndex_mul_index (gal_anti le_sup_left), relIndex_p A hF hw hσ hc]
  · refine stab_of (Gal (K ⊔ A.Mt)) rfl (InfiniteGalois.fixedField_fixingSubgroup _) (fun h hh => ?_) x hx
    obtain ⟨hK, h0⟩ := (mem_sup A hF hw).1 hh
    refine (mem_sup A hF hw).2 ⟨mul_mem (mul_mem (inv_mem hg) hK) hg, ?_⟩
    have e := cc_add A hF hw (inv_mem hg) hg
    rw [inv_mul_cancel, cc_one A] at e
    rw [cc_add A hF hw (mul_mem (inv_mem hg) hK) hg, cc_add A hF hw (inv_mem hg) hK, h0, add_zero]
    exact e.symm
  · have hs : σ ^ (A.cc g).val ∈ Gal K := pow_mem hσ _
    have e := cc_add A hF hw (inv_mem hs) hs
    rw [inv_mul_cancel, cc_one A, (cc_pow A (gal_anti hF hσ) (hw σ hσ) _).1, hc, mul_one, ZMod.natCast_zmod_val] at e
    have hm : (σ ^ (A.cc g).val)⁻¹ * g ∈ Gal (K ⊔ A.Mt) :=
      (mem_sup A hF hw).2 ⟨mul_mem (inv_mem hs) hg, by rw [cc_add A hF hw (inv_mem hs) hg]; exact e.symm⟩
    have h := mem_gal.1 hm x hx
    rw [AlgEquiv.mul_apply] at h
    have h2 := congrArg (σ ^ (A.cc g).val) h
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2

theorem isTotallyComplex_of_le₈ (X : Fld) [NumberField X] (h : B.E ≤ X) : IsTotallyComplex X := by
  let _ : Algebra B.E X := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E X

theorem kF_sup_M_le_sup_Mt (h : D.kF ≤ K) : D.kF ⊔ A.M ≤ K ⊔ A.Mt :=
  sup_le_sup h (ArtinGaloisProofs.InertiaFiniteIndex.field_le_extendedField A)

end ArtinGaloisProofs.CocycleCyclicExtension

open ArtinGalois.Fam in
open DworkFamily.St (Gal) in
theorem ArtinGalois.Fam.CuspidalInduction.pFld_holds : ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP := by
  intro B D A K _ hK hw
  obtain ⟨hkF, σ, hσ, hc, -⟩ := hK.1
  have hF : D.F ≤ K := ArtinGaloisProofs.DescendedBaseChange.F_le_kF.trans hkF
  have hE : B.E ≤ K := le_trans (by unfold Datum.kF; exact le_sup_left) hkF
  have := A.finiteDimensional_Mt
  refine ⟨ArtinGaloisProofs.CocycleCyclicExtension.isTotallyComplex_of_le₈ K hE, IntermediateField.finiteDimensional_sup _ _,
    fun [_] => ArtinGaloisProofs.CocycleCyclicExtension.isTotallyComplex_of_le₈ _ (hE.trans le_sup_left), le_sup_left, ArtinGaloisProofs.CocycleCyclicExtension.kF_sup_M_le_sup_Mt A hkF,
    ArtinGaloisProofs.CocycleCyclicExtension.cycExt A hF hw hσ hc,
    ⟨σ, hσ, fun h => ?_, ArtinGaloisProofs.DescendedBaseChange.gal_anti hkF hσ, hw σ hσ, by rw [hc]; exact one_ne_zero⟩,
    (((Circle.toUnits : Circle →* ℂˣ).comp (ZMod.toCircle : AddChar (ZMod B.p) Circle).toMonoidHom).comp
      (ArtinGaloisProofs.CocycleCyclicExtension.cH A hF hw)), fun g => ?_⟩
  · have := ((ArtinGaloisProofs.CocycleCyclicExtension.mem_sup A hF hw).1 h).2
    exact one_ne_zero (hc.symm.trans this)
  · have inj : Function.Injective ((Circle.toUnits : Circle →* ℂˣ).comp
        (ZMod.toCircle : AddChar (ZMod B.p) Circle).toMonoidHom) := fun a b hab => by
      refine Multiplicative.toAdd.injective (ZMod.injective_toCircle (Subtype.ext ?_))
      exact congrArg Units.val hab
    rw [MonoidHom.comp_apply, map_eq_one_iff _ inj]
    exact ArtinGaloisProofs.CocycleCyclicExtension.cH_eq_one_iff_mem_gal A hF hw g
