import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.BivariatePolynomial
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.CosetFixedPoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.StabiliserPolynomial

noncomputable section

namespace PadicSections
namespace G

open Polynomial HE RationalFunctionEmbedding

theorem eval_transport_map_subtype_eq_phi {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    (e1 : D.Om → HE.RatFuncZModClosure p) (kL : Subfield D.Om) (e : kL →+* HE.RatFuncZModClosure p) (hee : ∀ c, e c = e1 c)
    (f : Polynomial kL) :
    (HE.cMapE1 p D e1 (f.map kL.subtype)).eval (HE.cX p) = phi e f := by
  have : HE.cMapE1 p D e1 (f.map kL.subtype) = f.map e := by
    unfold HE.cMapE1
    rw [support_map_of_injective _ kL.subtype.injective]
    conv_rhs => rw [← sum_support_monomial_coeff (f.map e), support_map_of_injective _ e.injective]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_map, coeff_map, hee]
    rfl
  rw [this, eval_map]
  rfl

theorem bivariate_map_eq_map_phi {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    (e1 : D.Om → HE.RatFuncZModClosure p) (kL : Subfield D.Om) (e : kL →+* HE.RatFuncZModClosure p) (hee : ∀ c, e c = e1 c)
    (he : ∀ c, e c ∈ LineArithmeticStep.kA p) (Q : Polynomial (Polynomial kL)) :
    bivariateTransport e1 (Q.map (mapRingHom kL.subtype)) = Q.map (phi e) := by
  have hinj : Function.Injective (mapRingHom kL.subtype) := map_injective _ kL.subtype.injective
  unfold bivariateTransport
  rw [support_map_of_injective _ hinj]
  conv_rhs => rw [← sum_support_monomial_coeff (Q.map (phi e)), support_map_of_injective _ (phi_inj e he)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_map, coeff_map, coe_mapRingHom, eval_transport_map_subtype_eq_phi D e1 kL e hee]

theorem c3Bridge_holds : PadicSections.G.C3Bridge := by
  classical
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hmm M _ hMo H
  have hp0 : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  haveI : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Fact.out hp0)
  let kL : Subfield D.Om := HE.LevelCompositumField l D m' b ⊓ LevelConstantsFiniteness.constantsSubfield p D
  have hkL : ∀ c : kL, (c : D.Om) ∈ HE.algebraicConstants p D := fun c => (Subfield.mem_inf.1 c.2).2
  have hkL' : ∀ c : kL, (c : D.Om) ∈ HE.LevelConstants p l D m' b := fun c =>
    ⟨(Subfield.mem_inf.1 c.2).1, (Subfield.mem_inf.1 c.2).2⟩
  have h0 : e1 0 = 0 := by
    have h := (he1.2.2.2 0 (hkL 0) 0 (hkL 0)).1
    rw [add_zero] at h
    exact (left_eq_add.mp h).symm ▸ rfl
  let e : kL →+* HE.RatFuncZModClosure p :=
    { toFun := fun c => e1 c
      map_one' := he1.2.2.1
      map_mul' := fun a b => (he1.2.2.2 a (hkL a) b (hkL b)).2
      map_zero' := h0
      map_add' := fun a b => (he1.2.2.2 a (hkL a) b (hkL b)).1 }
  have hee : ∀ c, e c = e1 c := fun _ => rfl
  have he : ∀ c, e c ∈ LineArithmeticStep.kA p := fun c => he1.2.1 (hkL c)
  have hG : ∀ σ : HE.RatFuncZModGaloisGroup p, σ ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b ↔ ∀ c, σ (e c) = e c := by
    intro σ
    constructor
    · intro hσ c
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
        (IntermediateField.subset_adjoin _ _ ⟨c, hkL' c, rfl⟩)
    · intro h
      refine LevelConstantsFiniteness.mem_constantFixer_of_forall_fixed p D e1 _ σ fun z hz => ?_
      exact h ⟨z, Subfield.mem_inf.2 ⟨hz.1, hz.2⟩⟩
  let C : Subgroup (HE.LevelConstantsFixingSubgroup p l D e1 m' b) := H.comap (QuotientGroup.mk' M)
  have hMC : M ≤ C := by
    intro x hx
    show QuotientGroup.mk' M x ∈ H
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact H.one_mem
  obtain ⟨Q, β, hQm, hQs, hQst, hQr⟩ := RootStabilizer.stab e he _ hG C M hMo hMC
  have hcb := bivariate_map_eq_map_phi D e1 kL e hee he Q
  refine ⟨Q.map (mapRingHom kL.subtype), hQm.map _, ?_, by rw [hcb]; exact hQs, ?_⟩
  · intro n i
    rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hkL' _
  · intro x
    rw [hcb]
    exact ncard_fixed_roots_eq_card_fixedBy (G := HE.LevelConstantsFixingSubgroup p l D e1 m' b) (fun σ a => (σ : HE.RatFuncZModGaloisGroup p) a) (fun _ => rfl) (fun _ _ _ => rfl) β C
      hQst {α | (Q.map (phi e)).eval α = 0} hQr M H (fun _ => Iff.rfl) x

end G
end PadicSections
