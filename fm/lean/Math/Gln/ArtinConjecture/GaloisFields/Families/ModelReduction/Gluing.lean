import Gln.ArtinConjecture.GaloisFields.Families.ModelReduction.Defs
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NaturalFiniteModelGluing
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem phm_rangeRestrict {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (I : ℕ → Ideal (chS f).range) (m : ℕ) (y : LevelWeightDiamondAlgebra D c n) :
    toLevelQuotient f I m ((chS f).rangeRestrict y) = Ideal.Quotient.mk (aI f I m) y := by
  unfold toLevelQuotient
  rw [RingHom.comp_apply]
  apply (levelQuotientEquiv f I m).injective
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  simp only [levelQuotientEquiv]
  exact (Ideal.quotientMap_mk (f := (chS f).rangeRestrict) (H := le_rfl) (x := y)).symm

set_option maxHeartbeats 800000 in
theorem glue : NaturalFiniteModel → FiniteModelOperators → NaturalFiniteModelFibres := by
  intro _ hO
  unfold NaturalFiniteModelFibres
  intro h1 h2 h3 h4 B D c W0 C hN hS hC n χ f φ hμ hm hL hcu hsp hEv hn1 hu I hI hfin hcpl hop πU hπ
  obtain ⟨c1, hc1⟩ := hO h1 h2 h3 h4 B D c W0 C hN hS hC n χ f φ hμ hm hL hcu hsp hEv hn1 hu I hI hfin hcpl hop πU hπ
  refine ⟨c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, exists_place_above₆, hQ⟩ := hc1 cc hcc o
  refine ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, ?_, hQ⟩
  intro m ψT ψU ψP ψM hpsi
  exact exists_place_above₆ (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (toLevelQuotient f I m)
    (fun o => by rw [phm_rangeRestrict]; rfl)
    (fun u => inverseNebentypus D c n (aI f I m) u)
    (fun u => by
      apply Units.ext
      simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [phm_rangeRestrict]; rfl)
    (positiveMonoidAction D c W0 n (aI f I m))
    (fun x => by unfold positiveMonoidAction; rw [phm_rangeRestrict]; rfl)
    ψT ψU ψP ψM hpsi
end ArtinGaloisProofs.NaturalFiniteModelGluing
