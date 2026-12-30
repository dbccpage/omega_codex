import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PlacesOverExtension
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam (PlaceLiesAbove Lies EOv)
open LocalCorrespondence (lf)

section
variable {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A')

theorem map_eq (y : 𝓞 A) : letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom y =
      algebraMap (𝓞 A) (𝓞 A') y := rfl

theorem placeOver_iff (w : RamanujanSelberg.Pl A') (v : RamanujanSelberg.Pl A) : letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PlaceLiesAbove w v ↔ w.asIdeal.under (𝓞 A) = v.asIdeal := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · rintro ⟨P, _, hw, hv⟩
    rw [← hw, Ideal.under_under, hv]
  · intro e
    obtain ⟨P, hP, hP'⟩ := ArtinGaloisProofs.F13_zero.lies_ex w
    exact ⟨P, hP, hP', by rw [← Ideal.under_under (B := 𝓞 A') P, hP', e]⟩

theorem ramificationIdx_inertiaDeg_eq_one {v : RamanujanSelberg.Pl A} (hD : ∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal A ≤ Gal A') {w : RamanujanSelberg.Pl A'} (hw : PlaceLiesAbove w v) :
    letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    w.asIdeal.ramificationIdx (𝓞 A) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 A) = 1 := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨P, hP, hw', hv'⟩ := hw
  have hd := (CharactersWithLocalConditions.dict A A' P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD P ⟨hP, hv'⟩)
  rw [hw'] at hd
  exact hd

theorem card_places_over₂ {v : RamanujanSelberg.Pl A} (hD : ∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal A ≤ Gal A') :
    letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    Nat.card {w : RamanujanSelberg.Pl A' // PlaceLiesAbove w v} = Module.finrank A A' := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := v.isMaximal
  rw [← Ideal.sum_ramification_inertia (R := 𝓞 A) (S := 𝓞 A') (K := A) (L := A') (p := v.asIdeal) v.ne_bot]
  have e : {w : RamanujanSelberg.Pl A' // PlaceLiesAbove w v} ≃ ↥(IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 A')) :=
    { toFun := fun w => ⟨w.1.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 A')).2
        ⟨w.1.isPrime, ⟨((placeOver_iff h w.1 v).1 w.2).symm⟩⟩⟩
      invFun := fun P => by
        have hP' := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 A')).1 P.2
        exact ⟨⟨P.1, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, (placeOver_iff h _ v).2 hP'.2.over.symm⟩
      left_inv := fun w => Subtype.ext (HeightOneSpectrum.ext rfl)
      right_inv := fun P => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP' := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 A')).1 hP
  let w : RamanujanSelberg.Pl A' := ⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩
  have hw : PlaceLiesAbove w v := (placeOver_iff h w v).2 hP'.2.over.symm
  have h1 := ramificationIdx_inertiaDeg_eq_one h hD hw
  haveI := hP'.2
  have := w.isMaximal
  show 1 = Ideal.ramificationIdx' v.asIdeal w.asIdeal * Ideal.inertiaDeg' v.asIdeal w.asIdeal
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
    Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal]
  rw [h1.1, h1.2]

include h in
theorem norm_eq {v : RamanujanSelberg.Pl A} (hD : ∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal A ≤ Gal A') {w : RamanujanSelberg.Pl A'} (hw : PlaceLiesAbove w v) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal := by
  obtain ⟨P, hP, hw', hv'⟩ := hw
  haveI := hP
  exact (ArtinGaloisProofs.F13_zero.deg_one h P hw' hv' (hD P ⟨hP, hv'⟩)).1

theorem res_surj {v : RamanujanSelberg.Pl A} (hD : ∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal A ≤ Gal A') {w : RamanujanSelberg.Pl A'} (hw : PlaceLiesAbove w v)
    (y' : 𝓞 A') : ∃ y : 𝓞 A, y' - NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom y ∈
      w.asIdeal := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hn := norm_eq h hD hw
  have hu : w.asIdeal.under (𝓞 A) = v.asIdeal := (placeOver_iff h w v).1 hw
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  let φ : 𝓞 A ⧸ v.asIdeal →+* 𝓞 A' ⧸ w.asIdeal :=
    Ideal.quotientMap w.asIdeal (algebraMap (𝓞 A) (𝓞 A')) (by rw [← hu])
  have hinj : Function.Injective φ := RingHom.injective φ
  have hcw : Nat.card (𝓞 A' ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hcv : Nat.card (𝓞 A ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 A' ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by
    rw [hcw]; exact fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  have hsurj := (hinj.bijective_of_nat_card_le (by rw [hcw, hcv, hn])).2
  obtain ⟨z, hz⟩ := hsurj (Ideal.Quotient.mk _ y')
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [map_eq h]
  have e := hz
  rw [Ideal.quotientMap_mk] at e
  exact Ideal.Quotient.eq.1 e.symm

theorem val_ext {v : RamanujanSelberg.Pl A} (hD : ∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal A ≤ Gal A') {w : RamanujanSelberg.Pl A'} (hw : PlaceLiesAbove w v)
    (u : v.adicCompletion A) : ∃ u' : w.adicCompletion A', Valued.v u' = Valued.v u ∧
      ∀ e : LocalCorrespondence.Ext (lf v) (lf w), EOv h e → e.f u = u' := by
  obtain ⟨P, hP, hw', hv'⟩ := hw
  haveI := hP
  obtain ⟨_, ⟨e₀, he₀⟩, hval⟩ := ArtinGaloisProofs.F13_zero.deg_one h P hw' hv' (hD P ⟨hP, hv'⟩)
  refine ⟨e₀.f u, hval e₀ he₀ u, fun e he => ?_⟩
  exact congrFun (ArtinGaloisProofs.e_deg.eq_on (f := e.f) (g := e₀.f) e.cont e₀.cont fun a => (he a).trans (he₀ a).symm) u
end
end ArtinGaloisProofs.PlacesOverExtension
