import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical Pointwise WithZeroTopology
noncomputable section
namespace ArtinGaloisProofs.F8f_blk
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_sup gal_le)

theorem down {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') (w : RamanujanSelberg.Pl A') (P : Ideal Zb)
    (hw : P.under (𝓞 A') = w.asIdeal) : ∃ v : RamanujanSelberg.Pl A, P.under (𝓞 A) = v.asIdeal := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨w.under (𝓞 A), ?_⟩
  show _ = w.asIdeal.under (𝓞 A)
  rw [← hw, Ideal.under_under]

theorem deg1 {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (P : Ideal Zb) [P.IsMaximal] (hw : P.under (𝓞 A') = w.asIdeal) (hv : P.under (𝓞 A) = v.asIdeal)
    (hD : DecompositionGroupAt P ⊓ Gal A ≤ Gal A') (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : EOv h e) :
    e.deg = 1 ∧ (lf w).q = (lf v).q ∧ ∀ y, Valued.v (e.f y) = Valued.v y := by
  obtain ⟨hq, -, hv1⟩ := ArtinGaloisProofs.F13_zero.deg_one h P hw hv hD
  refine ⟨?_, hq, hv1 e he⟩
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : w.under (𝓞 A) = v := HeightOneSpectrum.ext (by
    show w.asIdeal.under (𝓞 A) = v.asIdeal
    rw [← hw, Ideal.under_under, hv])
  subst hu
  have hd := (CharactersWithLocalConditions.dict A A' P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
  rw [hw] at hd
  rw [(ArtinGaloisProofs.e_deg.deg_eq w e he).1, hd.1, hd.2]

theorem sq {A A' K K' : Fld} [NumberField A] [NumberField A'] [NumberField K] [NumberField K']
    (hA : A ≤ A') (hK : K ≤ K') (hl : A ≤ K) (hl' : A' ≤ K') {v : RamanujanSelberg.Pl A} {v' : RamanujanSelberg.Pl A'} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'}
    {eA : LocalCorrespondence.Ext (lf v) (lf v')} {eK : LocalCorrespondence.Ext (lf w) (lf w')} {e : LocalCorrespondence.Ext (lf v) (lf w)} {e' : LocalCorrespondence.Ext (lf v') (lf w')}
    (h1 : EOv hA eA) (h2 : EOv hK eK) (h3 : EOv hl e) (h4 : EOv hl' e') (z : (lf v).K) :
    e'.f (eA.f z) = eK.f (e.f z) := by
  refine congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun z => e'.f (eA.f z)) (g := fun z => eK.f (e.f z))
    (e'.cont.comp eA.cont) (eK.cont.comp e.cont) fun a => ?_) z
  show e'.f (eA.f (algebraMap A _ a)) = eK.f (e.f (algebraMap A _ a))
  rw [h1 a, h4, h3 a, h2]
  rfl

theorem liesOver_iff_of_decomposition_le {E F F' K K' : Fld} [NumberField F] [NumberField F'] [NumberField K] [NumberField K']
    [NumberField ↥(E ⊔ F)] [NumberField ↥(E ⊔ F')]
    (hF : F ≤ F') (_hK : K ≤ K') (hl : E ⊔ F ≤ K) (hl' : E ⊔ F' ≤ K')
    {q' : RamanujanSelberg.Pl F'} {qt : RamanujanSelberg.Pl ↥(E ⊔ F)} {qt' : RamanujanSelberg.Pl ↥(E ⊔ F')} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'}
    (hqt : PlaceLiesAbove qt' qt) (hqt' : PlaceLiesAbove qt' q') (P : Ideal Zb) [P.IsMaximal] (hw : P.under (𝓞 K) = w.asIdeal)
    (hw' : P.under (𝓞 K') = w'.asIdeal) (hq : P.under (𝓞 F') = q'.asIdeal)
    (hD : DecompositionGroupAt P ⊓ Gal F ≤ Gal K') :
    PlaceLiesAbove w' qt' ↔ PlaceLiesAbove w qt := by
  have hEF : E ⊔ F ≤ E ⊔ F' := sup_le_sup_left hF E
  constructor
  · intro ho
    exact ⟨P, ‹_›, hw, ArtinGaloisProofs.F13_zero.under_eq_of_over hEF hqt P ‹_› (ArtinGaloisProofs.F13_zero.under_eq_of_over hl' ho P ‹_› hw')⟩
  · intro ho
    have hPt := ArtinGaloisProofs.F13_zero.under_eq_of_over hl ho P ‹_› hw
    obtain ⟨Q, hQ, hQt'⟩ := ArtinGaloisProofs.F13_zero.lies_ex qt'
    haveI := hQ
    have hQt : Q.under (𝓞 ↥(E ⊔ F)) = qt.asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over hEF hqt Q hQ hQt'
    have hQq : Q.under (𝓞 F') = q'.asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over le_sup_right hqt' Q hQ hQt'
    obtain ⟨σ, hσ, eσ⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F F' P Q (hq.trans hQq.symm)
    obtain ⟨τ, hτ, eτ⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F (E ⊔ F) P Q (hPt.trans hQt.symm)
    have hs : τ⁻¹ * σ ∈ Gal K' := hD <| Subgroup.mem_inf.2 ⟨by
      show (τ⁻¹ * σ) • P = P
      rw [mul_smul, ← eσ, eτ, inv_smul_smul], mul_mem (inv_mem (gal_sup.1 hτ).2) (gal_le hF hσ)⟩
    have hτ' : τ ∈ Gal (E ⊔ F') := by
      refine gal_sup.2 ⟨(gal_sup.1 hτ).1, ?_⟩
      have := mul_mem hσ (inv_mem (gal_le (le_sup_right.trans hl') hs))
      rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    refine ⟨P, ‹_›, hw', ?_⟩
    rw [← hQt', eτ]
    exact (ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hτ' P).symm

theorem res_lift {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (hov : PlaceLiesAbove w v) (hn : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal) (y : 𝓞 A') :
    ∃ (a : 𝓞 A) (a' : 𝓞 A'), ((a' : A') : Qb) = ((a : A) : Qb) ∧ y - a' ∈ w.asIdeal ∧ (y ∉ w.asIdeal → a ∉ v.asIdeal) := by
  obtain ⟨P, hP, hw⟩ := ArtinGaloisProofs.F13_zero.lies_ex w
  have hv := ArtinGaloisProofs.F13_zero.under_eq_of_over h hov P hP hw
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : v.asIdeal = w.asIdeal.comap (algebraMap (𝓞 A) (𝓞 A')) := by
    show _ = w.asIdeal.under (𝓞 A)
    rw [← hw, Ideal.under_under, hv]
  let φ := Ideal.quotientMap w.asIdeal (algebraMap (𝓞 A) (𝓞 A')) hu.le
  have hi : Function.Injective φ := Ideal.quotientMap_injective' hu.ge
  haveI : Finite (𝓞 A' ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply] at hn
  obtain ⟨c, hc⟩ := (hi.bijective_of_nat_card_le hn.le).2 (Ideal.Quotient.mk _ y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hm : y - algebraMap (𝓞 A) (𝓞 A') a ∈ w.asIdeal := by
    rw [Ideal.quotientMap_mk] at hc
    exact Ideal.Quotient.eq.1 hc.symm
  refine ⟨a, algebraMap (𝓞 A) (𝓞 A') a, rfl, hm, fun hy ha => hy ?_⟩
  rw [hu] at ha
  simpa using w.asIdeal.add_mem hm ha

end ArtinGaloisProofs.F8f_blk
