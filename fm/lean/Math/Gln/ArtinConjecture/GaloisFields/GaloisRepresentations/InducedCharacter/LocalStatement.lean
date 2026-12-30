import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Semisimplicity
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
open LocalCorrespondence (lf)

theorem sph_of_unr {B : Base} {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}
    (h : ∀ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∉ w.asIdeal → ArtinGalois.Aut.Unr w φ) : ArtinGalois.Aut.Sph φ := by
  have : Infinite (RamanujanSelberg.Pl K) := ArtinGaloisProofs.e_e51.infinite_places₄ K
  obtain ⟨w, hw⟩ := (ArtinGaloisProofs.DescentMatchAlmostAll.off_p B K).exists
  exact (h w hw).1

theorem finOrd_comp {G H : Type} [Group G] [CommGroup H] {η : G →* H} (hη : IsOfFinOrder η) {X : Type} [Group X]
    (j : X →* G) : IsOfFinOrder (η.comp j) := by
  obtain ⟨m, hm, h⟩ := hη.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  ext x
  have := congrArg (fun f : G →* H => f (j x)) h
  simpa [MonoidHom.pow_apply] using this

theorem wt_inv [CanP] (hWeightRingProperties : WeightRingProperties) (h0 : AxisWeightMapUnique) (hform : DescentsToralLevelZero) {B : Base} {D : Datum B} (A : F0 D)
    {η : A.Wax →* (Ql B.p)ˣ} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hOK : D.SatisfiesStandingConditions) (hS : D.S0p) (hη : IsOfFinOrder η)
    (hD : A.IsDescE η D.K φ) : HasWt (basic D) φ ∧ IsInv φ := by
  have hAri := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hη
  have hm := ArtinGaloisProofs.DescentMatchAlmostAll.mid A
  obtain ⟨-, -, -, -, hInv, hForm⟩ := hform B D A η hAri hOK hS D.K hm φ hD
  refine ⟨?_, hInv A.gal⟩
  obtain ⟨⟨j, hj, -⟩, -⟩ := h0 B D A
  let c : Coef B := ⟨⊥, inferInstance⟩
  obtain ⟨χ, hμ, -, hm0, -⟩ := (hWeightRingProperties B (D.noR D.K hm.1.1) c).2.2.2.1 (η.comp j) 1 (finOrd_comp hη j)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by rw [pow_one]⟩)
  have hw := (hForm j χ hj hμ).2.2.1
  have he : lamOf χ = basic (D.noR D.K hm.1.1) := by
    unfold lamOf
    congr 1
    funext τ i
    simp [hm0 τ]
    rfl
  rw [he] at hw
  exact hw

end ArtinGaloisProofs.DescentLocalParameters

namespace ArtinGalois.Fam.DescentLocalParameters
open ArtinGaloisProofs.DescentLocalParameters

theorem n_join_holds : ArtinGalois.Fam.DescentLocalParameters.N_join := by
  intro hk hw hl hp hwt _ hIns hWeightRingProperties h0 hdesc hform B D A η φ hOK hS hη hD hE
  obtain ⟨inst, χ, hχ, hBel⟩ := hk hIns h0 (hwt hIns h0) B D A η hη
  have hWk := hw hIns hWeightRingProperties h0 hdesc hform B D A η φ hOK hS hη hD hE inst χ hχ hBel hD.1
  have hL : LocHyp A η φ := ⟨hIns, hWeightRingProperties, h0, hdesc, hform, hOK, hS, hη, hD, hE, inst, χ, hχ, hD.1, hBel, hWk⟩
  have hrep := rho_isRep A η (ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hη).1
  have hss := inducedCharacterRep_semisimple A η
  obtain ⟨hwt', hinv⟩ := wt_inv hWeightRingProperties h0 hform A hOK hS hη hD
  refine ⟨⟨hD.1, ⟨sph_of_unr (B := B) hD.2.1, hrep, hss, fun a ε r hr' v σ i hloc hov =>
    ⟨fun hpv => hl B D A η φ hL a ε r hr' v σ i hloc hov hpv,
     fun hpv => hp B D A η φ hL a ε r hr' v σ i hloc hov hpv⟩⟩, hwt', hD.2.1⟩, hinv⟩

end ArtinGalois.Fam.DescentLocalParameters
