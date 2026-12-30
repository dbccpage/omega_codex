import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SumOfCharactersStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.DecompositionGroup
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedDescent
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

namespace ArtinGaloisProofs.DescentAtP
variable {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)]

theorem atP_descends_of_split_quadratic (hI : AutomorphicInputs) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) {K1 K2 : Fld} [NumberField K1] [NumberField K2]
    (hc : ArtinGalois.Data.CycExt 2 K1 K2) (hkF : D.kF ≤ K1) (hkF2 : D.kF ≤ K2)
    (hD : ∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∈ P → DworkFamily.St.DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2)
    {φ1 : RamanujanSelberg.G K1 D.N → ℂ} {φ2 : RamanujanSelberg.G K2 D.N → ℂ} (hb : IsCuspidalBaseChange₃ φ1 φ2)
    (hat : ArtinGalois.Fam.DescentLocalUnramified.IsSumOfCharactersAboveP A χ K2 hkF2 φ2) : ArtinGalois.Fam.DescentLocalUnramified.IsSumOfCharactersAboveP A χ K1 hkF φ1 := by
  intro a ε r hL w hp V hV
  letI := (IntermediateField.inclusion hc.1).toRingHom.toAlgebra
  haveI : IsScalarTower K1 K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
  haveI := hP.1
  obtain ⟨w2, hP2⟩ : ∃ w2, Lies P w2 := ⟨_, ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := K2) P⟩
  have hpP : (B.p : Zb) ∈ P := (ArtinGaloisProofs.QuadraticDescentOffP.lies_p hP).1 hp
  have hp2 : (B.p : 𝓞 K2) ∈ w2.asIdeal := (ArtinGaloisProofs.QuadraticDescentOffP.lies_p hP2).2 hpP
  obtain rfl : w2.under (𝓞 K1) = w := under_eq hc.1 hP.2 hP2.2
  obtain ⟨e, he⟩ := hI.llc.2.1.2.2 K1 K2 w2
  have hd : e.deg = 1 := deg_one hc.1 (hD P hP.1 hpP) w2 hP2.2 e he
  have hN : 0 < D.N := ArtinGaloisProofs.QuadraticDescentOffP.hN
  have hfin : Module.finrank K1 K2 = 2 := ArtinGaloisProofs.b1_b91.finrank_cyc hc
  obtain ⟨t1, t2⟩ := hI.l3a K1 K2 hc.1 D.N hN φ1 φ2 hb.1 hb.2.1 (Module.Finite.of_restrictScalars_finite ℚ K1 K2)
    (ArtinGaloisProofs.QuadraticDescentOffP.isGalois_of hc.1 hc.2.2.2.1) (hfin.symm ▸ Nat.prime_two) (ArtinGaloisProofs.QuadraticDescentOffP.weak_baseChange_of_baseChange hc.1 hN hb) w2 e he
  have cφ2 : IsAlmostSphericalCuspForm φ2 := ⟨hb.2.1, hb.2.2.2.1⟩
  have tor2 : IsToralAt w2 φ2 := hI.tor K2 D.N φ2 w2 cφ2 fun ar ε' r' hL' V' hV' => by
    obtain ⟨U, -, -, -, hs, -⟩ := hat ar ε' r' hL' w2 hp2 V' hV'
    exact ⟨U, hs⟩
  have tor1 : IsToralAt (w2.under (𝓞 K1)) φ1 := t1.2 ⟨tor2, fun ar ε' r' hL' V' hV' => by
    obtain ⟨U, -, -, -, hs, -⟩ := hat ar ε' r' hL' w2 hp2 V' hV'
    refine ⟨U, hs, fun j => ?_⟩
    obtain ⟨Y, hY⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex (extInv e hd) (U j)
    exact ⟨Y, isRes_of_inv e hd hY⟩⟩
  obtain ⟨⟨V2, hV2⟩, -, -⟩ := (hI.smo K2 D.N φ2 hN cφ2).1 _ _ _ hL w2
  obtain ⟨U1, hU1, -⟩ := tor1 _ _ _ hL V hV
  obtain ⟨U2, w', e2, P', hs2, hinj, hcov, hj⟩ := hat a ε r hL w2 hp2 V2 hV2
  obtain ⟨σ, hσ⟩ := t2 tor1 _ _ _ hL V V2 hV hV2 U1 U2 hU1 hs2
  have hS : LocalCorrespondence.LocalDataNonempty := hI.llc.2.1
  have hov : ∀ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove (w2.under (𝓞 K1)) u → PlaceLiesAbove w2 u := fun u hu =>
    over_of_under_eq hkF hP.1 hP.2 hP2.2 hu
  refine ⟨U1, fun j => w' (σ j), fun j => extComp (e2 (σ j)) (extInv e hd), fun j => P' (σ j), hU1,
    hinj.comp σ.injective, fun y ⟨u, hu, hy⟩ => ?_, fun j => ⟨extComp_deg _ _ (hj (σ j)).1 (extInv_deg e hd),
      fun x => ?_, (hj (σ j)).2.2.1, (hj (σ j)).2.2.2.1,
      isRes_comp hS _ _ (hj (σ j)).2.2.2.2.1 (isRes_inv e hd (hσ j)),
      fun u hu => (hj (σ j)).2.2.2.2.2 u (hov u hu)⟩⟩
  · obtain ⟨j0, hj0⟩ := hcov y ⟨u, hov u hu, hy⟩
    exact ⟨σ.symm j0, by show w' (σ (σ.symm j0)) = y; rw [Equiv.apply_symm_apply]; exact hj0⟩
  · rw [extComp_f, (hj (σ j)).2.1 x]
    have h1 := he (IntermediateField.inclusion ((le_sup_right : D.F ≤ D.kF).trans hkF) x)
    rw [show algebraMap K2 (lf w2).K (IntermediateField.inclusion ((le_sup_right : D.F ≤ D.kF).trans hkF2) x) =
      e.f (algebraMap K1 _ (IntermediateField.inclusion ((le_sup_right : D.F ≤ D.kF).trans hkF) x)) from h1.symm]
    exact extInv_f e hd _

end ArtinGaloisProofs.DescentAtP

theorem ArtinGalois.Fam.DescentLocalUnramified.descAtP_holds : ArtinGalois.Fam.DescentLocalUnramified.DescAtP := by
  unfold ArtinGalois.Fam.DescentLocalUnramified.DescAtP
  intro _ _ _ _ _ hI _ _ hdesc _ B D A η hη _ _ _ χ _ _ K1 _ h φ1 hφ1
  have hd1 := hdesc B D A η hη K1 h
  by_cases h1 : ∀ g ∈ Gal K1, A.ω g = 1
  · refine ⟨K1, inferInstance, h, h1, fun φ2 hφ2 hat => ?_⟩
    intro a ε r hL w hp V hV
    have c1 := ArtinGaloisProofs.DescentsExistUnique.of_descE A hφ1
    have c2 := ArtinGaloisProofs.DescentsExistUnique.of_descE A hφ2
    exact hat a ε r hL w hp V (ArtinGaloisProofs.FamilyInductionBase.localParameter_of_space_eq c1.1 c1.2 c2.2 (hd1.2.1 φ1 φ2 hφ1 hφ2) hV)
  · obtain ⟨s, hs, hs1⟩ : ∃ s ∈ Gal K1, A.ω s ≠ 1 := by push Not at h1; exact h1
    obtain ⟨K2, _, hK2, hc, mem⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_quad A h hs ((A.ωpm s).resolve_left hs1)
    refine ⟨K2, inferInstance, hK2, fun g hg => ((mem g).1 hg).2, fun φ2 hφ2 hat => ?_⟩
    have hb : IsCuspidalBaseChange₃ φ1 φ2 := hd1.2.2.1 K2 φ1 φ2 (Relation.ReflTransGen.single ⟨2, hc⟩) hK2 hφ1 hφ2
    exact ArtinGaloisProofs.DescentAtP.atP_descends_of_split_quadratic A hI χ hc h.1.1 hK2.1.1
      (fun P hPm hp => ArtinGaloisProofs.DescentAtP.dec_le A h mem hPm hp) hb hat
