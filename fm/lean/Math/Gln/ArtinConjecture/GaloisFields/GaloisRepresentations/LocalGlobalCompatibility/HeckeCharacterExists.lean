import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.RestrictionAboveP
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.CMField
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeWeakInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem rep_mono {p n : ℕ} [Fact p.Prime] {k k' : Fld} (hk : k ≤ k') {ρ : Rep p n} (h : DworkFamily.St.IsRep k ρ) :
    DworkFamily.St.IsRep k' ρ :=
  ⟨fun a ha b hb => h.1 a (ArtinGaloisProofs.ConjugateHodgeTateWeights.gal_anti hk ha) b (ArtinGaloisProofs.ConjugateHodgeTateWeights.gal_anti hk hb),
    h.2.mono fun _ hg => ArtinGaloisProofs.ConjugateHodgeTateWeights.gal_anti hk hg⟩

theorem semisimple_rank_one {p : ℕ} [Fact p.Prime] (k : Fld) (ρ : Rep p 1) : RegularReciprocity.St.IsSemisimpleOver k ρ := by
  intro V _
  by_cases hV : V = ⊥
  · refine ⟨⊤, fun _ _ _ _ => Submodule.mem_top, ?_⟩
    rw [hV]
    exact isCompl_bot_top
  · have hT : V = ⊤ := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      have h0 : v 0 ≠ 0 := fun h => hv0 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      refine eq_top_iff.2 fun x _ => ?_
      have : x = (x 0 / v 0) • v := funext fun i => by
        rw [Subsingleton.elim i 0]
        simp [div_mul_cancel₀ _ h0]
      rw [this]
      exact V.smul_mem _ hv
    refine ⟨⊥, fun _ _ _ hx => by rw [Submodule.mem_bot] at hx ⊢; simp [hx], ?_⟩
    rw [hT]
    exact isCompl_top_bot

variable {B : Base} {D : Datum B} (A : F0 D)

theorem locR_K_sup_eq_locR_kF_sup {P : Ideal Zb} {j : Qb →+* Ql B.p} (hj : DworkFamily.St.Ind j P) :
    DworkFamily.St.localGaloisSubgroup j (D.K ⊔ A.M) P = DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) P := by
  have hO := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hj
  rw [ArtinGaloisProofs.ConjugateHodgeTateWeights.loc_eq A hO j]
  ext g
  rw [ArtinGaloisProofs.CharacterHodgeTateWeights.mem_locR_iff, ArtinGaloisProofs.CharacterHodgeTateWeights.mem_locR_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ArtinGaloisProofs.ConjugateHodgeTateWeights.gal_anti (D.hFK.trans le_sup_left) h2⟩
  · rintro ⟨h1, h2⟩
    have s := A.spl P hO ⟨h1, h2⟩
    rw [ArtinGaloisProofs.ConjugateHodgeTateWeights.mem_sup] at s
    obtain ⟨sK, sMt⟩ := s
    have t := (A.hMt _).1 sMt
    exact ⟨h1, ArtinGaloisProofs.ConjugateHodgeTateWeights.mem_sup.2 ⟨sK, (A.hM _).2 ⟨t.1, t.2.1⟩⟩⟩

theorem finiteDimensional_K_sup_M : FiniteDimensional ℚ ↥(D.K ⊔ A.M : Fld) := by
  haveI := ArtinGaloisProofs.InertiaFiniteIndex.fd_M A
  infer_instance

theorem pHk (hX : ArtinGalois.Fam.HeckeWeakInduction.SpectralNormLtOneExtension) : ArtinGalois.Fam.DescentLocalParameters.PHk := by
  unfold ArtinGalois.Fam.DescentLocalParameters.PHk
  intro _ hIns h0 hW B D A η hη
  have hAri := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hη
  obtain ⟨k, hk1, hk2, -, -⟩ := hW B D A η hAri
  haveI : NumberField ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.InertiaFiniteIndex.nf_G A
  haveI : IsCMField ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.RankOneHeckeRestriction.cm_G A
  haveI : IsTotallyComplex ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  have hrep := ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hAri.1
  obtain ⟨χ0, hc, hBel, -⟩ := hIns.hecke.1 B (D.kF ⊔ A.M) (A.psiEta η) k hrep hk1 hk2
  have hCu0 : IsAlmostSphericalCuspForm χ0 := ⟨hc, hBel.1⟩
  have hL : D.kF ⊔ A.M ≤ D.K ⊔ A.M := sup_le_sup_right (sup_le D.hEK D.hFK) _
  haveI := finiteDimensional_K_sup_M A
  haveI nfL : NumberField ↥(D.K ⊔ A.M : Fld) := ⟨⟩
  obtain ⟨χ, hBC, -, hloc⟩ := hIns.hecke.2.1 (D.kF ⊔ A.M) (D.K ⊔ A.M) hL χ0 hCu0
  have hCu : IsAlmostSphericalCuspForm χ := ⟨hBC.2.1, hBC.2.2.2.1⟩
  refine ⟨nfL, χ, hBC.2.1, hCu.2, rep_mono hL hBel.2.1, semisimple_rank_one _ _, ?_⟩
  intro a ε r hLr v σ i hσ hi
  refine ⟨fun hp => ArtinGaloisProofs.RankOneHeckeRestriction.loc_tr B.iC hL (A.psiEta η) χ0 hc χ hIns.llc hIns.smo hBel hCu0 hCu hloc
    a ε r hLr v (r _ _ σ) i hp ⟨σ, hσ, ArtinGaloisProofs.RankOneHeckeRestriction.weilDeligne_iso_refl _⟩ hi, fun hp => ?_⟩
  exact weilDeligne_aboveP_restrict_rank_one B.iC hL (A.psiEta η) χ0 hc χ hIns.llc hIns.smo hX hBel hCu0 hCu hloc
    (fun j P hj => locR_K_sup_eq_locR_kF_sup A hj) a ε r hLr v σ i hσ hi hp

end ArtinGaloisProofs.HeckeWeakInduction
