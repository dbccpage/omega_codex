import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.PointTransfer
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.InvariantCuspForm
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.LimitPoint
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumComparison
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)

variable {B : Base}

theorem arith_eq (hS : WeightRingProperties) {D : Datum B} {c : Coef B} {χ χ' : Arith D} {g : WeightDiamondIwasawaAlgebra D c →+* Ql B.p}
    (h : EvSr χ g) (h' : EvSr χ' g) : χ = χ' := by
  obtain ⟨-, -, -, -, huniq, -⟩ := hS B D c
  refine huniq χ χ' (MonoidHom.ext fun w => Units.ext ?_) (MonoidHom.ext fun d => Units.ext ?_)
  · have := (h.2.1 (w, 1)).symm.trans (h'.2.1 (w, 1))
    simpa using this
  · have := (h.2.1 (1, d)).symm.trans (h'.2.1 (1, d))
    simpa using this

theorem sat_cmp [CanP] (hUp : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hAF : FamilyThroughAnchorTheorems) {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {χ χ2 : Arith D} {y : 𝓕.TT →+* Ql B.p}
    {Fs Fs1 Fs2 : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (h1 : 𝓕.Appr χ y Fs) (h2 : 𝓕.Appr χ2 y Fs2)
    (hbc : ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs1 n) (Fs2 n)) :
    ∀ᶠ n in NatHyperfilter₂, ∀ (K : Fld) [NumberField K] (ψ : RamanujanSelberg.G K B.p → ℂ), IsCuspidalBaseChange₃ ψ (Fs n) → IsCuspidalBaseChange₃ ψ (Fs1 n) := by
  have hχ : χ2 = χ := arith_eq hS h2.1.2.2 h1.1.2.2
  subst hχ
  have hN : 0 < D.N := by show 0 < B.p; have := B.h7; omega
  obtain ⟨H, C, rfl, h0C, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨h21, -⟩ := (hAF B D c H C 𝓕.can h0C).2 φ0 𝓕
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := h21
  have hcls : 𝓕.toCmp.Cls C χ2 (y.comp (algebraMap 𝓕.A 𝓕.TT)) := ⟨h1.1.1, h1.1.2.1, h1.1.2.2⟩
  have apx : ∀ {Fs' : ℕ → RamanujanSelberg.G D.K D.N → ℂ}, 𝓕.Appr χ2 y Fs' →
      𝓕.toCmp.IsApproximantSequence χ2 (y.comp (algebraMap 𝓕.A 𝓕.TT)) Fs' := fun {Fs'} h => by
    refine ⟨h.2.1, ?_⟩
    obtain ⟨f, hf, -⟩ := h.2.1
    filter_upwards [hf, h.2.2] with n hn hi
    exact ⟨ArtinGaloisProofs.F8F_rec.sph_of_form hn.1, hi⟩
  have hu := (hc χ2 _ hcls).2 Fs Fs2 (apx h1) (apx h2)
  obtain ⟨f1, hf1, -⟩ := h1.2.1
  obtain ⟨f2, hf2, -⟩ := h2.2.1
  filter_upwards [hu, hf1, hf2, hbc] with n hun hn1 hn2 hbcn
  intro K _ ψ hψ
  have e12 : f1 n = f2 n := hun (f1 n) (f2 n) hn1.2 hn2.2
  have hcu : IsAlmostSphericalCuspForm (Fs n) := ⟨hn1.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hn1.1⟩
  have hcu2 : IsAlmostSphericalCuspForm (Fs2 n) := ⟨hn2.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hn2.1⟩
  refine ⟨hψ.1, hbcn.1, hψ.2.2.1, hbcn.2.2.1, ?_⟩
  filter_upwards [hψ.2.2.2.2, hbcn.2.2.2.2, ArtinGaloisProofs.f7_71.eventually_not_in_badPlaces (D := D) n, hbcn.2.2.1] with w' hψw h12w hgn hsph
  intro w e a ho ha
  have hb := hψw w e a ho ha
  obtain ⟨a1, ha1⟩ := hsph
  have ha2 : RamanujanSelberg.Sat w' (Fs2 n) a1 := by
    have := h12w w' 1 a1 ⟨ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.K) w', (pow_one _).symm⟩ ha1
    simpa using this
  have hr1 := ArtinGaloisProofs.f2_22.satR_of_sat hcu.1 hcu.2 hb
  have hr2 := ArtinGaloisProofs.f2_22.satR_of_sat hcu2.1 hcu2.2 ha2
  have key : a.map (· ^ e) = a1 := by
    refine ArtinGaloisProofs.f7_71.sat_ext w' (ArtinGaloisProofs.f2_21pt.satR_unique hI.smo hN hcu hr1 hr1).2.2
      (ArtinGaloisProofs.f2_21pt.satR_unique hI.smo hN hcu2 hr2 hr2).2.2 fun i hi hiN => ?_
    have v1 := hn1.2.2 ⟨w', hgn⟩ i _ hi hiN hr1
    have v2 := hn2.2.2 ⟨w', hgn⟩ i _ hi hiN hr2
    rw [e12] at v1
    exact v1.symm.trans v2
  rw [key]
  exact ha1

end ArtinGaloisProofs.ShiftedDatumComparison
