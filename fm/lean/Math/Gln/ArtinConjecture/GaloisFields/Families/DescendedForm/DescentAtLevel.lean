import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.PrimeDegreeStep
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescendedFormExistence
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescendedFormExistence
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

def Body {B : Base} {D1 D2 : Datum B} {c : Coef B} (χ1 : Arith D1) (τ : ∀ n, AbstractLevelHeckeAlgebra D2 c n →+* AbstractLevelHeckeAlgebra D1 c n)
    (f2 : ∀ n, AbstractLevelHeckeAlgebra D2 c n →+* Ql B.p) (n : ℕ) (φ' : RamanujanSelberg.G D1.K D1.N → ℂ) (f1 : AbstractLevelHeckeAlgebra D1 c n →+* Ql B.p) : Prop :=
  IsForm n χ1 φ' ∧ ArtinGalois.Aut.Sph φ' ∧ (∀ w : RamanujanSelberg.Pl D1.K, ¬ D1.LiesAbovePlaceSet₂ (D1.P ∪ D1.AuxiliaryPlaceSet₂ n) w → UnrAt w φ') ∧
    EvF n χ1 φ' f1 ∧ f1.comp (τ n) = f2 n

theorem join (hDF : DescForm) : ArtinGalois.Fam.DescentMinimalPrime.LimitOfDescentsAboveSimpleLimit := by
  intro _ hUp hIns hO hS hTow hT h104d h104f h130 h13one h13lim hLS hSP B D c A φ0 hSeed K1 K2 _ _ h1 h12 h2 l hl
    hcyc hsol φ1 φ2 hd1 hd2 hbc L hL τ τT hτ 𝔊2 hcan2 T2 x2 hT2 hGam H C hCl hC0 χ x' hfin hsimp hLimU
  classical
  obtain ⟨Fs, hLim, hUnr⟩ := hLimU
  obtain ⟨f2, hf2, hyp403⟩ := hLim
  have hN : 0 < D.N := by have := B.h7; unfold Datum.N; omega
  obtain ⟨g, η, hg2, hη⟩ := step_data K1 K2 l hl hcyc
  have hCj := (hGam g g.2 hg2).2 H C hCl hC0 χ x' Fs hfin hsimp ⟨f2, hf2, hyp403⟩ hUnr
  have : IsTotallyComplex K1 := by
    let _ : Algebra B.E K1 := (IntermediateField.inclusion (D.sub K1 h1 (h12.trans h2)).hEK).toRingHom.toAlgebra
    exact NumberField.isTotallyComplex_of_algebra B.E K1
  have hbcIn := (hIns.bc K1 K2 h12 l g η hl hcyc g.2 hg2 hη D.N hN).2.1
  let χ1 := arithCharTransfer D K1 K2 h1 h12 h2 χ
  have hDF' := hDF hUp hIns hO hS hTow h130 hSP B D c A φ0 hSeed K1 K2 h1 h12 h2 l hl hcyc hsol φ1 φ2 hd1 hd2 hbc
    χ hfin
  have hgood : ∀ᶠ n in NatHyperfilter₂, ∃ (φ' : RamanujanSelberg.G K1 D.N → ℂ) (f1 : AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n →+* Ql B.p),
      Body χ1 τ f2 n φ' f1 := by
    filter_upwards [hDF', hCj, hf2, hUnr, hτ.2.2] with n hdn hcjn hf2n hun hτn
    have hsph : ArtinGalois.Aut.Sph (Fs n) := ArtinGaloisProofs.F8F_rec.sph_of_form hf2n.1
    obtain ⟨φ, hφ⟩ := hbcIn (Fs n) ⟨hf2n.1.1, hsph⟩ hcjn
    obtain ⟨φ', -, hform, hsph', hunr', hsat'⟩ := hdn (Fs n) φ hf2n.1 hsph hun hφ
    obtain ⟨f1, hf1⟩ := exists_evaluation_of_isForm hIns hS c hform
    refine ⟨φ', f1, hform, hsph', hunr', hf1, ?_⟩
    have hev2 := hτn.2 χ1 χ φ' (Fs n) f1 hform.2.1 (fun g => by rw [hL g]; rfl) hsat' hf1
    exact ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hf2n.1 hev2 hf2n.2
  have hex : ∀ n, ∃ (φ' : RamanujanSelberg.G K1 D.N → ℂ) (f1 : AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n →+* Ql B.p),
      (∃ (φ'' : RamanujanSelberg.G K1 D.N → ℂ) (f1' : AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n →+* Ql B.p), Body χ1 τ f2 n φ'' f1') →
        Body χ1 τ f2 n φ' f1 := by
    intro n
    by_cases hn : ∃ (φ'' : RamanujanSelberg.G K1 D.N → ℂ) (f1' : AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n →+* Ql B.p),
        Body χ1 τ f2 n φ'' f1'
    · obtain ⟨φ'', f1', h⟩ := hn
      exact ⟨φ'', f1', fun _ => h⟩
    · exact ⟨fun _ => 0, (pt_nonempty hS _ c n).some, fun h => absurd h hn⟩
  choose Fs1 f1 hFs using hex
  have hB : ∀ᶠ n in NatHyperfilter₂, Body χ1 τ f2 n (Fs1 n) (f1 n) := hgood.mono fun n hn => hFs n hn
  have hsol1 : Sol K1 D.K := ArtinGaloisProofs.FamilyInductionStep.sol_step hcyc hsol
  obtain ⟨hyp455, -, -⟩ := h130 B D A c φ0 hSeed K1 h1 (h12.trans h2) hsol1
  obtain ⟨𝔊1, hcan1⟩ := hUp.ex B (D.sub K1 h1 (h12.trans h2)) c hyp455
  obtain ⟨H1, C1, -, hC10, -⟩ := hUp.spec B _ c 𝔊1 hyp455 hcan1
  have hocc : ∀ᶠ n in NatHyperfilter₂, EvS χ1 n ((f1 n).comp (algebraMap _ _)) ∧
      C1.OccursInDegree (D.sub K1 h1 (h12.trans h2)).β ((f1 n).comp (prT _ c n)) :=
    hB.mono fun n h => ⟨h.2.2.2.1.1, ((hUp.f71 B _ c H1 C1 hC10).1 n χ1 (Fs1 n) (f1 n) hfin h.1 h.2.1 h.2.2.2.1).1.2.1⟩
  obtain ⟨y1, hy1⟩ := h13lim B _ c H1 C1 hC10 χ1 f1 hfin hocc
  refine ⟨χ1, y1, hfin, ⟨Fs1, ⟨f1, hB.mono fun n h => ⟨h.1, h.2.2.2.1⟩, hy1⟩, hB.mono fun n h => h.2.2.1⟩, ?_⟩
  ext t
  show y1 (τT t) = (x'.comp T2.π) t
  refine tendsto_nhds_unique ((hy1 (τT t)).congr' ?_) (hyp403 t)
  filter_upwards [hB] with n hn
  have h5 := congrArg (fun F => F (t n)) hn.2.2.2.2
  simp only [RingHom.comp_apply] at h5
  rw [show (τT t) n = τ n (t n) from hτ.1 t n]
  exact h5

end ArtinGaloisProofs.DescendedFormExistence
