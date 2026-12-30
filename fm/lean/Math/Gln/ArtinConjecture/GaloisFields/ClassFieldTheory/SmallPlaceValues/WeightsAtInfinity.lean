import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.HeckeCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Anticyclotomic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateWeights
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeWeightsAtInfinity
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} (A : F0 D)

theorem sat_tr [NumberField ↥(D.kF ⊔ A.M)] {η : A.Wax →* (Ql B.p)ˣ} (hI : AutomorphicInputs)
    {χ χ' : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ} {hχ : RamanujanSelberg.IsCuspForm χ} {hχ' : RamanujanSelberg.IsCuspForm χ'}
    (hb : ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η))
    (hb' : ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ', hχ'⟩ (A.psiEta η)) :
    ∀ᶠ u : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M) in cofinite, ∀ a, RamanujanSelberg.Sat u χ a → RamanujanSelberg.Sat u χ' a := by
  have cχ : IsAlmostSphericalCuspForm χ := ⟨hχ, hb.1⟩
  have cχ' : IsAlmostSphericalCuspForm χ' := ⟨hχ', hb'.1⟩
  have hIne : ∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ DworkFamily.St.Ine P ⊓ Gal (D.kF ⊔ A.M),
      A.psiEta η g = 1 :=
    fun P hP hp g hg => Units.ext (ArtinGaloisProofs.ConjugatePlaceSatake.m_ext (by
      rw [ArtinGaloisProofs.DescentRationality.psiEta_inertia A η hP hp hg]; rfl))
  have hpl := ArtinGalois.Fam.InducedDetHeckeCharacter.pLoc_holds hI B.p B.iC (D.kF ⊔ A.M) (A.psiEta η) χ cχ hb.2.1 hIne
    (fun ar ε r hL w V i hp hV hi => ArtinGaloisProofs.ConjugatePlaceSatake.isWeilDeligneAwayFromP_of_belongs hb hL hp hV hi)
  have hpl' := ArtinGalois.Fam.InducedDetHeckeCharacter.pLoc_holds hI B.p B.iC (D.kF ⊔ A.M) (A.psiEta η) χ' cχ' hb'.2.1 hIne
    (fun ar ε r hL w V i hp hV hi => ArtinGaloisProofs.ConjugatePlaceSatake.isWeilDeligneAwayFromP_of_belongs hb' hL hp hV hi)
  have off : ∀ᶠ w : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M) in cofinite, (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∉ w.asIdeal :=
    ArtinGaloisProofs.DescentsExistUnique.ev_off B.p (Fact.out : B.p.Prime).ne_zero
  filter_upwards [off, cχ'.2] with u hu hs a ha
  obtain ⟨b, hb2⟩ := hs
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies u
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
  have h1 := (hpl u hu).2 P f a hP hf (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cχ ha)
  have h2 := (hpl' u hu).2 P f b hP hf (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cχ' hb2)
  have h3 : a.prod = b.prod := B.iC.symm.injective (h1.trans h2.symm)
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.1 ha.1
  obtain ⟨β, rfl⟩ := Multiset.card_eq_one.1 hb2.1
  simp only [Multiset.prod_singleton] at h3
  rw [h3]
  exact hb2

theorem archimedean_parameter_of_span_eq_rank_one {K : Fld} [NumberField K] {φ φ' : RamanujanSelberg.G K 1 → ℂ} (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ')
    {e : K →+* ℂ} {P : Multiset (ℤ × ℂ)} (hP : HasEmbeddingParameter e φ P) : HasEmbeddingParameter e φ' P := by
  unfold HasEmbeddingParameter ArtinGalois.Aut.HasComplexLocalParameter at *
  rw [← h]
  exact hP

theorem main (hI : AutomorphicInputs) (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (hη : A.Ari η)
    (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ)
    (hb : ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η))
    (k : (Qb →+* Ql B.p) → ℤ) (hk : ArtinGalois.Fam.HeckeValueAtP.KOk B D A η k) :
    IsTotallyComplex ↥(D.kF ⊔ A.M) ∧ ∃ s : (↥(D.kF ⊔ A.M) →+* ℂ) → ℤ, (∀ e, HasEmbeddingParameter e χ {(2 * s e, 0)}) ∧
      ∀ σ : Qb →+* Ql B.p, s (((B.iC : Ql B.p →+* ℂ).comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb)) = k σ := by
  have := ArtinGaloisProofs.TwistedCMHeckeCharacter.cm_G A
  have hTC : IsTotallyComplex ↥(D.kF ⊔ A.M) := inferInstance
  obtain ⟨hk1, hk2, -, -⟩ := hk
  obtain ⟨χ', h', hb', hp'⟩ := hI.hecke.1 B (D.kF ⊔ A.M) (A.psiEta η) k
    (ArtinGaloisProofs.DescendedBaseChange.rep_psiEta A hη) hk1 hk2
  have cχ : IsAlmostSphericalCuspForm χ := ⟨hχ, hb.1⟩
  have hsp : ArtinGalois.Aut.SatakeSpan χ' = ArtinGalois.Aut.SatakeSpan χ := by
    refine ArtinGaloisProofs.StepInfinitesimalCharacter.sp_eq hb'.1 hb.1 ?_
    filter_upwards [sat_tr A hI hb hb', sat_tr A hI hb' hb] with u h1 h2 a
    exact ⟨h2 a, h1 a⟩
  have hp : ∀ σ : Qb →+* Ql B.p, HasEmbeddingParameter ((B.iC.toRingHom.comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb)) χ
      {(2 * k σ, 0)} := fun σ => archimedean_parameter_of_span_eq_rank_one hsp (hp' σ)
  let σe : (↥(D.kF ⊔ A.M) →+* ℂ) → (Qb →+* Ql B.p) := fun e => Classical.choose (ArtinGaloisProofs.DescendedFormWeight.exists_lift (B := B) e)
  have hσe : ∀ e, (B.iC.toRingHom.comp (σe e)).comp (algebraMap ↥(D.kF ⊔ A.M) Qb) = e :=
    fun e => Classical.choose_spec (ArtinGaloisProofs.DescendedFormWeight.exists_lift (B := B) e)
  refine ⟨hTC, fun e => k (σe e), fun e => ?_, fun σ => ?_⟩
  · have h := hp (σe e)
    rwa [hσe e] at h
  · have h := hp (σe ((B.iC.toRingHom.comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb)))
    rw [hσe] at h
    show k (σe ((B.iC.toRingHom.comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb))) = k σ
    rcases ArtinGaloisProofs.CuspidalInduction.archimedean_parameter_unique_up_to_sign hI.smo χ cχ _ _ _ h (hp σ) with h2 | h2
    · simpa using h2
    · simpa using h2

end ArtinGaloisProofs.HeckeWeightsAtInfinity
