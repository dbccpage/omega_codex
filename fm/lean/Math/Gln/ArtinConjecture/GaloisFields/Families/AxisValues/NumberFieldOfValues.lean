import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.HeckeCharacter
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ConjugateFrobeniusPower
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeCoefficientField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob qN)

theorem vals (ins : AutomorphicInputs) (wt : ArtinGalois.Fam.DescentsExistUnique.WtPsi) (hH : ArtinGalois.Fam.HeckeCoefficientField.HeckeCharSatakeParametersAlgebraic) (ploc : ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility)
    {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] [IsTotallyComplex ↥(D.kF ⊔ A.M)]
    (η : A.Wax →* (Ql B.p)ˣ) (hη : A.Ari η) :
    ∃ E : Subfield (Ql B.p), FiniteDimensional ℚ E ∧ ∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P →
      IsFrob (D.kF ⊔ A.M) P f → (A.psiEta η f⁻¹).val 0 0 ∈ E := by
  obtain ⟨k, hk1, hk2, -, -⟩ := wt B D A η hη
  obtain ⟨χ, hCu, hPar, hWD⟩ := ArtinGalois.Fam.CuspidalInduction.pHk_holds ins B D A η hη k ⟨hk1, hk2⟩ (D.kF ⊔ A.M) le_rfl
  choose σ hσ using ext_emb B.iC (D.kF ⊔ A.M)
  have hPar' : ∀ e, HasEmbeddingParameter e χ {(2 * k (σ e), 0)} := by
    intro e
    have := hPar (σ e)
    rwa [hσ e] at this
  obtain ⟨E0, hfd, hE0⟩ := hH ins (D.kF ⊔ A.M) χ (fun e => k (σ e)) hCu hPar'
  haveI := hfd
  refine ⟨E0.comap B.iC.toRingHom, fd_comap B.iC E0, ?_⟩
  intro P f hP hp hf
  haveI := hP
  have hL : Lies P (ArtinGaloisProofs.DescentsExistUnique.plU (D.kF ⊔ A.M) P) := ArtinGaloisProofs.DescentsExistUnique.lies_place_under P
  have hpw : (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∉ (ArtinGaloisProofs.DescentsExistUnique.plU (D.kF ⊔ A.M) P).asIdeal := by
    rw [← hL.2]
    simpa [Ideal.under, Ideal.mem_comap] using hp
  obtain ⟨⟨a, ha⟩, hv⟩ := ploc ins B.p B.iC (D.kF ⊔ A.M) (A.psiEta η) χ hCu (isRep_psiEta A η hη)
    (fun P hP hp => psiEta_unr A η P hP hp) hWD _ hpw
  have e := hv P f a hL hf ha
  rw [Subfield.mem_comap, ← e]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  exact multiset_prod_mem _ (hE0 _ a ha)

end ArtinGaloisProofs.HeckeCoefficientField

namespace ArtinGalois.Fam.HeckeCoefficientField
open ArtinGalois.Fam ArtinGaloisProofs.HeckeCoefficientField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob qN)

theorem n_join_holds : ArtinGalois.Fam.HeckeCoefficientField.N_join := by
  unfold ArtinGalois.Fam.HeckeCoefficientField.N_join ArtinGalois.Fam.BlockValuations.NField
  intro kcm hH ploc _ ins wt B D A c _ _ weightRingProperties₂ f10 _ η hη
  obtain ⟨nL, cm, -⟩ := kcm B D A
  letI : NumberField ↥(D.kF ⊔ A.M) := nL
  haveI : IsCMField ↥(D.kF ⊔ A.M) := cm
  obtain ⟨E1, fd1, h1⟩ := vals ins wt hH ploc A 1 (arithmetic_one f10 weightRingProperties₂ A c)
  obtain ⟨E2, fd2, h2⟩ := vals ins wt hH ploc A η hη
  obtain ⟨E, fdE, hE1, hE2⟩ := fd_sup E1 E2 fd1 fd2
  have hψ : ∀ g, (A.ψ g).val 0 0 = (A.psiEta 1 g).val 0 0 := fun g => by rw [psiEta_one]
  have hη' : ∀ g, (η (A.xi g) : Ql B.p) = (A.psiEta η g).val 0 0 / (A.ψ g).val 0 0 := fun g => by
    rw [psiEta_00]
    field_simp [glOne_entry_ne_zero (A.ψ g)]
  refine ⟨E, fdE, ?_, ?_⟩
  · intro P f hP hp hf
    have a1 : (A.ψ f⁻¹).val 0 0 ∈ E := hE1 (by rw [hψ]; exact h1 P f hP hp hf)
    exact ⟨a1, by rw [hη']; exact div_mem (hE2 (h2 P f hP hp hf)) a1⟩
  · intro P f m j hP hp hf hg
    obtain ⟨P', hP', hp', f', hf', s, hor⟩ := conj_red A P f m j hP hp hf hg
    have key : ∀ (η' : A.Wax →* (Ql B.p)ˣ) (E' : Subfield (Ql B.p)),
        (∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P → IsFrob (D.kF ⊔ A.M) P f →
          (A.psiEta η' f⁻¹).val 0 0 ∈ E') →
        (A.psiEta η' ((A.t j)⁻¹ * f ^ m * A.t j)).val 0 0 ∈ E' := by
      intro η' E' hE'
      rcases hor with h | h
      · exact part2 A η' E' hE' P' hP' hp' f' hf' s _ hg h
      · have := part2 A η' E' hE' P' hP' hp' f' hf' s _ (inv_mem hg) h
        rw [psiEta_inv_00 A η' hg] at this
        simpa using inv_mem this
    have a1 : (A.ψ ((A.t j)⁻¹ * f ^ m * A.t j)).val 0 0 ∈ E := hE1 (by rw [hψ]; exact key 1 E1 h1)
    exact ⟨a1, by rw [hη']; exact div_mem (hE2 (key η E2 h2)) a1⟩

end ArtinGalois.Fam.HeckeCoefficientField
