import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.FormOfCharacter
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
open NumberField Filter IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClassFieldTheoryCharacters
set_option linter.unusedSectionVars false

theorem gl_fin_one_mul_comm₂ {A : Type} [CommRing A] (t k : GL (Fin 1) A) : t * k = k * t := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]

theorem plE_refl {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) : AutomorphicRepresentationsGL.plE (RingEquiv.refl K) v = v := by
  ext x; simp [AutomorphicRepresentationsGL.plE, HeightOneSpectrum.equivOfRingEquiv]
  exact Iff.rfl

theorem exists_unif {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have h0 : ((π : v.adicCompletion K)) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.coe_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v ((π : v.adicCompletion K)) = _
  rw [v.valuedAdicCompletion_eq_valuation', hπ]

theorem root_of_sat {K : Type} [Field K] [NumberField K] (φ : RamanujanSelberg.G K 1 → ℂ) (m : ℕ)
    (hp : ∀ g, φ g ^ m = φ 1 ^ m) (h1 : φ 1 ≠ 0) (v : RamanujanSelberg.Pl K) (c : ℂ) (hs : RamanujanSelberg.Sat v φ {c}) : c ^ m = 1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  have e := hs.2.2 ϖ hϖ 1 le_rfl 1
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => gl_fin_one_mul_comm₂ _ k) φ hs.2.1 1] at e
  have e2 : Multiset.esymm ({c} : Multiset ℂ) 1 = c := by simp [Multiset.esymm, Multiset.powersetCard_one]
  rw [e2] at e
  simp only [one_mul, Nat.sub_self, mul_zero, pow_zero] at e
  have := hp (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ))
  rw [e, mul_pow] at this
  exact mul_right_cancel₀ (pow_ne_zero m h1) (this.trans (one_mul _).symm)

theorem spherical_of_heckeCharacter_det {K : Type} [Field K] [NumberField K] (φ : RamanujanSelberg.G K 1 → ℂ) (χ : (RamanujanSelberg.Ad K)ˣ →* Circle)
    (hφ : ∀ g, φ g = φ 1 * (χ (Matrix.GeneralLinearGroup.det g) : ℂ))
    (hs : ArtinGalois.Aut.Sph (fun g : RamanujanSelberg.G K 1 => (χ (Matrix.GeneralLinearGroup.det g) : ℂ))) : ArtinGalois.Aut.Sph φ := by
  refine hs.mono fun v ⟨a, ha⟩ => ⟨a, ha.1, ?_, ?_⟩
  · intro k hk g
    rw [hφ (g * _), hφ g]
    exact congrArg _ (ha.2.1 k hk g)
  · have kφ : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g := fun k hk g => by
      rw [hφ (g * _), hφ g]
      exact congrArg _ (ha.2.1 k hk g)
    intro ϖ hϖ i hi g
    have e := ha.2.2 ϖ hϖ i hi g
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => gl_fin_one_mul_comm₂ _ k) _ ha.2.1 g] at e
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => gl_fin_one_mul_comm₂ _ k) φ kφ g, hφ (g * _), hφ g]
    simp only at e
    rw [e]; ring

end ArtinGaloisProofs.ClassFieldTheoryCharacters
