import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.Extension
set_option autoImplicit false
noncomputable section
open scoped Classical
open ArtinGaloisProofs.a5_e1e

theorem ArtinGalois.EllipticWhittakerLocal.e1e_holds : ArtinGalois.EllipticWhittakerLocal.E1e := by
  unfold ArtinGalois.EllipticWhittakerLocal.E1e ArtinGalois.EllipticWhittakerLocal.IsotypicMultiplicityBound
  intro hA x n _
  have hne : Nonempty (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) := ⟨0⟩
  have hN : 0 < Nat.card (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) := Nat.card_pos
  refine ⟨1 / (Nat.card (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : ℝ), one_div_pos.2 (by exact_mod_cast hN), ?_⟩
  intro e ϖ ψ₀ β β' L σ he hϖ hψ hβ hβ' hL hσ
  obtain ⟨T, hT, hR, hπ⟩ := hσ
  rw [mult_eq hA he hϖ hψ hβ hβ' hL hT hR hπ]
  by_cases hW : CharacterEigenspace₂ L e ϖ ψ₀ β' = ⊥
  · left
    rw [hW, finrank_bot]
  · right
    refine ⟨?_, by exact_mod_cast Submodule.finrank_le _⟩
    have htop := span_top L he hϖ ψ₀ β' hW
    have h1 : Module.finrank ℂ L.V ≤ (OrbitFinset₂ β').card * Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ β') := by
      calc Module.finrank ℂ L.V = Module.finrank ℂ (⊤ : Submodule ℂ L.V) := (finrank_top ℂ L.V).symm
        _ = Module.finrank ℂ ((OrbitFinset₂ β').sup (CharacterEigenspace₂ L e ϖ ψ₀) : Submodule ℂ L.V) := by rw [htop]
        _ ≤ ∑ γ ∈ OrbitFinset₂ β', Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ γ) := finrank_sup_le _ _
        _ ≤ ∑ γ ∈ OrbitFinset₂ β', Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ β') :=
          Finset.sum_le_sum fun γ hγ => Wt_dim L he hϖ ψ₀ (mem_orbitFinset₂.1 hγ)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (OrbitFinset₂ β').card ≤ Nat.card (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) := by
      have := Fintype.ofFinite (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    have h3 : Module.finrank ℂ L.V ≤
        Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ β') * Nat.card (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) := by
      calc _ ≤ _ := h1
        _ ≤ Nat.card (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) * Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ β') :=
          Nat.mul_le_mul_right _ h2
        _ = _ := Nat.mul_comm _ _
    have hNr : (0 : ℝ) < Nat.card (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNr]
    exact_mod_cast h3
