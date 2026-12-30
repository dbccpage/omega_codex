import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.CharacterConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
open SymplecticTransfer LocalHarmonicAnalysis.Sph UnitarySimilitudeShimura.HeckePolynomialTransfer ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm ArtinGaloisProofs.CasselmanShalikaHeckeSums

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.cSIn_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.ShintaniFormulaHeckeEigenfunction := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.ShintaniFormulaHeckeEigenfunction
  intro x m ψ c α ϖ W hϖ hψ hN hK hH l
  have hK' := right_invariant_integralGL hK
  obtain ⟨k, hk, e1⟩ := exists_diagonal_eq_torus_mul_integralGL hϖ l
  rw [e1, hK' k hk]
  by_cases h0 : ∃ i, α i = 0
  · rw [zero_case hϖ hK' hH h0, zero_case hϖ hK' hH h0 1, mul_zero]
  push Not at h0
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have e : l = fun _ => l 0 := funext fun i => by
      rw [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)]
    rw [e, one_case hϖ hK' hH (h0 0) (l 0)]
    have anti : Antitone (fun _ : Fin 1 => l 0) := fun _ _ _ => le_rfl
    rw [if_pos anti]
    simp [schurIntWeight, hcZ, Matrix.det_unique, MvPolynomial.hsymm_zero]
  · rw [twist_main hm hϖ hψ hN hK' hH h0 l, dominantSchur, delta_eq, schur_eq]
    split_ifs <;> ring
