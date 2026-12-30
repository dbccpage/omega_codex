import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.ConductorStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepCond2

theorem ramificationIdx_eq_and_inertiaDeg_eq {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (w w' : RamanujanSelberg.Pl K) (h : w'.under (𝓞 F) = w.under (𝓞 F)) :
    w'.asIdeal.ramificationIdx (𝓞 F) = w.asIdeal.ramificationIdx (𝓞 F) ∧
    w'.asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := by
  have hm := (w.under (𝓞 F)).isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have : w'.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨by rw [← h]; rfl⟩
  exact ⟨Ideal.ramificationIdx_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal w'.asIdeal w.asIdeal (K ≃ₐ[F] K),
    Ideal.inertiaDeg_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal w'.asIdeal w.asIdeal (K ≃ₐ[F] K)⟩

theorem dicho : PrimeDegreePlaceDichotomy := by
  intro F K _ _ _ _ _ hGal hP w
  set v := w.under (𝓞 F)
  set S := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset
  have hsum := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v
  have hmem : ∀ w' : RamanujanSelberg.Pl K, w' ∈ S ↔ w'.under (𝓞 F) = v := fun w' => by
    simp [S, Set.Finite.mem_toFinset]
  set t := w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F)
  have hconst : ∀ w' ∈ S, w'.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w' = t := by
    intro w' hw'
    obtain ⟨h1, h2⟩ := ramificationIdx_eq_and_inertiaDeg_eq w w' ((hmem w').1 hw')
    simp only [ArtinGaloisProofs.e_adj.fd, h1, h2, t]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
  have hwS : w ∈ S := (hmem w).2 rfl
  have hcard : 1 ≤ S.card := Finset.card_pos.2 ⟨w, hwS⟩
  by_cases hc : S.card = 1
  · left
    refine ⟨fun w' hw' => ?_, by rw [hc, one_mul] at hsum; exact hsum⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
    have h1 : w' ∈ S := (hmem w').2 hw'
    rw [hu] at h1 hwS
    rw [Finset.mem_singleton] at h1 hwS
    rw [h1, hwS]
  · right
    have hdvd : t ∣ Module.finrank F K := ⟨S.card, by rw [← hsum, mul_comm]⟩
    rcases (Nat.dvd_prime hP).1 hdvd with h | h
    · exact ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩
    · exfalso
      have ht : 0 < t := Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
      rw [← h] at hsum
      have : S.card = 1 := by
        have := Nat.eq_of_mul_eq_mul_right ht (hsum.trans (one_mul t).symm)
        exact this
      exact hc this

end ArtinGaloisProofs.stepCond2
