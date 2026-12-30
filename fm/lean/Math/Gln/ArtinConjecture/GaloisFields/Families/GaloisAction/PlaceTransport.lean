import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.DoubleCosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.strSwap_holds : ArtinGalois.Fam.StrSwap := by
  unfold ArtinGalois.Fam.StrSwap
  intro B D γ hγ w w' e _ he hw
  have hr : ArtinGaloisProofs.LevelGaloisStability.Rel hγ w w' := ArtinGaloisProofs.LevelGaloisStability.rel_of e he
  by_cases ht : ArtinGalois.Fam.FixesBaseFieldPointwise (B := B) γ
  · rw [iff_true_right ht]
    exact ArtinGaloisProofs.LevelGaloisStability.str_same hr ht
  · rw [iff_false_right ht]
    by_cases hp : (B.p : 𝓞 D.K) ∈ w.asIdeal
    · simp only [ArtinGalois.Fam.Str, if_pos hp, if_pos ((ArtinGaloisProofs.LevelGaloisStability.rel_p hr).2 hp)]
      exact ArtinGaloisProofs.LevelGaloisStability.flip_p hr ht hp
    · have hp' : (B.p : 𝓞 D.K) ∉ w'.asIdeal := fun h => hp ((ArtinGaloisProofs.LevelGaloisStability.rel_p hr).1 h)
      simp only [ArtinGalois.Fam.Str, if_neg hp, if_neg hp']
      obtain ⟨i, n, hov⟩ := hw.resolve_left hp
      exact ArtinGaloisProofs.LevelGaloisStability.flip_q hr ht hov
