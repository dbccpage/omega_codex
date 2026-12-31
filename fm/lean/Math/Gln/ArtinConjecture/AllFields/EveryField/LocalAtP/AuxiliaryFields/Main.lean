import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.UnramifiedCharacter
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.DegreePExtension
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.CharacterLift
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.AnticyclotomicCharacter
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.GammaOne
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.InertPrimes
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_seeds {D : Setting p} {X X'} (g : Guards D X X') : ∃ D', Further D X X' D' ∧ Nonempty (Seeds D') := by
  obtain ⟨D₁, χ, f₁, hχ, φ, hφ, one⟩ := exists_further_unramified_character g (3 * D.N + D.a + 1)
  obtain ⟨inert, many, apart, hin⟩ := exists_inert D₁ (X ∪ X')
  obtain ⟨D', f, gal, idx, split, ram, im⟩ := exists_last (f₁.guards g) hχ inert (Finset.card_pos.1 (by omega)) apart hin
  refine ⟨D', f₁.trans f, ?_⟩
  obtain ⟨F, h, -, rfl⟩ := f
  obtain ⟨γ, a, triv, kill, ne⟩ := exists_gamma h
  obtain ⟨γ₁, a₁, wild, ne₁⟩ := exists_gamma₁ (D' := D₁.extend h) ⟨h, rfl⟩
  obtain ⟨S, γ', lev, st, a', triv', ne', deep⟩ := exists_lift h gal idx (by obtain ⟨_, _, -, rfl⟩ := f₁; rfl) hχ (one ▸ im φ hφ) a a₁ ne ne₁
  exact ⟨Seeds.mk D₁.F gal idx split inert many apart (fun w m => have k := hin w m; ⟨k.1, k.2.1, k.2.2.1, ram w m, k.2.2.2.1⟩) S lev st γ γ' { a with } { a' with }
    triv triv' kill γ₁ { a₁ with } ⟨wild, fun v m t => (deep v m t).1⟩ ne' fun v m t => (deep v m t).2⟩

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
