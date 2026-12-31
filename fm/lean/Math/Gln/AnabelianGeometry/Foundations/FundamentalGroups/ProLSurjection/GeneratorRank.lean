import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.CharactersModL
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.OpenKernel

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

theorem card_fin_ne_two {n : ℕ} (hn : 3 ≤ n) : Fintype.card {i : Fin n // i.1 ≠ 2} = n - 1 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun i : Fin n => i.1 ≠ 2)) = Finset.univ.erase ⟨2, by omega⟩ := by
    ext i; simp [Fin.ext_iff]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem card_characters_deck_puncturedLine (hP4 : kummerCharactersOfPuncturedLine) (k' : Type) [Field k'] [IsAlgClosed k'] (l : ℕ) [Fact l.Prime]
    (hl0 : (l : k') ≠ 0) (n : ℕ) (hn : 3 ≤ n) (a : Fin n → Option k') (ha : PtNorm a) :
    CgD l (⊤ : Subgroup (MarkedLineGaloisGroup l a)) (n - 1) := by
  obtain ⟨ζ, r, ch, hζ, -, hr, -, hact, hsurj, hcomb, -⟩ := hP4 k' l hl0 n hn a ha
  have hopen : ∀ i, IsOpen (((padicCharModL (ch i)).ker : Subgroup (MarkedLineGaloisGroup l a)) : Set (MarkedLineGaloisGroup l a)) := by
    intro i
    cases h : a i.1 with
    | none =>
      exfalso
      have h2 : a ⟨2, by omega⟩ = none := ((ha.2 ⟨2, by omega⟩).2.2) rfl
      have := ha.1 (h.trans h2.symm)
      exact i.2 (by rw [this])
    | some c =>
      exact isOpen_ker_character_mod_of_root a c (ζ 1) (hζ 1) (r i 1) (hr i c h 1) (ch i) (fun σ => hact i σ 1)
  have hD := card_characters_of_reduced_basis (G := MarkedLineGaloisGroup l a) ch hopen hsurj hcomb
  rwa [card_fin_ne_two hn] at hD

end HR
end G
end PadicSections
