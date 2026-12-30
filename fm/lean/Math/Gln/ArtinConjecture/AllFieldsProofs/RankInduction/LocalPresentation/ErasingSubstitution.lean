import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingSubstitution
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsScal p O] {n : ℕ}

variable (O n) in
def eraseLoc (Z : WildPrime F → Set ℕ) : Loc F n (𝕃 O F n) := { uL O F n with
  c := fun v g => ⟨.of fun i k => if Across (Z v) i k then 0 else ((uL O F n).c v g).y i k, ((uL O F n).c v g).e⟩ }

omit [IsScal p O] in
theorem eraseLoc_co_y (Z : WildPrime F → Set ℕ) (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)) :
    (eraseLoc O n Z).co (.c v g (.y i k)) = if Across (Z v) i k then 0 else Ser.X O (.c v g (.y i k)) := by
  split_ifs with h
  · have ne : i ≠ k := fun e => not_across_self (Z v) i (by rw [e] at h ⊢; exact_mod_cast h)
    simp [eraseLoc, Loc.co, ElementCoordinate.val, h, ne]
  · simp [eraseLoc, Loc.co, ElementCoordinate.val, h, uL, Loc.of, ElementCoordinate.of, Matrix.one_apply]

omit [IsScal p O] in
theorem eraseLoc_co_of_ne (Z : WildPrime F → Set ℕ) (a : LCo F n) (h : ∀ v g (i k : Fin (n + 1)), a ≠ .c v g (.y i k)) :
    (eraseLoc O n Z).co a = Ser.X O a := by
  rcases a with a | j | ⟨v, g, (⟨i, k⟩ | j)⟩
  · rw [show (eraseLoc O n Z).co (.par a) = (uL O F n).co (.par a) from rfl, uL, Rep.loc_co_of]
  · rw [show (eraseLoc O n Z).co (.t j) = (uL O F n).co (.t j) from rfl, uL, Rep.loc_co_of]
  · exact absurd rfl (h v g i k)
  · rw [show (eraseLoc O n Z).co (.c v g (.e j)) = (uL O F n).co (.c v g (.e j)) from rfl, uL, Rep.loc_co_of]

theorem eraseLoc_mem (Z : WildPrime F → Set ℕ) (a : LCo F n) : (eraseLoc O n Z).co a ∈ maximalIdeal (𝕃 O F n) := by
  by_cases h : ∃ v g i k, a = .c v g (.y i k)
  · obtain ⟨v, g, i, k, rfl⟩ := h
    rw [eraseLoc_co_y]; split_ifs
    exacts [zero_mem _, Ser.X_mem _]
  · push Not at h
    rw [eraseLoc_co_of_ne Z a h]; exact Ser.X_mem a

theorem erase_X (Z : WildPrime F → Set ℕ) (a : LCo F n) : (eraseLoc O n Z).hom O (Ser.X O a) = (eraseLoc O n Z).co a :=
  Ser.ev_X (eraseLoc_mem Z) a

theorem eraseLoc_map_hom (Z : WildPrime F → Set ℕ) : (uL O F n).map ((eraseLoc O n Z).hom O) = eraseLoc O n Z :=
  Loc.map_hom (eraseLoc_mem Z)

end ArtinAllFieldsProofs.ErasingSubstitution
