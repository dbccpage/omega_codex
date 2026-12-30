import Gln.GaussianModel.FiniteCovers.MainStatements
import Gln.GaussianModel.FiniteCovers.Companions.Main
import Gln.GaussianModel.FiniteCovers.Square.PlaneExistence

namespace FiniteCoverTheory.Join
open GaussianFoundations

instance [FiniteCovers] : FiniteCoverConverse.HasCompanions where
  galois {_ _ _ _ _ S R _ _ _ _} j w mem := by
    obtain ⟨Z', _, q, R, rfl, -⟩ := exists_quotient (d := 0) R 1
    obtain ⟨Λ, h, -, w⟩ := w.exists_local (Linear.lie Z') (flatPlace Z') fun _ => Z'.pos_real _
    obtain ⟨r, -, -, -, e⟩ := h.exists_galois (FiniteCovers.out S) mem w j
    exact ⟨r, by simp only [charpoly_comap]; exact e⟩
  motive {_ _ _ _ _ S R _ _ _ _} j w mem irr := by
    obtain ⟨Z', _, q, R, rfl, -⟩ := exists_quotient (d := 0) R 1
    obtain ⟨Λ, h, -, w⟩ := w.exists_local (Linear.lie Z') (flatPlace Z') fun _ => Z'.pos_real _
    obtain ⟨V, s, -, weight, one, e⟩ := h.exists_motives (FiniteCovers.out S) mem w j
    obtain ⟨U, rfl⟩ := Multiset.card_eq_one.1 (one ⟨irr.1, fun W k => irr.2 W fun _ => k _⟩)
    exact ⟨V, U, weight U (by simp), by simpa [tr_comap] using! e⟩

end FiniteCoverTheory.Join
