import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.Corollaries.Galois.FrobeniusElements
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.LanglandsGroup.Models.MatrixModel
import Gln.GaussianModel.LanglandsGroup.Models.Transfer

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z}

theorem exists_galois (h : Equipped L) (a : IsAbsolute K) (Λ : Labels K E) (M : Type) [Field M] [NumberField M] [Algebra E M] [IsGalois E M] :
    ∃ γ : Λ.group →ₜ* Gal(M/E), ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → IsArtin v (γ u) := by
  obtain ⟨O, copy⟩ := h.exists_origin Integers.Large.swaps
  obtain ⟨_, le, -, -, same⟩ := LanglandsGroupTheory.transfer Θ h.hard
  have lie := Motives.Local.noSmall_discrete (G := Gal(M/E))
  obtain ⟨_, c⟩ := ((Galois.occurs_of_ground E M O.codes).transfer lie (same _ (copy.mono le))).absolute lie a
  exact c.relabel Λ

end ModelCorollaries.Statement
