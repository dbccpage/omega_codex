import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.Main

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

theorem isGalois_sgT (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) : IsGalois L (sgT k L A Si S) := by
  unfold sgT
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      IsSigmaNumber Si (Module.finrank L E) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => (E.2.2.1).to_normal
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      IsSigmaNumber Si (Module.finrank L E) ∧ twUnramOff k L A S E}, Algebra.IsSeparable L E.1 :=
    fun E => (E.2.2.1).to_isSeparable
  exact IsGalois.mk

theorem sigmaDeckCompact_holds : SigmaDeckCompact := by
  intro k L A _ _ _ _ _ Si S
  have := isGalois_sgT k L A Si S
  exact ⟨inferInstance, krullTopology_t2⟩

end ProSigmaTower
end G
end PadicSections
