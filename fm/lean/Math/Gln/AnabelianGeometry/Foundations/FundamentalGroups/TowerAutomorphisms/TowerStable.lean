import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.UnramifiedImage

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem ringEquiv_apply_mem_tower (l : ℕ) (S : Set (HPlace k L)) (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (hk : ∀ c : k, ∃ c' : k, f (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c'))
    (hP : ∀ V ∈ S, ∃ V' ∈ S, ∀ y z : L, f (algebraMap L A y) = algebraMap L A z →
      (z ∈ V'.1 ↔ y ∈ V.1)) :
    ∀ x ∈ twT k L A l S, f x ∈ twT k L A l S := by
  have key : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E},
      E.1 ≤ intermediateFieldPreimage₂ f hf (twT k L A l S) := by
    rintro ⟨E, hfd, hgal, ⟨a, hdeg⟩, hun⟩ x hx
    haveI := hfd
    haveI := hgal
    rw [intermediateFieldPreimage₂_mem]
    have hIm : intermediateFieldPreimage₂ f.symm hfs E ≤ twT k L A l S := by
      have := le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
          (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1)
        ⟨intermediateFieldPreimage₂ f.symm hfs E, finiteDimensional_intermediateFieldPreimage f hf hfs E, isGalois_intermediateFieldPreimage f hf hfs E,
          ⟨a, (finrank_intermediateFieldPreimage f hf hfs E).symm.trans hdeg⟩,
          unramifiedOff_fieldImage S f hf hfs hk hP E hun⟩
      exact this
    apply hIm
    rw [intermediateFieldPreimage₂_mem, RingEquiv.symm_apply_apply]
    exact hx
  have h : twT k L A l S ≤ intermediateFieldPreimage₂ f hf (twT k L A l S) := iSup_le key
  intro x hx
  exact (intermediateFieldPreimage₂_mem f hf _ x).1 (h hx)

end G
end PadicSections
