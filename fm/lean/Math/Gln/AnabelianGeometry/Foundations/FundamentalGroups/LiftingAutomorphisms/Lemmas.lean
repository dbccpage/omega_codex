import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.TowerStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.UnramifiedTransport

namespace PadicSections
namespace G
namespace HR

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem map_mem_tower_of_lies_over (l : ℕ) (S : Set (HPlace k L)) (τ : A ≃+* A) (s : L ≃+* L)
    (hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x))
    (hk : ∀ c : k, ∃ c' : k, s (algebraMap k L c) = algebraMap k L c')
    (hS : ∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap s.symm.toRingHom) :
    ∀ x ∈ twT k L A l S, τ x ∈ twT k L A l S := by
  have hτ' : ∀ x, τ.symm (algebraMap L A x) = algebraMap L A (s.symm x) := by
    intro x; rw [RingEquiv.symm_apply_eq, hτ, RingEquiv.apply_symm_apply]
  have key : twT k L A l S ≤ intermediateFieldImage τ.symm s.symm hτ' (twT k L A l S) := by
    refine iSup_le fun E => ?_
    obtain ⟨E, hfd, hgal, ⟨n, hn⟩, hun⟩ := E
    intro x hx
    have hcomp := algebraMap_comp_eq_intermediateFieldImageEquiv_comp τ s hτ E
    have hIn : intermediateFieldImage τ s hτ E ≤ twT k L A l S := by
      have := hfd; have := hgal
      have hcomp' : (algebraMap L (intermediateFieldImage τ s hτ E)).comp (s : L →+* L) =
          (intermediateFieldImageEquiv τ s hτ E : E →+* intermediateFieldImage τ s hτ E).comp (algebraMap L E) := hcomp
      refine le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1)
        ⟨intermediateFieldImage τ s hτ E, Module.Finite.of_equiv_equiv s (intermediateFieldImageEquiv τ s hτ E) hcomp',
          IsGalois.of_equiv_equiv hcomp', ⟨n, ?_⟩, ?_⟩
      · rw [← Algebra.finrank_eq_of_equiv_equiv s (intermediateFieldImageEquiv τ s hτ E) hcomp, hn]
      · exact unramifiedOff_of_ringEquiv S s hk hS E _ (intermediateFieldImageEquiv τ s hτ E)
          (imgEq_alg τ s hτ E) hun
    exact ⟨τ x, hIn ⟨x, hx, rfl⟩, by simp⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := key hx
  rw [← hyx]
  change τ (τ.symm y) ∈ _
  rw [RingEquiv.apply_symm_apply]
  exact hy

end HR
end G
end PadicSections
