import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

noncomputable section
namespace PadicSections
namespace G
namespace DifferentialsRegularAtPlace
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def RegularFormsAtPlace₂ (V : HPlace k F) : Submodule k (KaehlerDifferential k F) where
  carrier := {ω | ∀ t : F, IsUnif V t → ∃ h : F, ω = h • dd (k := k) t ∧ V.1.valuation h ≤ 1}
  zero_mem' := fun t _ => ⟨0, by simp, by simp⟩
  add_mem' := by
    intro a b ha hb t ht
    obtain ⟨h1, e1, v1⟩ := ha t ht
    obtain ⟨h2, e2, v2⟩ := hb t ht
    exact ⟨h1 + h2, by rw [e1, e2, add_smul], (V.1.valuation.map_add _ _).trans (max_le v1 v2)⟩
  smul_mem' := by
    intro c a ha t ht
    obtain ⟨h1, e1, v1⟩ := ha t ht
    refine ⟨algebraMap k F c * h1, by rw [e1, ← smul_assoc, Algebra.smul_def], ?_⟩
    rw [map_mul]
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact mul_le_one' hc v1

theorem mem_ring {V : HPlace k F} {f : F} : f ∈ V.ring ↔ V.1.valuation f ≤ 1 :=
  (V.1.valuation_le_one_iff f).symm

theorem ring_mul {V : HPlace k F} {f g : F} (hf : f ∈ V.ring) (hg : g ∈ V.ring) :
    f * g ∈ V.ring := V.1.mul_mem _ _ hf hg

theorem ring_one (V : HPlace k F) : (1 : F) ∈ V.ring := V.1.one_mem

theorem ring_smul {V : HPlace k F} {f : F} (hf : f ∈ V.ring) {ω : KaehlerDifferential k F}
    (hω : ω ∈ RegularFormsAtPlace₂ V) : f • ω ∈ RegularFormsAtPlace₂ V := by
  intro t ht
  obtain ⟨h, e, v⟩ := hω t ht
  refine ⟨f * h, by rw [e, mul_smul], ?_⟩
  rw [map_mul]; exact mul_le_one' (mem_ring.1 hf) v

theorem differential_mem_of_mem_ring [IsAlgClosed k] (hF : IsFunField k F) {V : HPlace k F} {f : F}
    (hf : f ∈ V.ring) : dd (k := k) f ∈ RegularFormsAtPlace₂ V := by
  intro t ht
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V t ht
  obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k F hF V t φ hφ f
  refine ⟨u, hu, (hφ.2.2 u).2 fun n hn => ?_⟩
  rw [hc]
  rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [h]; simp
  · rw [(hφ.2.2 f).1 (mem_ring.1 hf) (n + 1) h, mul_zero]

theorem formIn_of {ω : KaehlerDifferential k F} (h : ∀ V : HPlace k F, ω ∈ RegularFormsAtPlace₂ V) :
    FormIn (0 : HDiv k F) ω := by
  intro V t ht
  obtain ⟨h', e, v⟩ := h V t ht
  exact ⟨h', e, by simpa using v⟩

end DifferentialsRegularAtPlace
end G
end PadicSections
