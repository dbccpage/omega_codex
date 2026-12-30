import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.Reduction

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

def AutomorphismKeepsMaximalIdeal : Prop :=
  ∀ (M : Type) [Field M] (g : M ≃+* M) (W : ValuationSubring M), (∀ b, g b ∈ W ↔ b ∈ W) →
    ∀ e : M, W.valuation e < 1 → W.valuation (g e) < 1

def ResidueRootCongruentConstant : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [Algebra k M], IsAlgClosed k →
    ∀ W : ValuationSubring M, (∀ c : k, algebraMap k M c ∈ W) →
      ∀ a ∈ W, ∀ f : k[X], f ≠ 0 → W.valuation (aeval a f) < 1 →
        ∃ c : k, W.valuation (a - algebraMap k M c) < 1

def ResiduallyTranscendentalSubfield : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [Algebra k M] (W : ValuationSubring M),
    (∀ c : k, algebraMap k M c ∈ W) → ∀ a ∈ W,
      (∀ f : k[X], f ≠ 0 → ¬ W.valuation (aeval a f) < 1) →
        ((IntermediateField.adjoin k {a} : IntermediateField k M) : Set M) ⊆ W

def AlgebraicOverTranscendentalSubfield : Prop :=
  ∀ (k L M : Type) [Field k] [Field L] [Field M] [Algebra k L] [Algebra L M] [Algebra k M]
    [IsScalarTower k L M], IsFunField k L → Algebra.IsAlgebraic L M →
      ∀ a : M, Transcendental k a →
        Algebra.IsAlgebraic (IntermediateField.adjoin k {a} : IntermediateField k M) M

def SbResTop : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [Algebra k M] (E : IntermediateField k M)
    (W : ValuationSubring M), (E : Set M) ⊆ W → Algebra.IsAlgebraic E M → W = ⊤

theorem stabilizerTrivialOnResidue_of (h1 : AutomorphismKeepsMaximalIdeal) (h2 : ResidueRootCongruentConstant) (h3 : ResiduallyTranscendentalSubfield) (h4 : AlgebraicOverTranscendentalSubfield)
    (h5 : SbResTop) : StabilizerTrivialOnResidue := by
  intro p l k L A _ _ _ _ _ _hp _hl _hlp hs g W hg a ha
  obtain ⟨hk, -, hF, -, hA, -⟩ := hs
  let _ : Algebra k (maximalProLExtension k L A l) := ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L (maximalProLExtension k L A l) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hLM : Algebra.IsAlgebraic L (maximalProLExtension k L A l) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have hkW : ∀ c : k, algebraMap k (maximalProLExtension k L A l) c ∈ W.1 := W.2.2
  have key : ∃ c : k, W.1.valuation (a - algebraMap k (maximalProLExtension k L A l) c) < 1 := by
    by_cases hf : ∃ f : k[X], f ≠ 0 ∧ W.1.valuation (aeval a f) < 1
    · obtain ⟨f, hf0, hfv⟩ := hf
      exact h2 k _ hk W.1 hkW a ha f hf0 hfv
    · push Not at hf
      have hsub := h3 k _ W.1 hkW a ha (fun f hf0 hlt => absurd (hf f hf0) (not_le.2 hlt))
      have htr : Transcendental k a := by
        intro halg
        obtain ⟨f, hf0, hf0'⟩ := halg
        have := hf f hf0
        rw [hf0', map_zero] at this
        exact absurd this (not_le.2 zero_lt_one)
      exact absurd (h5 k _ _ W.1 hsub (h4 k L _ hF hLM a htr)) W.2.1
  obtain ⟨c, hc⟩ := key
  have hgc : g (algebraMap k (maximalProLExtension k L A l) c) = algebraMap k (maximalProLExtension k L A l) c :=
    g.commutes (algebraMap k L c)
  have hgW : ∀ b, g.toRingEquiv b ∈ W.1 ↔ b ∈ W.1 := hg
  have hlt2 := h1 _ g.toRingEquiv W.1 hgW _ hc
  change W.1.valuation (g (a - algebraMap k (maximalProLExtension k L A l) c)) < 1 at hlt2
  rw [map_sub, hgc] at hlt2
  have : g a - a = (g a - algebraMap k (maximalProLExtension k L A l) c) - (a - algebraMap k (maximalProLExtension k L A l) c) := by
    ring
  rw [this]
  exact lt_of_le_of_lt (W.1.valuation.map_sub _ _) (max_lt hlt2 hc)

end G
end PadicSections

end
