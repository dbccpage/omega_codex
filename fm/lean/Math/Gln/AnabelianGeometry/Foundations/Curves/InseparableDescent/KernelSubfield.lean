import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.KernelSpans
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.IndependenceAscent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationActionAndKernel : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω,
    C.IsCurveModel → ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
    ∀ (r : ℕ) (x : Fin r → k) (δ : Fin r → C.F → C.F), (∀ i, x i ∈ L) →
    (∀ i, DerOn F₁ (δ i)) → (∀ i j, δ i (algebraMap k C.F (x j)) = if i = j then 1 else 0) →
    (∀ i, ∀ c ∈ Lpw p 1 L, δ i (algebraMap k C.F c) = 0) →
    (∀ i, ∀ c ∈ L, ∃ c' ∈ L, δ i (algebraMap k C.F c) = algebraMap k C.F c') →
    (∀ c ∈ L, (∀ i, δ i (algebraMap k C.F c) = 0) → c ∈ Lpw p 1 L) →
    (∀ i j, ∀ f ∈ F₁, δ i (δ j f) = δ j (δ i f)) → (∀ i, ∀ f ∈ F₁, (δ i)^[p] f = 0) →
    (∀ i, ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ i f ∈ V.1) →
    ∃ F' ≤ F₁, IsFormOver₂ C (Lpw p 1 L) F'

end PadicSections.G.Mv

namespace PadicSections.G.CommonDerivationKernel

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset PadicSections.G.DerivationIterateRules PadicSections.G.IteratedDerivationKernel PadicSections.G.DerivationSpanInduction PadicSections.G.DerivationIndependenceLift

def commonDerivationKernel₂ {R ι : Type} [Field R] (F₁ : Subfield R) (δ : ι → R → R) (hD : ∀ i, DerOn F₁ (δ i)) :
    Subfield R where
  carrier := {f | f ∈ F₁ ∧ ∀ i, δ i f = 0}
  mul_mem' := fun {a b} ha hb => ⟨F₁.mul_mem ha.1 hb.1, fun i => by
    rw [(hD i a ha.1 b hb.1).2.2, ha.2 i, hb.2 i]; ring⟩
  one_mem' := ⟨F₁.one_mem, fun i => derOn_one (hD i)⟩
  add_mem' := fun {a b} ha hb => ⟨F₁.add_mem ha.1 hb.1, fun i => by
    rw [(hD i a ha.1 b hb.1).2.1, ha.2 i, hb.2 i, add_zero]⟩
  zero_mem' := ⟨F₁.zero_mem, fun i => derOn_zero (hD i)⟩
  neg_mem' := fun {a} ha => ⟨F₁.neg_mem ha.1, fun i => by rw [d_neg (hD i) ha.1, ha.2 i, neg_zero]⟩
  inv_mem' := fun a ha => ⟨F₁.inv_mem ha.1, fun i => d_inv (hD i) ha.1 (ha.2 i)⟩

end PadicSections.G.CommonDerivationKernel
