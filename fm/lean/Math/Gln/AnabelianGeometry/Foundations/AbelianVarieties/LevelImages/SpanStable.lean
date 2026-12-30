import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.RelationExistence

noncomputable section

open Classical

namespace PadicSections.G.SectionSpanStability

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.EigenspaceMonomials PadicSections.G.ScaledTranslatesNonzero PadicSections.G.ScaledTranslatesStable PadicSections.G.RelationExistence

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem span_sec (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    {S : Set (T.M → Ω)} (hS : S ⊆ T.Sec L n A) : ∀ g ∈ Submodule.span L S, g ∈ T.Sec L n A := by
  intro g hg
  have H := hS0d p K k Ω hp hU h T hT L hL n A hn hA
  induction hg using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact H.1
  | add x y _ _ hx hy => exact H.2.1 x y hx hy
  | smul c x _ hx =>
    have : c • x = (c : Ω) • x := by funext X; simp [Algebra.smul_def]
    rw [this]; exact H.2.2 c c.2 x hx

theorem span_stab {L : IntermediateField K Ω} {n : ℕ} {b : T.M} {S : Set (T.M → Ω)}
    (hS : ∀ g ∈ S, T.Tr n b g ∈ S) : ∀ g ∈ Submodule.span L S, T.Tr n b g ∈ Submodule.span L S := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hS x hx)
  | zero => rw [tr_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [tr_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [section_translation_smul]; exact Submodule.smul_mem _ _ hx

end PadicSections.G.SectionSpanStability
