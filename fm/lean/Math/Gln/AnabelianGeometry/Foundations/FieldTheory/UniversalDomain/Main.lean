import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.SeparableFixedElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem c0_of : C0 := by
  intro p K k Ω _ _ _ _ _ _ _ _ hU
  obtain ⟨_, hcl, hΩ, _⟩ := hU
  have hk : Algebra.IsAlgebraic K k := IsAlgClosure.isAlgebraic
  have hkc : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have h0 := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (Ω := Ω) hk hkc
  refine ⟨⟨h0.1, ?_⟩, fun L hL => ⟨PadicSections.G.BaseAlgebraicClosureImage.k0_le hk L hL.1,
    fun a ha => PadicSections.G.BaseAlgebraicClosureImage.fixed_mem L hL.1 a ha⟩, fun L L' hL hL' => ?_,
    fun L a ha hs => PadicSections.G.SeparableConjugatesFixed.sep_fixed L a ha hs⟩
  · unfold k0; rw [h0.2]; exact Cardinal.aleph0_pos
  · obtain ⟨L'', h1, h2, h3⟩ := PadicSections.G.TranscendenceDegreeOfClosure.part_c L L' hL hL'
    exact ⟨L'', h1, h2, h3⟩

end PadicSections.G.ThetaVarieties
