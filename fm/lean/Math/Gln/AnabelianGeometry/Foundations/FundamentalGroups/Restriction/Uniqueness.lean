import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.UniquenessStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Monotonicity

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionUniqueProof

open B FrattiniFrame TowerRestriction RestrictionUniqueTrans

theorem resUniq_holds : PadicSections.G.RestrictionUniqueTrans.RestrictionUnique := by
  intro k L A _ _ _ _ _ l S₀ S₁ hR h f f' hf hf'
  have hm := PadicSections.G.TowerMonotoneProof.mono_holds k L A l S₀ S₁ hR h
  refine MonoidHom.ext fun si => AlgEquiv.ext fun y => Subtype.ext ?_
  have e1 := hf si y ⟨(y : A), hm y.2⟩ rfl
  have e2 := hf' si y ⟨(y : A), hm y.2⟩ rfl
  exact e1.trans e2.symm

theorem resTrans_holds : PadicSections.G.RestrictionUniqueTrans.RestrictionCompose := by
  intro k L A _ _ _ _ _ l S₀ S₁ S₂ hR h01 h12 si ta rh h1 h2 y y'' hy
  have hm := PadicSections.G.TowerMonotoneProof.mono_holds k L A l S₀ S₁ hR h01
  have e1 := h2 y ⟨(y : A), hm y.2⟩ rfl
  have e2 := h1 ⟨(y : A), hm y.2⟩ y'' hy
  exact e1.trans e2

end RestrictionUniqueProof
end G
end PadicSections
