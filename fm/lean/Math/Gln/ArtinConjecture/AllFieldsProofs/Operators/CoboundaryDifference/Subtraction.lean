import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.DistributionFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Function Set Topology
namespace ThetaMeasures.CochainDifferenceExact
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op Ch ArtinAllFields.Cx

theorem exact_sub₃ {V X A : Type} [TopologicalSpace X] [CommRing A] {S : Kron.Site V X A} {c c' c₀ c₀' : List V → Set X → A}
    (h : S.IsExact (c - c₀)) (h' : S.IsExact (c' - c₀')) (h₀ : S.IsExact (c₀ - c₀')) : S.IsExact (c - c') :=
  KernelFaces.exact_sub h (KernelFaces.exact_sub h' h₀ (c'' := (c' - c₀') - (c₀ - c₀')) fun _ _ _ _ => rfl)
    fun s U _ _ => by simp only [Pi.sub_apply]; ring

end ThetaMeasures.CochainDifferenceExact
