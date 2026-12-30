import Gln.AnabelianGeometry.Foundations.Curves.GenusExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.NonspecialDivisor
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Place

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] constantExtensionAlgebra

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem finrank_LSp_conormDivisor (hK : IsFunField ka K) (D : HDiv ka K) :
    FiniteDimensional ka (LSp D) ∧
      Module.finrank (closureConstantSubfield ka K) (LSp (ConormDivisor ka K constExtPlacesCard_holds hK D)) =
        Module.finrank ka (LSp D) := by
  have := isAlgClosed_closureConstantSubfield ka K
  have hF := constantExtension_isFunField ka K hK
  have : FiniteDimensional (closureConstantSubfield ka K) (LSp (ConormDivisor ka K constExtPlacesCard_holds hK D)) :=
    PadicSections.K.riemannRochSpaceFiniteDim_holds _ _ hF _
  have hfD : FiniteDimensional ka (LSp D) :=
    CharacterLPolynomial.finiteDimensional_LSp_of_constant_extension hK D _ (ConstantExtensionLinearIndependence.up_mem hK D)
  refine ⟨hfD, le_antisymm (finrank_LSp_conormDivisor_le constExtPlacesCard_holds constExtPlaceOverUnramified_holds hK D) ?_⟩
  let b := Module.finBasis ka (LSp D)
  have hb : LinearIndependent ka ((LSp D).subtype ∘ b) :=
    b.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _)
  have hl := ConstantExtensionLinearIndependence.linIndep hK ((LSp D).subtype ∘ b) hb
  let v : Fin (Module.finrank ka (LSp D)) → LSp (ConormDivisor ka K constExtPlacesCard_holds hK D) :=
    fun i => ⟨algebraMap K (ConstantFieldCompositum₃ ka K) ((b i : LSp D) : K), ConstantExtensionLinearIndependence.up_mem hK D _ (b i).2⟩
  have hv : LinearIndependent (closureConstantSubfield ka K) v := LinearIndependent.of_comp (Submodule.subtype _) hl
  have := hv.fintype_card_le_finrank
  simpa using this

theorem isGenus_constantExtension_closure (hK : IsFunField ka K) {g : ℤ} (hg : IsGenus ka K g) :
    IsGenus (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) g := by
  have := isAlgClosed_closureConstantSubfield ka K
  have hF := constantExtension_isFunField ka K hK
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) hF
  have hle : g ≤ g0 := constExtGenusGe_of_places constExtPlaceOverUnramified_holds constExtPlacesCard_holds ka K g g0 hK hg hg0
  obtain ⟨V⟩ := funFieldHasPlace_holds ka K hK
  have hV1 : 1 ≤ (V.deg : ℤ) := by
    obtain ⟨hfin, hn⟩ := constExtPlacesCard_holds ka K {V} hK
    obtain ⟨⟨W, hW⟩, -⟩ := constExtPlaceOverUnramified_holds ka K hK V
    have hW' : W ∈ constantExtensionPlacesOver ka K {V} := (mem_constantExtensionPlacesOver_singleton ka K V W).2 hW
    have h0 : 0 < (constantExtensionPlacesOver ka K {V}).ncard := (Set.ncard_pos hfin).2 ⟨W, hW'⟩
    have h2 : hcDegS ({V} : Finset (HPlace ka K)) = V.deg := by simp [hcDegS]
    omega
  let D : HDiv ka K := Finsupp.single V ((2 * g0 : ℕ) : ℤ)
  have hD : D.deg = ((2 * g0 : ℕ) : ℤ) * V.deg := by
    show (Finsupp.single V ((2 * g0 : ℕ) : ℤ)).sum (fun V n => n * (V.deg : ℤ)) = _
    rw [Finsupp.sum_single_index (by simp)]
  obtain ⟨-, hr⟩ := finrank_LSp_conormDivisor hK D
  have hdeg := deg_conormDivisor constExtPlacesCard_holds hK D
  have norms_le_uniformBound : 2 * (g0 : ℤ) - 1 ≤ (ConormDivisor ka K constExtPlacesCard_holds hK D).deg := by
    rw [hdeg, hD]; push_cast; nlinarith
  have hRR := PadicSections.K.riemann_roch_large_degree (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) hF g0 hg0 _ norms_le_uniformBound
  have hK1 := (hg.1 D).2
  rw [hr, hdeg] at hRR
  have he : (g0 : ℤ) = g := by omega
  rw [← he]; exact hg0

end G
end PadicSections

end
