import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.InvariantsReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.CoverInvariantsReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def IsoOfSameRange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    SameAlgebraMapRange K₁ K₂ F → ∃ e : K₁ ≃+* K₂, ∀ x, algebraMap K₂ F (e x) = algebraMap K₁ F x

def RiemannRochDimConstantsChange : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (e : k₀ ≃+* k₁), (∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) →
    ∀ φ : HPlace k₀ F ≃ HPlace k₁ F, (∀ V, (φ V).1 = V.1) → ∀ D : HDiv k₀ F,
      (FiniteDimensional k₁ (LSp (Finsupp.equivMapDomain φ D)) → FiniteDimensional k₀ (LSp D)) ∧
      Module.finrank k₀ (LSp D) = Module.finrank k₁ (LSp (Finsupp.equivMapDomain φ D))

def DivisorDegreeConstantsChange : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (φ : HPlace k₀ F ≃ HPlace k₁ F), (∀ V, (φ V).deg = V.deg) → ∀ D : HDiv k₀ F,
      HDiv.deg (Finsupp.equivMapDomain φ D) = HDiv.deg D

theorem constantsEquivGenus_of_dim_and_degree (hPl : ConstantsEquivPlaces) (hL : RiemannRochDimConstantsChange) (hD : DivisorDegreeConstantsChange) : ConstantsEquivGenus := by
  intro k₀ k₁ F _ _ _ _ _ e he g h
  obtain ⟨φ, hφ⟩ := hPl k₀ k₁ F e he
  have h1 : ∀ V, (φ V).1 = V.1 := fun V => (hφ V).1
  have h2 : ∀ V, (φ V).deg = V.deg := fun V => (hφ V).2
  refine ⟨fun D => ?_, ?_⟩
  · obtain ⟨a, b⟩ := h.1 (Finsupp.equivMapDomain φ D)
    obtain ⟨c, d⟩ := hL k₀ k₁ F e he φ h1 D
    refine ⟨c a, ?_⟩
    rw [d, ← hD k₀ k₁ F φ h2 D]
    exact b
  · obtain ⟨D, hD1⟩ := h.2
    refine ⟨Finsupp.equivMapDomain φ.symm D, ?_⟩
    have hback : Finsupp.equivMapDomain φ (Finsupp.equivMapDomain φ.symm D) = D := by
      rw [← Finsupp.equivMapDomain_trans]; simp
    rw [(hL k₀ k₁ F e he φ h1 _).2, ← hD k₀ k₁ F φ h2, hback]
    exact hD1

theorem genus_of (hG : ConstantsEquivGenus) (hR : IsoOfSameRange) : GenusConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ h g hg
  obtain ⟨e, he⟩ := hR K₂ K₁ F (sameAlgebraMapRange_symm h)
  exact hG K₂ K₁ F e he g hg

theorem genusConstantsChange_of_dim_and_degree (hPl : ConstantsEquivPlaces) (hR : IsoOfSameRange) (hL : RiemannRochDimConstantsChange) (hD : DivisorDegreeConstantsChange) :
    GenusConstantsChange :=
  genus_of (constantsEquivGenus_of_dim_and_degree hPl hL hD) hR

end G
end PadicSections

end
