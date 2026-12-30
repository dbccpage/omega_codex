import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.GenusExistence.LinearIndependence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace CharacterLPolynomial

open B

attribute [local instance] constantExtensionAlgebra

theorem finiteDimensional_LSp_of_constant_extension {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : IsFunField ka K) (D : HDiv ka K) (E : HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    [FiniteDimensional (closureConstantSubfield ka K) (LSp E)]
    (hup : ∀ f : K, f ∈ LSp D → algebraMap K (ConstantFieldCompositum₃ ka K) f ∈ LSp E) :
    FiniteDimensional ka (LSp D) := by
  let b := Module.Basis.ofVectorSpace ka (LSp D)
  have hb : LinearIndependent ka ((LSp D).subtype ∘ b) :=
    b.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _)
  have hl := ConstantExtensionLinearIndependence.linIndep hK ((LSp D).subtype ∘ b) hb
  let v : _ → LSp E := fun i => ⟨algebraMap K (ConstantFieldCompositum₃ ka K) ((b i : LSp D) : K), hup _ (b i).2⟩
  have hv : LinearIndependent (closureConstantSubfield ka K) v := LinearIndependent.of_comp (LSp E).subtype hl
  have : Finite _ := hv.finite
  exact Module.Finite.of_basis b

theorem exists_riemann_inequality {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : IsFunField ka K) : ∃ g0 : ℤ, ∀ D : HDiv ka K,
      FiniteDimensional ka (LSp D) ∧ D.deg + 1 - g0 ≤ (Module.finrank ka (LSp D) : ℤ) := by
  have := isAlgClosed_closureConstantSubfield ka K
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) (constantExtension_isFunField ka K hK)
  refine ⟨g0, fun D => ?_⟩
  obtain ⟨hfE, hE⟩ := hg0.1 (ConormDivisor ka K constExtPlacesCard_holds hK D)
  have hfD : FiniteDimensional ka (LSp D) :=
    finiteDimensional_LSp_of_constant_extension hK D _ (ConstantExtensionLinearIndependence.up_mem hK D)
  refine ⟨hfD, ?_⟩
  have hr := finrank_LSp_conormDivisor_le constExtPlacesCard_holds constExtPlaceOverUnramified_holds hK D
  have hdeg := deg_conormDivisor constExtPlacesCard_holds hK D
  generalize ConormDivisor ka K constExtPlacesCard_holds hK D = E at hr hE hdeg
  generalize Module.finrank (closureConstantSubfield ka K) (LSp E) = m at hr hE
  generalize Module.finrank ka (LSp D) = n at hr ⊢
  generalize E.deg = e at hE hdeg
  subst hdeg
  omega

theorem genusEx_holds : FunctionFieldHasGenus := by
  classical
  intro k K _ _ _ _ hK
  obtain ⟨g0, hg0⟩ := exists_riemann_inequality hK
  have hb : ∃ ub : ℤ, ∀ z : ℤ,
      (∃ D : HDiv k K, z = D.deg + 1 - (Module.finrank k (LSp D) : ℤ)) → z ≤ ub :=
    ⟨g0, by
      rintro z ⟨D, rfl⟩
      have := (hg0 D).2
      omega⟩
  obtain ⟨g, ⟨D0, hD0⟩, hmax⟩ := Int.exists_greatest_of_bdd hb ⟨_, 0, rfl⟩
  refine ⟨g, fun D => ⟨(hg0 D).1, ?_⟩, D0, by omega⟩
  have := hmax _ ⟨D, rfl⟩
  omega

end CharacterLPolynomial
end G
end PadicSections

end
