import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace IdeleDivisorExistence

open B PrincipalDivisorDegreeZero₃

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ord_ex (hF : IsFunField ka K) (V : HPlace ka K) (a : K) (ha : a ≠ 0) :
    ∃ n : ℤ, ∀ t : K, IsUnif V t → V.1.valuation a = V.1.valuation t ^ n := by
  obtain ⟨⟨t, ht, hn⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V
  obtain ⟨n, hn⟩ := hn a ha
  exact ⟨n, fun s hs => by rw [hn, valuation_eq_of_isUnif₂₀ ht hs]⟩

theorem idDiv (hF : IsFunField ka K) (x : FunctionFieldLFunctionRoots.Ide ka K) : ∃ D : HDiv ka K, FunctionFieldLFunctionRoots.IsIdDiv x D := by
  let xv : HPlace ka K → K := fun V => ((x : HPlace ka K → Kˣ) V : K)
  have hx0 : ∀ V, xv V ≠ 0 := fun V => Units.ne_zero _
  let o : HPlace ka K → ℤ := fun V => (ord_ex hF V (xv V) (hx0 V)).choose
  have ho : ∀ V t, IsUnif V t → V.1.valuation (xv V) = V.1.valuation t ^ o V :=
    fun V => (ord_ex hF V (xv V) (hx0 V)).choose_spec
  have hfin : (Function.support o).Finite := by
    refine (x.2 : {v : HPlace ka K | v.1.valuation ((x : HPlace ka K → Kˣ) v : K) ≠ 1}.Finite).subset ?_
    intro V hV h1
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
    have h2 := ho V t ht
    have h3 : V.1.valuation (xv V) = 1 := h1
    rw [h3, ← zpow_zero (V.1.valuation t), valuation_unif_zpow_eq_zpow_iff ht] at h2
    exact hV h2.symm
  refine ⟨Finsupp.ofSupportFinite o hfin, fun V t ht => ?_⟩
  rw [Finsupp.ofSupportFinite_coe]
  exact ho V t ht

end IdeleDivisorExistence
end G
end PadicSections
