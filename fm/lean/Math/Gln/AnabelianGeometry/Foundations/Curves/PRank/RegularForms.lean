import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.FiniteDimension
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.SpanOfForms
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.ProductsOfPowers

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem finiteDimensional_holo (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) : FiniteDimensional k (holo k F) :=
  PadicSections.Z.formSpaceFiniteDimensional_of_riemannRoch₂ PadicSections.V.riemannRoch_form_divisor k F hF 0

theorem mem_holo_iff_formIn_zero (k F : Type) [Field k] [Field F] [Algebra k F]
    (ω : KaehlerDifferential k F) : ω ∈ holo k F ↔ FormIn 0 ω :=
  ⟨fun h => PadicSections.Z.formSpaceEqDivisorBound_holds k F 0 ω h, fun h => Submodule.subset_span h⟩

theorem cartier_mem_holo₂ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) :
    ∀ ω ∈ holo k F, C ω ∈ holo k F := by
  intro ω hω
  have h := (PadicSections.Z.cartier_properties.{0} p).2.2.2.2.2.2.1 k F hp hF C hC 0 ω (by rw [smul_zero]; exact hω)
  exact h

theorem deg_eq_zero_of_mem_prin₃ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) : ∀ D ∈ Prin k F, HDiv.deg D = 0 :=
  PadicSections.K.deg_principal_eq_zero k F hF

theorem dlog_of_isDivOf_zero (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (f : F) (hfD : IsDivOf k F f 0) : dlog (k := k) f = 0 := by
  have hB := (PadicSections.V.CBaseT_base k F hF).2.2.2.1
  have hin : ∀ g : F, IsDivOf k F g 0 → g ∈ LSp (0 : HDiv k F) := by
    intro g hg
    refine Submodule.subset_span ?_
    intro V t ht
    rw [hg V t ht]
    simp
  have h1 : (⟨1, hin 1 PadicSections.K.DlogDivisorProducts.isDiv_one⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hB ⟨f, hin f hfD⟩
  have hfc : f = algebraMap k F c := by
    have := congrArg Subtype.val hc
    simp only [SetLike.mk_smul_mk] at this
    rw [← this, Algebra.smul_def, mul_one]
  rw [hfc, dlog, dd, Derivation.map_algebraMap, smul_zero]

end G
end PadicSections
