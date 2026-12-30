import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem finrank_LSp_eq_deg_add_one_sub_genus {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g) (D : HDiv K F) (hD : 2 * g - 1 ≤ D.deg) :
    (Module.finrank K (LSp D) : ℤ) = D.deg + 1 - g :=
  le_antisymm (PadicSections.O.riemannRochLargeDegree_of_canonicalDivisor CBaseT_base PadicSections.V.riemannRoch_form_divisor K F hF g hg D hD) (hg.1 D).2

theorem exists_const_of_poleDivisorPart_eq_zero {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (hF : IsFunField K F) {x : F} {D : HDiv K F} (hD : IsDivOf K F x D)
    (h0 : PoleDivisorPart D = 0) : ∃ c : K, algebraMap K F c = x := by
  obtain ⟨-, -, -, h1, -⟩ := CBaseT_base K F hF
  have hx : x ∈ LSp (0 : HDiv K F) := (CPMove_mem _ _).2 (poleDivisorDegree_inL_zero hD h0)
  have h1m : (1 : F) ∈ LSp (0 : HDiv K F) := (CPMove_mem _ _).2 (fun V t _ => by simp)
  have hne : (⟨1, h1m⟩ : LSp (0 : HDiv K F)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨x, hx⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [Algebra.algebraMap_eq_smul_one]; exact this

end G
end PadicSections
