import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem exists_eq_const_of_forall_place_mem {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    (hF : IsFunField K L) (x : L) (hx : ∀ P : HPlace K L, x ∈ P.1) :
    ∃ z : K, x = algebraMap K L z := by
  obtain ⟨-, -, -, h1, -⟩ := PadicSections.V.CBaseT_base K L hF
  have hin : ∀ y : L, (∀ P : HPlace K L, y ∈ P.1) → y ∈ LSp (0 : HDiv K L) := by
    intro y hy
    refine Submodule.subset_span ?_
    intro V t _
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff y).2 (hy V)
  have h1m : (1 : L) ∈ LSp (0 : HDiv K L) := hin 1 (fun P => P.1.one_mem)
  have hne : (⟨1, h1m⟩ : LSp (0 : HDiv K L)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨x, hin x hx⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

end PadicSections.G.LocalCurveModels
