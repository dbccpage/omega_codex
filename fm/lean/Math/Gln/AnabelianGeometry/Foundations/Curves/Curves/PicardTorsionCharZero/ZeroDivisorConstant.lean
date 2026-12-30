import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.AlgebraicNumbersStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionClasses.KummerRoots

namespace PadicSections
namespace K

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem RC0LowA_div {x y : F} {D : B.HDiv k F} (hx : B.IsDivOf k F x D) (hy : B.IsDivOf k F y D) :
    B.IsDivOf k F (x / y) 0 := fun V t ht => by
  rw [map_div₀, hx V t ht, hy V t ht, div_self (zpow_ne_zero _ (B.Voc_unif_ne_zero V ht)),
    Finsupp.zero_apply, zpow_zero]

theorem RC0LowA_mem {x : F} (hx : B.IsDivOf k F x 0) : x ∈ B.LSp (0 : B.HDiv k F) := by
  refine Submodule.subset_span ?_
  intro V t ht
  rw [hx V t ht, Finsupp.zero_apply, neg_zero]

theorem RC0LowA_const [IsAlgClosed k] (h : B.IsFunField k F) {x : F} (hx : B.IsDivOf k F x 0) :
    ∃ c : k, x = algebraMap k F c := by
  have hfin : Module.finrank k (B.LSp (0 : B.HDiv k F)) = 1 := (V.CBaseT_base k F h).2.2.2.1
  have h1 : (1 : F) ∈ B.LSp (0 : B.HDiv k F) := RC0LowA_mem (fun V t ht => by simp)
  have hne : (⟨1, h1⟩ : B.LSp (0 : B.HDiv k F)) ≠ 0 := by
    intro e
    exact one_ne_zero (congrArg Subtype.val e)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hfin ⟨x, RC0LowA_mem hx⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

end

end K
end PadicSections
