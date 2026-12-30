import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.Part11
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IntegralFunctionsConstant
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.FundamentalIdentity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem det_oneAddGenericMatrix_low_coeff_const {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (a : K) (hta : Transcendental ka a) (a₀ : B.HPlace ka K) (pi : B.HPlace ka K → K)
    (hpi : ∀ V, B.IsUnif V (pi V)) (μ s : ℕ) (hog : Og a₀ (a - 1) μ) {m : ℕ} (e : Fin m → K)
    (he : ∀ i, e i ∈ B.LSp (Finsupp.single a₀ (s : ℤ))) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (IntermediateField.adjoin ka ({a} : Set K)) K)
    (α : Fin m →₀ ℕ) (hα : s * α.degree < μ) :
    ∃ κ : ka, algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K
      ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) = algebraMap ka K κ := by
  have hne : a - algebraMap ka K 1 ≠ 0 := by
    intro h0
    exact hta ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp [sub_eq_zero.1 h0]⟩
  obtain ⟨D, hD⟩ := (base_holds ka K hK).2.2.2.2.1 _ hne
  obtain ⟨κ, hκ⟩ := asCst_holds ka K hK _ fun V =>
    det_oneAddGenericMatrix_coeff_mem_place (rationalPlaceBelowZero_of_zerosDegreeEqFinrank zerosDegreeEqFinrank_holds) hK a hta D hD a₀ pi hpi μ s hog e he b V α hα
  exact ⟨κ, hκ.symm⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
