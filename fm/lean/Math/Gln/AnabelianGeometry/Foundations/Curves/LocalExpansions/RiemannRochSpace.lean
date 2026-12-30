import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.FrobeniusRoot

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace RiemannRochExpansionNonneg

open FunctionFieldLFunctionRoots

theorem riemannRochSpace_le_ring {ka K : Type} [Field ka] [Field K] [Algebra ka K] (D : B.HDiv ka K) (V : B.HPlace ka K)
    (t : K) (ht : B.IsUnif V t) (hV : D V = 0) : B.LSp D ≤ V.ring := by
  unfold B.LSp
  rw [Submodule.span_le]
  intro f hf
  have h := hf V t ht
  rw [hV, neg_zero, zpow_zero] at h
  exact (V.1.valuation_le_one_iff f).1 h


theorem alg_nonneg {k : Type} [Field k] (a : k) : 0 ≤ (algebraMap k (HahnSeries ℚ k) a).orderTop := by
  rw [← FrobeniusRoot.nn_iff]
  intro r hr
  rw [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  have : (0 : ℚ) ≤ r := by rw [← hn]; simp
  linarith

theorem th_nonneg {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    [Field L] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (Dd : DualNodeData k L T.m)
    (p b : ℕ) (hT : T.IsBoundedTestData p b) (hD : DualNodeData.IsCompatibleDualData T c Dd) (E : B.HDiv ka K) (hE : E T.z = 0) (E' : B.HDiv k L)
    (hsp : B.LSp E' = Submodule.span k (algebraMap K L '' (B.LSp E : Set K)))
    (y : L) (hy : y ∈ B.LSp E') : 0 ≤ (Dd.θ y).orderTop := by
  rw [hsp] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [hD.2.1]
    exact hT.2.2.2.2.2.2.2.2.1 w (riemannRochSpace_le_ring E T.z _ (hT.2.2.1 T.z) hE hw)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact le_trans (le_min hx hy) (HahnSeries.min_orderTop_le_orderTop_add)
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.orderTop_mul]
    exact add_nonneg (alg_nonneg a) hx

end RiemannRochExpansionNonneg
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
