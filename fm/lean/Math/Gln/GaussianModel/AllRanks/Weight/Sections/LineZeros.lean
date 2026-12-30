import Gln.GaussianModel.AllRanks.Weight.Sections.Zeros
import Gln.GaussianModel.AllRanks.Line.PointAtInfinity

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Sections

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} [C.IsAdditive]
  {v : C.Var} {ε : ℝ}

theorem stableZeros_kernel_at_infinity (top : ∀ ⦃ι : Type⦄ [Finite ι] (A : Ω.Sub ι), v.field A) (ψ : Profile G) (p : 0 < ε) :
    ∀ᶠ α in thin G, ∀ T ∈ v.frames, ψ.mass + α.mass ≤ T.width → StableZeros v (T.K 0) (T.K (α.about v.pt)) (C.KernelAtInfinity T ψ.mass) (ψ.mass - ε) ψ.mass := by
  filter_upwards [stableZeros_point top ψ p] with α h T t w
  refine h T t w v.infty _ v.fixes_infty (v.infty_K t ψ) (Curve.Ground.const_kernelAtInfty t _) (eq_of_le_of_rk_le (sup_le (T.K_le _) (Curve.kernelAtInfty_le t.1 _)) ?_)
  have a := α.mass_nonneg
  have b := ψ.mass_nonneg
  have u := rk_sup_add_inf (T.K (α.about v.pt)) (C.KernelAtInfinity T ψ.mass)
  rw [Curve.rk_K_inf_kernelAtInfty t.1 _ b, Curve.rk_kernelAtInfty t.1 b, T.rk_K, show (α.about v.pt).mass = α.mass by simp, max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith)] at u
  rw [T.rk_K, Divisor.mass_zero, max_eq_left (by linarith)]
  linarith

end Grand
