import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.EffectiveRepresentative

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace SquareFunctionDegree

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem div_sq {f : F} {D : HDiv k F} (h : IsDivOf k F f D) : IsDivOf k F (f ^ 2) (2 • D) := by
  intro V t ht
  have e : ((2 • D : HDiv k F) V) = 2 * D V := by simp
  rw [e, map_pow, h V t ht, ← zpow_natCast, ← zpow_mul, mul_comm]
  norm_num

theorem pole_two (D : HDiv k F) : O.DivisorPolePart₂ (2 • D) = 2 • O.DivisorPolePart₂ D := by
  ext V
  simp only [O.DivisorPolePart₂, Finsupp.mapRange_apply, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast
  omega

theorem deg_two (X : HDiv k F) : (2 • X).deg = 2 * X.deg := by
  change degHom k F (2 • X) = 2 * degHom k F X
  rw [map_nsmul, nsmul_eq_mul]
  push_cast; ring

theorem trans_sq {f : F} (hf : Transcendental k f) : Transcendental k (f ^ 2) := by
  intro h
  exact hf (IsAlgebraic.of_pow (by norm_num) h)

theorem finrank_sq [IsAlgClosed k] (hF : IsFunField k F) {f : F} (hf : Transcendental k f) :
    FiniteDimensional (IntermediateField.adjoin k {f ^ 2}) F ∧
      Module.finrank (IntermediateField.adjoin k {f ^ 2}) F =
        2 * Module.finrank (IntermediateField.adjoin k {f}) F := by
  obtain ⟨⟨Df, hDf⟩, h⟩ := K.poleDegreeEqFieldDegree_holds k F hF f hf
  obtain ⟨-, heq⟩ := h Df hDf
  obtain ⟨-, h'⟩ := K.poleDegreeEqFieldDegree_holds k F hF (f ^ 2) (trans_sq hf)
  obtain ⟨hfd2, heq2⟩ := h' (2 • Df) (div_sq hDf)
  refine ⟨hfd2, ?_⟩
  rw [pole_two, deg_two, ← heq] at heq2
  exact_mod_cast heq2

end SquareFunctionDegree

end PadicSections.G.Mv
