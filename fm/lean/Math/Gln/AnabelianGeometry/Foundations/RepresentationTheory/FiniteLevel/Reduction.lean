import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {κ : ℕ} {r : ℕ}
  {E : Type} [AddCommGroup E] [Module (PowerQuotientRing W pW κ) E]

def ReducedLinearCombination (v : Fin r → E) : (Fin r → W) →+ E where
  toFun y := ∑ i, (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (y i) : PowerQuotientRing W pW κ) • v i
  map_zero' := by simp
  map_add' y y' := by simp [add_smul, Finset.sum_add_distrib]

theorem reducedLinearCombination_apply (v : Fin r → E) (y : Fin r → W) :
    ReducedLinearCombination (pW := pW) (κ := κ) v y = ∑ i, (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (y i) : PowerQuotientRing W pW κ) • v i := rfl

theorem reducedLinearCombination_smul (v : Fin r → E) (c : W) (y : Fin r → W) :
    ReducedLinearCombination (pW := pW) (κ := κ) v (c • y) = (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) c : PowerQuotientRing W pW κ) • ReducedLinearCombination (pW := pW) (κ := κ) v y := by
  simp only [reducedLinearCombination_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

theorem reducedLinearCombination_lin {E' : Type} [AddCommGroup E'] [Module (PowerQuotientRing W pW κ) E'] (f : E →ₗ[PowerQuotientRing W pW κ] E')
    (v : Fin r → E) (y : Fin r → W) : f (ReducedLinearCombination (pW := pW) (κ := κ) v y) = ReducedLinearCombination (pW := pW) (κ := κ) (fun i => f (v i)) y := by
  simp [reducedLinearCombination_apply, map_sum, map_smul]

theorem reducedLinearCombination_mat {E' : Type} [AddCommGroup E'] [Module (PowerQuotientRing W pW κ) E'] (f : E →ₗ[PowerQuotientRing W pW κ] E')
    (v : Fin r → E) (v' : Fin r → E') (M : Matrix (Fin r) (Fin r) W)
    (hf : ∀ i, f (v i) = ∑ l, (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (M l i) : PowerQuotientRing W pW κ) • v' l)
    (y : Fin r → W) : f (ReducedLinearCombination (pW := pW) (κ := κ) v y) = ReducedLinearCombination (pW := pW) (κ := κ) v' (M.mulVec y) := by
  rw [reducedLinearCombination_lin]
  simp only [reducedLinearCombination_apply, hf, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, map_sum, map_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

theorem reducedLinearCombination_ker (v : Fin r → E) (hv : LinearIndependent (PowerQuotientRing W pW κ) v) (y : Fin r → W)
    (h : ReducedLinearCombination (pW := pW) (κ := κ) v y = 0) : ∀ i, pW ^ κ ∣ y i := by
  intro i
  have := (Fintype.linearIndependent_iff.mp hv) (fun i => Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (y i)) h i
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  exact this

theorem reducedLinearCombination_eq (v : Fin r → E) (hv : LinearIndependent (PowerQuotientRing W pW κ) v) (y y' : Fin r → W)
    (h : ReducedLinearCombination (pW := pW) (κ := κ) v y = ReducedLinearCombination (pW := pW) (κ := κ) v y') : ∃ z : Fin r → W, y = y' + pW ^ κ • z := by
  have h0 : ReducedLinearCombination (pW := pW) (κ := κ) v (y - y') = 0 := by rw [map_sub, h, sub_self]
  have := reducedLinearCombination_ker v hv _ h0
  choose z hz using this
  refine ⟨z, funext fun i => ?_⟩
  have := hz i
  simp only [Pi.sub_apply] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← this]
  ring

theorem reducedLinearCombination_surj (b : Module.Basis (Fin r) (PowerQuotientRing W pW κ) E) (x : E) :
    ∃ y : Fin r → W, ReducedLinearCombination (pW := pW) (κ := κ) (fun i => b i) y = x := by
  choose y hy using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {pW ^ κ}) (b.repr x i)
  refine ⟨y, ?_⟩
  rw [reducedLinearCombination_apply]
  simp only [hy]
  exact b.sum_repr x

end

end Hzk
end G
end PadicSections
