import Gln.AnabelianGeometry.Foundations.MagnusExpansion.NormalWordSpan

namespace PadicSections
namespace MagnusFiltration
namespace TruncatedWordAction

open Classical WordCoefficientFiltration FirstLetterOperator NilpotentLetterRelator NormalWordSpanning

variable {g : ℕ} (n p w : ℕ)

def WeightFiltrationStep : Submodule ℤ (FreeAlgebra ℤ (SL (g + 1))) where
  carrier := {c | HasCoeffWeightGe p w n c}
  add_mem' := fun ha hb => hasCoeffWeightGe_add ha hb
  zero_mem' := fun e => by rw [wordCoeff_zero₄]; exact dvd_zero _
  smul_mem' := fun r _ hc => hasCoeffWeightGe_smul r hc

theorem hJ (a : SL (g + 1)) : WeightFiltrationStep (g := g) n p w ≤ (WeightFiltrationStep n p w).comap (Lop g n a) :=
  fun _ hc => hasCoeffWeightGe_mono (Lop_raise g n p w n a hc) (Nat.le_add_right _ _)

noncomputable def Qop (a : SL (g + 1)) : Module.End ℤ (FreeAlgebra ℤ (SL (g + 1)) ⧸ WeightFiltrationStep (g := g) n p w) :=
  (WeightFiltrationStep n p w).mapQ (WeightFiltrationStep n p w) (Lop g n a) (hJ n p w a)

noncomputable def Phi : FreeAlgebra ℤ (SL (g + 1)) →ₐ[ℤ]
    Module.End ℤ (FreeAlgebra ℤ (SL (g + 1)) ⧸ WeightFiltrationStep (g := g) n p w) :=
  FreeAlgebra.lift ℤ (Qop n p w)

theorem inter (d : FreeAlgebra ℤ (SL (g + 1))) :
    ∀ c, Phi n p w d ((WeightFiltrationStep n p w).mkQ c) = (WeightFiltrationStep n p w).mkQ (phi g n d c) := by
  induction d using FreeAlgebra.induction with
  | grade0 r =>
    intro c
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | grade1 a =>
    intro c
    rw [Phi, FreeAlgebra.lift_ι_apply, phi_iota, Qop, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.mkQ_apply]
  | mul x y hx hy => intro c; rw [map_mul, Module.End.mul_apply, hy, hx, map_mul, Module.End.mul_apply]
  | add x y hx hy => intro c; rw [map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, map_add]

theorem Phi_eq {d d' : FreeAlgebra ℤ (SL (g + 1))} (h : phi g n d = phi g n d') :
    Phi n p w d = Phi n p w d' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inter, inter, h]

theorem Phi_zero {d : FreeAlgebra ℤ (SL (g + 1))} (h : ∀ c, HasCoeffWeightGe p w n (phi g n d c)) :
    Phi n p w d = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inter, LinearMap.zero_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h c

theorem phi_pow_mul_freeAlgebraWord_eq_zero {k : ℕ} {e : List (SL (g + 1))} (h : n ≤ k + w * e.length) :
    Phi n p w ((p : FreeAlgebra ℤ (SL (g + 1))) ^ k * freeAlgebraWord e) = 0 := by
  refine Phi_zero n p w fun c => ?_
  rw [show (p : FreeAlgebra ℤ (SL (g + 1))) ^ k = (((p : ℤ) ^ k : ℤ) : FreeAlgebra ℤ (SL (g + 1))) by
    push_cast; rfl]
  rw [map_mul, map_intCast, Module.End.mul_apply, Module.End.intCast_apply]
  exact hasCoeffWeightGe_mono (hasCoeffWeightGe_pow_smul k (phi_freeAlgebraWord_raise g n p w e 0 c (hasCoeffWeightGe_zero_level p w c)))
    (by omega)


theorem phi_S {d : FreeAlgebra ℤ (SL (g + 1))} (hd : d ∈ RemainingLettersSubalgebra g) : ∀ c, phi g n d c = d * c := by
  induction hd using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro c
    rw [phi_iota, Lop_ne g n (fun h => ha (by rw [h]; rfl))]
  | algebraMap r =>
    intro c
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Algebra.smul_def r c
  | add x y _ _ hx hy => intro c; rw [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | mul x y _ _ hx hy => intro c; rw [map_mul, Module.End.mul_apply, hy, hx, mul_assoc]

theorem phi_swap : phi g n ((1 + FreeAlgebra.ι ℤ (ay g)) * (1 + FreeAlgebra.ι ℤ (ax g))) =
    phi g n (TailCommutatorProduct g n * ((1 + FreeAlgebra.ι ℤ (ax g)) * (1 + FreeAlgebra.ι ℤ (ay g)))) := by
  refine LinearMap.ext fun m => ?_
  have hk := key g n m
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, phi_S n (Cr_mem_remainingLettersSubalgebra g n)]
  simp only [map_mul, Module.End.mul_apply, map_add, map_one, LinearMap.add_apply, Module.End.one_apply, phi_iota, lop_ay_eq_letterOperator,
    Lop_ne g n (letterX_ne_letterY g)]
  have e2 : TailCommutatorProduct g n * (1 + FreeAlgebra.ι ℤ (ax g)) * (m + LetterOperator₂ g n m) =
      TailCommutatorProduct g n * (m + FreeAlgebra.ι ℤ (ax g) * m + (LetterOperator₂ g n m + FreeAlgebra.ι ℤ (ax g) * LetterOperator₂ g n m)) := by
    noncomm_ring
  rw [e2] at hk
  rw [← hk]
  abel

end TruncatedWordAction
end MagnusFiltration
end PadicSections
