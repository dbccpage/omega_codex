import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.FiniteDimension

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

def DivisorPosPart₃ (D : HDiv E FE) : HDiv E FE := Finsupp.mapRange (fun n => max n 0) (by simp) D

theorem divisorPosPart₃_apply (D : HDiv E FE) (V : HPlace E FE) : DivisorPosPart₃ D V = max (D V) 0 := by
  simp [DivisorPosPart₃]

theorem divisorPosPart₃_nonneg (D : HDiv E FE) : 0 ≤ DivisorPosPart₃ D :=
  Finsupp.le_def.2 fun V => by simp [DivisorPosPart₃]

theorem divisorPosPart₃_sub (D : HDiv E FE) : DivisorPosPart₃ D - DivisorPosPart₃ (-D) = D := by
  ext V
  simp only [Finsupp.coe_sub, Pi.sub_apply, divisorPosPart₃_apply, Finsupp.coe_neg, Pi.neg_apply]
  omega

theorem mem_riemannRochSpace_poleDivisor {f : FE} {Df : HDiv E FE} (h : IsDivOf E FE f Df) :
    InL (DivisorPosPart₃ (-Df)) f :=
  InL_of_le h (Finsupp.le_def.2 fun V => by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, divisorPosPart₃_apply,
      Finsupp.coe_neg, Pi.neg_apply]
    omega)

theorem divisor_deg_nsmul₄ (n : ℕ) (P : HDiv E FE) : HDiv.deg (n • P) = n * HDiv.deg P := by
  have h : (degHom E FE) (n • P) = n • (degHom E FE) P := map_nsmul _ n P
  rw [nsmul_eq_mul] at h
  exact h

theorem pow_mem_riemannRochSpace_nsmul {x : FE} {P : HDiv E FE} (hx : InL P x) (j : ℕ) : InL (j • P) (x ^ j) := by
  induction j with
  | zero => rw [zero_nsmul, pow_zero]; exact one_InL le_rfl
  | succ j ih => rw [pow_succ, succ_nsmul']; exact CPMove_mul_mem ih hx

theorem linearIndependent_pow_of_transcendental₂ {x : FE} (hx : Transcendental E x) (l : ℕ) :
    LinearIndependent E (fun j : Fin (l + 1) => x ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hp : Polynomial.aeval x (∑ k : Fin (l + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) = 0 := by
    simpa [Algebra.smul_def] using hc
  have h0 : (∑ k : Fin (l + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) = 0 := by
    by_contra hne
    exact hx ⟨_, hne, hp⟩
  have := congrArg (Polynomial.coeff · (j : ℕ)) h0
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
    using this

end H
end PadicSections
