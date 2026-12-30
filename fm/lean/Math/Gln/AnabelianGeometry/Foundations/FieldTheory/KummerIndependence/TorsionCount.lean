import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE

theorem ncard_torsion_pi_three_zmod_le (N M : ℕ) [NeZero N] (hM : 1 ≤ M) :
    {a : Fin 3 → ZMod N | M • a = 0}.ncard ≤ M ^ 3 := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlt : ∀ x : ZMod N, x.val * M / N < M := fun x => by
    rw [Nat.div_lt_iff_lt_mul hN]
    have := ZMod.val_lt x
    calc x.val * M < N * M := Nat.mul_lt_mul_of_pos_right this (by omega)
      _ = M * N := Nat.mul_comm _ _
  let f : (Fin 3 → ZMod N) → (Fin 3 → Fin M) := fun a w => ⟨(a w).val * M / N, hlt (a w)⟩
  have hdvd : ∀ x : ZMod N, M • x = 0 → N ∣ x.val * M := fun x hx => by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ← nsmul_eq_mul]
    exact hx
  have hinj : Set.InjOn f {a : Fin 3 → ZMod N | M • a = 0} := by
    intro a ha b hb hab
    funext w
    have h1 := congrFun hab w
    simp only [f, Fin.mk.injEq] at h1
    have ha' := hdvd (a w) (by simpa using congrFun ha w)
    have hb' := hdvd (b w) (by simpa using congrFun hb w)
    have e1 := Nat.div_mul_cancel ha'
    have e2 := Nat.div_mul_cancel hb'
    have : (a w).val * M = (b w).val * M := by
      rw [← e1, ← e2, h1]
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right (by omega) this)
  calc {a : Fin 3 → ZMod N | M • a = 0}.ncard
      ≤ (Set.univ : Set (Fin 3 → Fin M)).ncard :=
        Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
    _ = M ^ 3 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp

def PicardSUnitPowerIsConstantMulPower : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K], B.IsFunField k K →
    ∀ S : Set (ValuationSubring K), S.Finite → S ⊆ PlacesOverSubfield (K := K) k →
      ∃ h : ℕ, 1 ≤ h ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : K, b ≠ 0 →
        (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) →
        (∀ v ∈ S, ∃ y : K, v.valuation b = v.valuation y ^ N) →
        ∃ (u : K) (κ : k), b ^ h = algebraMap k K κ * u ^ N

def GeometricImageFiniteIndex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (c : F)
    (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ K'' : IntermediateField K' (Cl K'), FiniteDimensional K' K'' →
      ∃ m : ℕ, 1 ≤ m ∧ ∀ s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c,
        (∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) →
        ∃ i, 1 ≤ i ∧ i ≤ m ∧ ∃ g ∈ barPart (K := K') p ⊤, g ∈ K''.fixingSubgroup ∧ th g = s ^ i

def KummerRootsIndependent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (c : F), c ≠ 0 → c ≠ 1 →
    ∀ N : ℕ, 1 ≤ N → Nat.Coprime N p →
      ∀ y : Fin 3 → MaximalSolvablePrimeToPExtension₂ p c, (∀ w, (y w : Cl (RatFunc F)) ^ N = fF c w) → ∀ e : Fin 3 → ℕ,
        (∀ s : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c,
          (∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) →
          ∏ w, ((s (y w) : Cl (RatFunc F)) / y w) ^ e w = 1) → ∀ w, N ∣ e w

end SUnitExceptionalSet
end G
end PadicSections
