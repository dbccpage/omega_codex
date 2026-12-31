import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial IntermediateField

theorem mem_kO_iff_isAlgebraic {p : ℕ} [Fact p.Prime] {kk Om : Type} [Field kk] [Finite kk] [CharP kk p]
    [Field Om] [Algebra kk Om] (x : Om) : x ∈ kO Om p ↔ IsAlgebraic kk x := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨n, hn, h⟩
    haveI := Fintype.ofFinite kk
    refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero kk (by omega) hp.one_lt, ?_⟩
    simp [h]
  · intro hx
    have hi : IsIntegral kk x := hx.isIntegral
    haveI := IntermediateField.adjoin.finiteDimensional hi
    haveI : Finite kk⟮x⟯ := Module.finite_of_finite kk
    letI := Fintype.ofFinite kk⟮x⟯
    haveI : CharP kk⟮x⟯ p := charP_of_injective_algebraMap (algebraMap kk _).injective p
    obtain ⟨m, -, hcard⟩ := FiniteField.card kk⟮x⟯ p
    refine ⟨m, m.pos, ?_⟩
    have h1 := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self kk x⟩ : kk⟮x⟯)
    rw [hcard] at h1
    exact congrArg Subtype.val h1

theorem exists_isConstantsRingBijection (p : ℕ) [Fact p.Prime] (kk K Om : Type) [Field kk] [Finite kk] [CharP kk p]
    [Field K] [Algebra kk K] [Field Om] [Algebra K Om] [IsAlgClosed Om] :
    ∃ ep : Om → AlgebraicClosure kk, IsConstantsRingBijection p kk Om ep ∧
      ∀ x : kk, ep (algebraMap K Om (algebraMap kk K x)) = algebraMap kk (AlgebraicClosure kk) x := by
  classical
  letI : Algebra kk Om := ((algebraMap K Om).comp (algebraMap kk K)).toAlgebra
  let A := algebraicClosure kk Om
  let e : A ≃ₐ[kk] AlgebraicClosure kk := IsAlgClosure.equiv kk A (AlgebraicClosure kk)
  have hA : ∀ x : Om, x ∈ kO Om p ↔ x ∈ A := fun x =>
    (mem_kO_iff_isAlgebraic x).trans mem_algebraicClosure_iff.symm
  refine ⟨fun x => if h : x ∈ A then e ⟨x, h⟩ else 0, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x _; trivial
  · intro x hx y hy hxy
    have hx' := (hA x).1 hx
    have hy' := (hA y).1 hy
    simp only [hx', hy', dif_pos] at hxy
    exact congrArg Subtype.val (e.injective hxy)
  · intro z _
    obtain ⟨⟨x, hx⟩, rfl⟩ := e.surjective z
    exact ⟨x, (hA x).2 hx, by simp [hx]⟩
  · have h1 : (1 : Om) ∈ A := one_mem A
    simp only [h1, dif_pos]
    rw [show (⟨1, h1⟩ : A) = 1 from rfl, map_one]
  · intro x hx y hy
    have hx' := (hA x).1 hx
    have hy' := (hA y).1 hy
    have hs : x + y ∈ A := add_mem hx' hy'
    have hm : x * y ∈ A := mul_mem hx' hy'
    simp only [hx', hy', hs, hm, dif_pos]
    exact ⟨by rw [show (⟨x + y, hs⟩ : A) = ⟨x, hx'⟩ + ⟨y, hy'⟩ from rfl, map_add],
      by rw [show (⟨x * y, hm⟩ : A) = ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, map_mul]⟩
  · intro x
    have hx : algebraMap K Om (algebraMap kk K x) ∈ A := by
      have : algebraMap K Om (algebraMap kk K x) = algebraMap kk Om x := rfl
      rw [this]; exact (algebraMap kk A x).2
    simp only [hx, dif_pos]
    have : (⟨algebraMap K Om (algebraMap kk K x), hx⟩ : A) = algebraMap kk A x := rfl
    rw [this, e.commutes]

end LFunctionModPrime
end G
end PadicSections
