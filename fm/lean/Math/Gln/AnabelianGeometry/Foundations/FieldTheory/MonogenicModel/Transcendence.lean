import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem finiteDimensional_adjoin_of_isSeparable₂ {k M : Type} [Field k] [Field M] [Algebra k M] (hM : B.IsFunField k M)
    (y : M) (hsep : Algebra.IsSeparable (IntermediateField.adjoin k {y}) M) :
    FiniteDimensional (IntermediateField.adjoin k {y}) M := by
  classical
  set L := IntermediateField.adjoin k {y}
  obtain ⟨S, hS⟩ := hM.1
  have hle : IntermediateField.adjoin k (S : Set M) ≤
      (IntermediateField.adjoin L (S : Set M)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin L (S : Set M) hx
  have htop : IntermediateField.adjoin L (S : Set M) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k), eq_top_iff, ← hS]
    exact hle
  have : FiniteDimensional L (IntermediateField.adjoin L (S : Set M)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsSeparable.isSeparable L x).isIntegral)
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := L) (E := M)).toLinearEquiv.finiteDimensional

theorem exists_ringHom_constants_lift {k k3 M : Type} [Field k] [Field k3] [Field M] [Algebra k3 M]
    [Finite k] (hM : B.IsFunField k3 M) (ψ : k →+* M) :
    ∃ φ : k →+* k3, ∀ c, algebraMap k3 M (φ c) = ψ c := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have hr : ∀ c : k, ψ c ∈ (algebraMap k3 M).range := by
    intro c
    apply hM.2.2
    refine ⟨X ^ Fintype.card k - X, FiniteField.X_pow_card_sub_X_ne_zero k3 Fintype.one_lt_card, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, ← map_pow, FiniteField.pow_card, sub_self]
  let f := algebraMap k3 M
  let e : k3 ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => f.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (ψ.codRestrict f.range hr), fun c => ?_⟩
  have h1 : f (e.symm ⟨ψ c, hr c⟩) = ((e (e.symm ⟨ψ c, hr c⟩) : f.range) : M) := rfl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  change f (e.symm ⟨ψ c, hr c⟩) = ψ c
  rw [h1, RingEquiv.apply_symm_apply]

theorem ne_zero_and_pow_ne_one_of_transcendental {k M : Type} [Field k] [Field M] [Algebra k M] (y : M)
    (hy : Transcendental k y) : y ≠ 0 ∧ ∀ m : ℕ, 1 ≤ m → y ^ m ≠ 1 := by
  refine ⟨fun h => hy ⟨X, X_ne_zero, by simp [h]⟩, fun m hm h => hy ?_⟩
  refine ⟨X ^ m - C 1, X_pow_sub_C_ne_zero (by omega) 1, by simp [h]⟩

theorem transcendental_of_pow_ne_one {k3 M : Type} [Field k3] [Field M] [Algebra k3 M] [Finite k3] (y : M)
    (h0 : y ≠ 0) (hm : ∀ m : ℕ, 1 ≤ m → y ^ m ≠ 1) : Transcendental k3 y := by
  classical
  intro halg
  have hint : IsIntegral k3 y := halg.isIntegral
  have : FiniteDimensional k3 (IntermediateField.adjoin k3 {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin k3 {y}) := Module.finite_of_finite k3
  have : Fintype (IntermediateField.adjoin k3 {y}) := Fintype.ofFinite _
  set z : IntermediateField.adjoin k3 {y} := ⟨y, IntermediateField.mem_adjoin_simple_self k3 y⟩
  have hz : z ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have h1 := FiniteField.pow_card_sub_one_eq_one z hz
  have h2 : 2 ≤ Fintype.card (IntermediateField.adjoin k3 {y}) := Fintype.one_lt_card
  apply hm (Fintype.card (IntermediateField.adjoin k3 {y}) - 1) (by omega)
  have := congrArg Subtype.val h1
  simpa [z] using this

end KummerReductionSourceData
end G
end PadicSections
