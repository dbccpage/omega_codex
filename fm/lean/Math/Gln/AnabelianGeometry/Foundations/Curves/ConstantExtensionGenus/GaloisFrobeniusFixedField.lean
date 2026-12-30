import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.FiniteSubfields
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem exists_frobenius_constantFieldCompositum (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) :
    ∃ φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K, ∀ y : ConstantFieldCompositum₃ ka K,
      (∃ n : ℕ, 1 ≤ n ∧ y ^ (Nat.card ka ^ n) = y) → φ y = y ^ Nat.card ka := by
  have := isGalois_constantFieldCompositum ka K
  exact exists_algEquiv_frobenius_on_constants hK

variable {ka K}

theorem constExt_frobenius_pow_apply (φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K)
    (hφ : ∀ y : ConstantFieldCompositum₃ ka K, (∃ n : ℕ, 1 ≤ n ∧ y ^ (Nat.card ka ^ n) = y) → φ y = y ^ Nat.card ka)
    (n : ℕ) (y : ConstantFieldCompositum₃ ka K) (hy : ∃ m : ℕ, 1 ≤ m ∧ y ^ (Nat.card ka ^ m) = y) :
    (φ ^ n) y = y ^ (Nat.card ka ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hφ y hy, map_pow, ih, ← pow_mul, ← pow_succ]

theorem constExt_algEquiv_pow_apply_of_fixed (φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K) (y : ConstantFieldCompositum₃ ka K) (hy : φ y = y) (n : ℕ) :
    (φ ^ n) y = y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]

theorem exists_pow_card_pow_eq_self_of_subset_constSet (T : Finset (AlgebraicClosure K))
    (hT : (T : Set (AlgebraicClosure K)) ⊆ constSet ka (AlgebraicClosure K)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ t ∈ T, t ^ (Nat.card ka ^ N) = t := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert a T ha ih =>
    have hT' : (T : Set (AlgebraicClosure K)) ⊆ constSet ka (AlgebraicClosure K) := fun x hx =>
      hT (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
    obtain ⟨N, hN1, hN⟩ := ih hT'
    obtain ⟨m, hm1, hm⟩ := hT (Finset.mem_coe.2 (Finset.mem_insert_self a T))
    refine ⟨m * N, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact pow_pow_mul_eq_self_of_pow_pow_eq_self₅ _ m t hm N
    · rw [mul_comm]; exact pow_pow_mul_eq_self_of_pow_pow_eq_self₅ _ N t (hN t ht) m

theorem mem_range_algebraMap_of_frobenius_fixed (φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K)
    (hφ : ∀ y : ConstantFieldCompositum₃ ka K, (∃ n : ℕ, 1 ≤ n ∧ y ^ (Nat.card ka ^ n) = y) → φ y = y ^ Nat.card ka)
    (y : ConstantFieldCompositum₃ ka K) (hy : φ y = y) : y ∈ Set.range (algebraMap K (ConstantFieldCompositum₃ ka K)) := by
  classical
  have := isGalois_constantFieldCompositum ka K
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  have hy0 : (y : AlgebraicClosure K) ∈
      IntermediateField.adjoin K (constSet ka (AlgebraicClosure K)) := y.2
  obtain ⟨T, hT, hyT⟩ := IntermediateField.exists_finset_of_mem_adjoin hy0
  obtain ⟨N, hN1, hNT⟩ := exists_pow_card_pow_eq_self_of_subset_constSet T hT
  letI := Fintype.ofFinite ka
  have := finite_frobeniusFixedField ka K N hN1
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow ka (FrobeniusFixedField ka K N)).2
    (FrobeniusFixedRestrict ka K N hN1 σ)
  have hσ : ∀ x : FrobeniusFixedField ka K N, (σ (FrobeniusFixedInclusion ka K N hN1 x) : AlgebraicClosure K) =
      (x : AlgebraicClosure K) ^ (Nat.card ka ^ n.1) := by
    intro x
    rw [← frobeniusFixedRestrict_apply, ← hn]
    have e : ((FiniteField.frobeniusAlgHom ka (FrobeniusFixedField ka K N)) ^ n.1) x =
        x ^ (Fintype.card ka ^ n.1) := by
      rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
    rw [e, SubmonoidClass.coe_pow, Nat.card_eq_fintype_card]
  have key : ∀ z (hz : z ∈ IntermediateField.adjoin K (T : Set (AlgebraicClosure K))),
      ∃ h : z ∈ ConstantFieldCompositum₃ ka K, (σ ⟨z, h⟩ : AlgebraicClosure K) = ((φ ^ n.1) ⟨z, h⟩ : AlgebraicClosure K) := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      have h := mem_constExt_of_mem_constSet ka K x (hT hx)
      refine ⟨h, ?_⟩
      have hxF : x ∈ FrobeniusFixedField ka K N := hNT x hx
      have e0 : (⟨x, h⟩ : ConstantFieldCompositum₃ ka K) = FrobeniusFixedInclusion ka K N hN1 ⟨x, hxF⟩ := rfl
      have hpow : (⟨x, h⟩ : ConstantFieldCompositum₃ ka K) ^ (Nat.card ka ^ N) = ⟨x, h⟩ :=
        Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hxF)
      rw [constExt_frobenius_pow_apply φ hφ n.1 _ ⟨N, hN1, hpow⟩, e0, hσ, SubmonoidClass.coe_pow]
      rfl
    | algebraMap c =>
      refine ⟨IntermediateField.algebraMap_mem _ c, ?_⟩
      have e0 : (⟨algebraMap K (AlgebraicClosure K) c, IntermediateField.algebraMap_mem _ c⟩ :
          ConstantFieldCompositum₃ ka K) = algebraMap K (ConstantFieldCompositum₃ ka K) c := rfl
      rw [e0, σ.commutes, AlgEquiv.commutes]
    | add x y hx hy ihx ihy =>
      obtain ⟨hx', ex⟩ := ihx
      obtain ⟨hy', ey⟩ := ihy
      refine ⟨add_mem hx' hy', ?_⟩
      have e0 : (⟨x + y, add_mem hx' hy'⟩ : ConstantFieldCompositum₃ ka K) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e0, map_add, map_add, IntermediateField.coe_add, IntermediateField.coe_add, ex, ey]
    | inv x hx ih =>
      obtain ⟨hx', ex⟩ := ih
      refine ⟨inv_mem hx', ?_⟩
      have e0 : (⟨x⁻¹, inv_mem hx'⟩ : ConstantFieldCompositum₃ ka K) = (⟨x, hx'⟩ : ConstantFieldCompositum₃ ka K)⁻¹ := rfl
      rw [e0, map_inv₀, map_inv₀, IntermediateField.coe_inv, IntermediateField.coe_inv, ex]
    | mul x y hx hy ihx ihy =>
      obtain ⟨hx', ex⟩ := ihx
      obtain ⟨hy', ey⟩ := ihy
      refine ⟨mul_mem hx' hy', ?_⟩
      have e0 : (⟨x * y, mul_mem hx' hy'⟩ : ConstantFieldCompositum₃ ka K) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [e0, map_mul, map_mul, IntermediateField.coe_mul, IntermediateField.coe_mul, ex, ey]
  obtain ⟨h, e⟩ := key _ hyT
  have : (⟨(y : AlgebraicClosure K), h⟩ : ConstantFieldCompositum₃ ka K) = y := rfl
  rw [this] at e
  apply Subtype.ext
  rw [e, constExt_algEquiv_pow_apply_of_fixed φ y hy]

end

end G
end PadicSections

end
