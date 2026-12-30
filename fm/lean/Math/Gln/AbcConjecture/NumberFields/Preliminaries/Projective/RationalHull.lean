module
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.FiniteStability

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace AbcNumberFields.Projective

variable (B K : Type) [CommRing B] [Field K] [CharZero K] [Algebra B K]

def rationalHull : Subalgebra B K := Algebra.adjoin B (Set.range fun n : ℕ => (n : K)⁻¹)

omit [CharZero K] in
theorem ratCast_mem_rationalHull (q : ℚ) : (q : K) ∈ rationalHull B K := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ q.num) (Algebra.subset_adjoin ⟨q.den, rfl⟩)

theorem mem_rationalHull_iff {x : K} :
    x ∈ rationalHull B K ↔ ∃ (n : ℕ) (b : B), 0 < n ∧ n * x = algebraMap B K b := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨1, 0, one_pos, by simp⟩
      · exact ⟨n, 1, hn, by rw [map_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]⟩
    | algebraMap b => exact ⟨1, b, one_pos, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, a, hm, ha⟩ := hx
      obtain ⟨n, b, hn, hb⟩ := hy
      refine ⟨m * n, n * a + m * b, Nat.mul_pos hm hn, ?_⟩
      rw [Nat.cast_mul, map_add, map_mul, map_mul, map_natCast, map_natCast, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨m, a, hm, ha⟩ := hx
      obtain ⟨n, b, hn, hb⟩ := hy
      refine ⟨m * n, a * b, Nat.mul_pos hm hn, ?_⟩
      rw [Nat.cast_mul, map_mul, ← ha, ← hb]
      ring
  · rintro ⟨n, b, hn, h⟩
    have hx : x = algebraMap B K b * (n : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_comm, h]
    rw [hx]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin ⟨n, rfl⟩)

instance : Algebra ℚ (rationalHull B K) :=
  ((Rat.castHom K).codRestrict (rationalHull B K).toSubring (ratCast_mem_rationalHull B K)).toAlgebra

instance : IsScalarTower ℚ (rationalHull B K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance isLocalization_rationalHull [FaithfulSMul B K] :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) (rationalHull B K) where
  map_units := by
    rintro ⟨_, z, hz, rfl⟩
    have hz0 : (z : K) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz)
    refine IsUnit.of_mul_eq_one
      (⟨((z : ℚ)⁻¹ : ℚ), ratCast_mem_rationalHull B K _⟩ : rationalHull B K) (Subtype.ext ?_)
    simp [hz0]
  surj := by
    rintro ⟨x, hx⟩
    obtain ⟨n, b, hn, h⟩ := (mem_rationalHull_iff B K).mp hx
    refine ⟨⟨b, ⟨algebraMap ℤ B n, n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne'), rfl⟩⟩,
      Subtype.ext ?_⟩
    simp [← h, mul_comm]
  exists_of_eq := by
    intro x y h
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact FaithfulSMul.algebraMap_injective B K (congrArg Subtype.val h)

instance finiteType_rationalHull [Algebra.FiniteType ℤ B] : Algebra.FiniteType ℚ (rationalHull B K) := by
  let f : ℚ ⊗[ℤ] B →ₐ[ℚ] rationalHull B K := Algebra.TensorProduct.lift (Algebra.ofId ℚ _)
    (algebraMap B (rationalHull B K)).toIntAlgHom fun _ _ => Commute.all _ _
  refine Algebra.FiniteType.of_surjective f ?_
  rintro ⟨x, hx⟩
  obtain ⟨n, b, hn, h⟩ := (mem_rationalHull_iff B K).mp hx
  refine ⟨(n : ℚ)⁻¹ ⊗ₜ b, Subtype.ext ?_⟩
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [f, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, RingHom.toIntAlgHom_apply,
    Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← h]
  change (((n : ℚ)⁻¹ : ℚ) : K) * _ = _
  rw [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ hn']

end AbcNumberFields.Projective
