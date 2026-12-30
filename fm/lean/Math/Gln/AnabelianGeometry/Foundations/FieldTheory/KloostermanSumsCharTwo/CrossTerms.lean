import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KloostermanSumsCharTwo.FiniteFieldSum
import Gln.AnabelianGeometry.Foundations.FieldTheory.KloostermanSumsCharTwo.Orthogonality
import Gln.AnabelianGeometry.Foundations.FieldTheory.KloostermanSumsCharTwo.ResidueModTwo

namespace PadicSections
namespace G

open Finset

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  (PP : ValuationSubring (AlgebraicClosure ℚ))
  [Algebra (ZMod 2) (IsLocalRing.ResidueField PP)]
  (τ : F →ₐ[ZMod 2] IsLocalRing.ResidueField PP)

noncomputable def TeichmullerTraceCrossTerm (t x : F) : PP :=
  TraceCrossPoly64 (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) +
    TraceCrossPoly64 (InvTeichmullerCharacter PP τ.toRingHom (t * x⁻¹)⁻¹) +
    TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) *
      TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom (t * x⁻¹)⁻¹)

theorem residue_invTeichmullerCharacter_inv (x : F) :
    IsLocalRing.residue PP (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) = τ x := by
  rw [residue_invTeichmullerCharacter]; simp [map_inv₀]

theorem residue_tracePoly64_add_eq_trace (hq : Fintype.card F = 64) (t x : F) :
    IsLocalRing.residue PP (TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) +
      TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom (t * x⁻¹)⁻¹)) =
      (((Algebra.trace (ZMod 2) F (x + t * x⁻¹)).val : ℕ) : IsLocalRing.ResidueField PP) := by
  have hs : ∀ y : F, TracePoly64 (τ y) = τ (TracePoly64 y) := fun y => (map_tracePoly64 τ.toRingHom y).symm
  rw [map_add, map_tracePoly64, map_tracePoly64, residue_invTeichmullerCharacter_inv, residue_invTeichmullerCharacter_inv, hs, hs,
    ← algebraMap_trace_eq_tracePoly64 hq, ← algebraMap_trace_eq_tracePoly64 hq]
  have h1 : ∀ a : ZMod 2, τ (algebraMap (ZMod 2) F a) = ((a.val : ℕ) : IsLocalRing.ResidueField PP) := by
    intro a; rw [AlgHom.commutes]; conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast]
  rw [← h1, map_add, map_add, map_add]

theorem tracePoly64_add_sq_eq_add_two_mul_crossTerm (hq : Fintype.card F = 64) (t x : F) :
    (TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) +
      TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom (t * x⁻¹)⁻¹)) ^ 2 =
    (TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) +
      TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom (t * x⁻¹)⁻¹)) + 2 * TeichmullerTraceCrossTerm PP τ t x := by
  have ha := tracePoly64_sq _ (invTeichmullerCharacter_pow_64_eq_self PP τ.toRingHom hq x⁻¹)
  have hb := tracePoly64_sq _ (invTeichmullerCharacter_pow_64_eq_self PP τ.toRingHom hq (t * x⁻¹)⁻¹)
  unfold TeichmullerTraceCrossTerm
  linear_combination ha + hb

theorem residue_sum_teichmullerTraceCrossTerm_mul_cube [CharP F 2] (hq : Fintype.card F = 64) (t : F) :
    IsLocalRing.residue PP (∑ x : F, TeichmullerTraceCrossTerm PP τ t x * InvTeichmullerCharacter PP τ.toRingHom x ^ 3) =
      τ (1 + t) := by
  rw [← sum_crossTerm_card64_eq_one_add hq t, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold TeichmullerTraceCrossTerm
  have hs : ∀ y : F, TracePoly64 (τ y) = τ (TracePoly64 y) := fun y => (map_tracePoly64 τ.toRingHom y).symm
  have he : ∀ y : F, TraceCrossPoly64 (τ y) = τ (TraceCrossPoly64 y) := fun y => (map_traceCrossPoly64 τ.toRingHom y).symm
  rw [map_mul, map_pow, residue_invTeichmullerCharacter, map_add, map_add, map_mul, map_traceCrossPoly64, map_traceCrossPoly64,
    map_tracePoly64, map_tracePoly64, residue_invTeichmullerCharacter_inv, residue_invTeichmullerCharacter_inv, hs, hs, he, he]
  conv_rhs => rw [map_mul, map_pow, map_add, map_add, map_mul, map_inv₀]
  rfl

theorem isPow64FixedModTwo_pow (w : PP) (hw : w ^ 64 = w) (n : ℕ) :
    IsPow64FixedModTwo PP (w ^ n) :=
  isPow64FixedModTwo_of_pow_eq PP _ (by rw [← pow_mul, mul_comm, pow_mul, hw])

theorem isPow64FixedModTwo_tracePoly64_and_traceCrossPoly64 (h2 : ((2 : ℕ) : PP) ∈ nonunits PP) (w : PP) (hw : w ^ 64 = w) :
    IsPow64FixedModTwo PP (TracePoly64 w) ∧ IsPow64FixedModTwo PP (TraceCrossPoly64 w) := by
  have hP := isPow64FixedModTwo_pow PP w hw
  have hA := isPow64FixedModTwo_add PP h2
  have h1 : IsPow64FixedModTwo PP w := by simpa using hP 1
  unfold TracePoly64 TraceCrossPoly64
  exact ⟨hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ h1 (hP 2)) (hP 4)) (hP 8)) (hP 16)) (hP 32),
    hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hP 3) (hP 5)) (hP 9)) (hP 17)) (hP 33)) (hP 6)) (hP 10)) (hP 18)) (hP 34)) (hP 12)) (hP 20)) (hP 36)) (hP 24)) (hP 40)) (hP 48)⟩

theorem isPow64FixedModTwo_sum_crossTerm (h2 : ((2 : ℕ) : PP) ∈ nonunits PP) (hq : Fintype.card F = 64) (t : F) :
    IsPow64FixedModTwo PP (∑ x : F, TeichmullerTraceCrossTerm PP τ t x * InvTeichmullerCharacter PP τ.toRingHom x ^ 3) := by
  apply isPow64FixedModTwo_sum PP h2
  intro x _
  have hu := isPow64FixedModTwo_tracePoly64_and_traceCrossPoly64 PP h2 _ (invTeichmullerCharacter_pow_64_eq_self PP τ.toRingHom hq x⁻¹)
  have hv := isPow64FixedModTwo_tracePoly64_and_traceCrossPoly64 PP h2 _ (invTeichmullerCharacter_pow_64_eq_self PP τ.toRingHom hq (t * x⁻¹)⁻¹)
  apply isPow64FixedModTwo_mul PP _ _ _ (isPow64FixedModTwo_pow PP _ (invTeichmullerCharacter_pow_64_eq_self PP τ.toRingHom hq x) 3)
  unfold TeichmullerTraceCrossTerm
  exact isPow64FixedModTwo_add PP h2 _ _ (isPow64FixedModTwo_add PP h2 _ _ hu.2 hv.2)
    (isPow64FixedModTwo_mul PP _ _ hu.1 hv.1)

theorem kloostermanSum_eq_two_mul_add_four_mul (hq : Fintype.card F = 64) (g : F) (hg : orderOf g = 63) (t : F) :
    ∃ E : PP, ∑ x : F, (((Algebra.trace (ZMod 2) F (x + t * x⁻¹)).val : ℕ) : PP) *
      InvTeichmullerCharacter PP τ.toRingHom x ^ 3 =
      2 * ∑ x : F, TeichmullerTraceCrossTerm PP τ t x * InvTeichmullerCharacter PP τ.toRingHom x ^ 3 + 4 * E := by
  have he : ∀ x : F, ∃ E : PP, (((Algebra.trace (ZMod 2) F (x + t * x⁻¹)).val : ℕ) : PP) =
      (TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom x⁻¹) +
        TracePoly64 (InvTeichmullerCharacter PP τ.toRingHom (t * x⁻¹)⁻¹)) + 2 * TeichmullerTraceCrossTerm PP τ t x + 4 * E :=
    fun x => exists_natCast_eq_add_two_mul_add_four_mul PP _ _ (tracePoly64_add_sq_eq_add_two_mul_crossTerm PP τ hq t x) _
      (by have := ZMod.val_lt (Algebra.trace (ZMod 2) F (x + t * x⁻¹)); omega)
      (residue_tracePoly64_add_eq_trace PP τ hq t x)
  choose E hE using he
  refine ⟨∑ x : F, E x * InvTeichmullerCharacter PP τ.toRingHom x ^ 3, ?_⟩
  have h0 := sum_tracePoly_mul_char_cube_eq_zero PP τ.toRingHom hq g hg t
  rw [Finset.sum_congr rfl (fun x _ => by rw [hE x])]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp only [add_mul, sum_add_distrib] at h0
  rw [h0, zero_add]

end G
end PadicSections
