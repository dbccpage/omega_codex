import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsRingBijection

open ConstantsValuationRigidity

variable (p : ℕ) [hp : Fact p.Prime]

theorem cs_iff_alg {A : Type} [Field A] [CharP A p] (x : A) :
    letI : Algebra (ZMod p) A := (ZMod.castHom (dvd_refl p) A).toAlgebra
    x ∈ cs p A ↔ IsAlgebraic (ZMod p) x := by
  letI : Algebra (ZMod p) A := (ZMod.castHom (dvd_refl p) A).toAlgebra
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X,
      FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega) hp.out.one_lt, ?_⟩
    simp [hx]
  · intro hx
    have hi : IsIntegral (ZMod p) x := hx.isIntegral
    let E := IntermediateField.adjoin (ZMod p) ({x} : Set A)
    haveI : FiniteDimensional (ZMod p) E := IntermediateField.adjoin.finiteDimensional hi
    haveI : Finite E := Module.finite_of_finite (ZMod p)
    letI : Fintype E := Fintype.ofFinite E
    have hcard : Fintype.card E = p ^ Module.finrank (ZMod p) E := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have hpos : 0 < Module.finrank (ZMod p) E := Module.finrank_pos
    refine ⟨Module.finrank (ZMod p) E, hpos, ?_⟩
    have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : E)
    rw [hcard] at h
    exact congrArg Subtype.val h

theorem iso_exists {A B : Type} [Field A] [Field B] [CharP A p] [CharP B p] [IsAlgClosed A]
    [IsAlgClosed B] :
    ∃ j0 : A → B, Set.BijOn j0 (cs p A) (cs p B) ∧
      ∀ x ∈ cs p A, ∀ y ∈ cs p A, j0 (x + y) = j0 x + j0 y ∧ j0 (x * y) = j0 x * j0 y := by
  classical
  letI : Algebra (ZMod p) A := (ZMod.castHom (dvd_refl p) A).toAlgebra
  letI : Algebra (ZMod p) B := (ZMod.castHom (dvd_refl p) B).toAlgebra
  let L := algebraicClosure (ZMod p) A
  let M := algebraicClosure (ZMod p) B
  let e : L ≃ₐ[ZMod p] M := IsAlgClosure.equiv (ZMod p) L M
  have hA : ∀ x : A, x ∈ cs p A ↔ x ∈ L := fun x => by
    rw [cs_iff_alg p x, mem_algebraicClosure_iff]
  have hB : ∀ x : B, x ∈ cs p B ↔ x ∈ M := fun x => by
    rw [cs_iff_alg p x, mem_algebraicClosure_iff]
  let j0 : A → B := fun y => if h : y ∈ L then (e ⟨y, h⟩ : B) else 0
  have hj : ∀ y (h : y ∈ L), j0 y = (e ⟨y, h⟩ : B) := fun y h => dif_pos h
  refine ⟨j0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    have h := (hA y).mp hy
    rw [hj y h, hB]
    exact (e ⟨y, h⟩).2
  · intro y hy z hz hyz
    have h1 := (hA y).mp hy
    have h2 := (hA z).mp hz
    rw [hj y h1, hj z h2] at hyz
    have := e.injective (Subtype.ext hyz)
    exact congrArg Subtype.val this
  · intro z hz
    have h := (hB z).mp hz
    let y : L := e.symm ⟨z, h⟩
    refine ⟨y.1, (hA y.1).mpr y.2, ?_⟩
    rw [hj y.1 y.2]
    show ((e (e.symm ⟨z, h⟩) : M) : B) = z
    rw [AlgEquiv.apply_symm_apply]
  · intro x hx y hy
    have h1 := (hA x).mp hx
    have h2 := (hA y).mp hy
    refine ⟨?_, ?_⟩
    · rw [hj _ (L.add_mem h1 h2), hj x h1, hj y h2]
      have : (⟨x + y, L.add_mem h1 h2⟩ : L) = ⟨x, h1⟩ + ⟨y, h2⟩ := rfl
      rw [this, map_add]
      rfl
    · rw [hj _ (L.mul_mem h1 h2), hj x h1, hj y h2]
      have : (⟨x * y, L.mul_mem h1 h2⟩ : L) = ⟨x, h1⟩ * ⟨y, h2⟩ := rfl
      rw [this, map_mul]
      rfl

end ConstantsRingBijection
end G
end PadicSections

end
