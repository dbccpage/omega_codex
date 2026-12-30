import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.TruncatedFreeAlgebra.Filtration

noncomputable section

open Classical

namespace PadicSections
namespace G

variable {R : Type} [CommRing R] {X : Type}

def truncatedUnitFiltration (m p : ℕ) : Subgroup (truncatedFreeAlgebra R X m)ˣ where
  carrier := {u | ∃ a : MonoidAlgebra R (FreeMonoid X),
    (a : truncatedFreeAlgebra R X m) = u ∧ coeffsVanishBelowLength p (a - 1)}
  one_mem' := ⟨1, by rw [RingCon.coe_one]; rfl, by intro w _; rw [sub_self]; rfl⟩
  mul_mem' := by
    rintro u v ⟨a, ha, ha1⟩ ⟨b, hb, hb1⟩
    refine ⟨a * b, by rw [RingCon.coe_mul, ha, hb]; rfl, ?_⟩
    have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
    rw [e]
    refine coeffsVanishBelowLength_add (coeffsVanishBelowLength_add ?_ ha1) hb1
    exact coeffsVanishBelowLength_mono (by omega) (coeffsVanishBelowLength_mul ha1 hb1)
  inv_mem' := by
    rintro u ⟨a, ha, ha1⟩
    obtain ⟨b0, hb0⟩ := truncatedFreeAlgebra_exists_rep (((u⁻¹ : (truncatedFreeAlgebra R X m)ˣ)) : truncatedFreeAlgebra R X m)
    refine ⟨1 - (a - 1) * b0, ?_, ?_⟩
    · rw [RingCon.coe_sub, RingCon.coe_one, RingCon.coe_mul, RingCon.coe_sub, RingCon.coe_one, ha, hb0]
      have : ((u : truncatedFreeAlgebra R X m) - 1) * ((u⁻¹ : (truncatedFreeAlgebra R X m)ˣ) : _) =
          1 - ((u⁻¹ : (truncatedFreeAlgebra R X m)ˣ) : _) := by
        rw [sub_mul, Units.mul_inv, one_mul]
      rw [this]; simp
    · have e : 1 - (a - 1) * b0 - 1 = -((a - 1) * b0) := by noncomm_ring
      rw [e]
      exact coeffsVanishBelowLength_neg (by simpa using coeffsVanishBelowLength_mul ha1 (coeffsVanishBelowLength_zero b0))

def truncatedAugmentationIdeal (m : ℕ) : AddSubgroup (truncatedFreeAlgebra R X m) where
  carrier := {q | ∃ a : MonoidAlgebra R (FreeMonoid X), (a : truncatedFreeAlgebra R X m) = q ∧
    coeffsVanishBelowLength 1 a}
  zero_mem' := ⟨0, RingCon.coe_zero _, by intro w _; rfl⟩
  add_mem' := by
    rintro x y ⟨a, ha, ha1⟩ ⟨b, hb, hb1⟩
    exact ⟨a + b, by rw [RingCon.coe_add, ha, hb], coeffsVanishBelowLength_add ha1 hb1⟩
  neg_mem' := by
    rintro x ⟨a, ha, ha1⟩
    exact ⟨-a, by rw [RingCon.coe_neg, ha], coeffsVanishBelowLength_neg ha1⟩

theorem isNilpotent_of_mem_truncatedAugmentationIdeal {m : ℕ} (q : truncatedFreeAlgebra R X m) (hq : q ∈ truncatedAugmentationIdeal m) :
    IsNilpotent q := by
  obtain ⟨a, rfl, ha⟩ := hq
  refine ⟨m, ?_⟩
  rw [← RingCon.coe_pow, ← RingCon.coe_zero]
  rw [truncatedFreeAlgebra_coe_eq_iff, sub_zero]
  exact coeffsVanishBelowLength_pow ha m

def unitFiltrationEquivAugmentation (m : ℕ) :
    (truncatedUnitFiltration (R := R) (X := X) m 1) ≃ (truncatedAugmentationIdeal (R := R) (X := X) m) where
  toFun u := ⟨(u.1 : truncatedFreeAlgebra R X m) - 1, by
    obtain ⟨a, ha, ha1⟩ := u.2
    exact ⟨a - 1, by rw [RingCon.coe_sub, RingCon.coe_one, ha], ha1⟩⟩
  invFun q := ⟨(isNilpotent_of_mem_truncatedAugmentationIdeal q.1 q.2).isUnit_one_add.unit, by
    obtain ⟨a, ha, ha1⟩ := q.2
    refine ⟨1 + a, ?_, by simpa using ha1⟩
    rw [RingCon.coe_add, RingCon.coe_one, IsUnit.unit_spec]; exact congrArg _ ha⟩
  left_inv u := by
    apply Subtype.ext; apply Units.ext
    simp
  right_inv q := by
    apply Subtype.ext
    simp

theorem isPGroup_truncatedUnitFiltration {l c : ℕ} (m : ℕ) (hl : l.Prime) [Finite R] [Finite X]
    (hR : ((l ^ c : ℕ) : R) = 0) :
    IsPGroup l (truncatedUnitFiltration (R := R) (X := X) m 1) ∧
      Finite (truncatedUnitFiltration (R := R) (X := X) m 1) := by
  haveI := finite_truncatedFreeAlgebra (R := R) (X := X) m
  haveI : Fact l.Prime := ⟨hl⟩
  have h0 : ((l ^ c : ℕ) : MonoidAlgebra R (FreeMonoid X)) = 0 := by
    rw [← MonoidAlgebra.coeff_eq_zero, MonoidAlgebra.coeff_natCast, hR, Finsupp.single_zero]
  have h1 : ((l ^ c : ℕ) : truncatedFreeAlgebra R X m) = 0 := by
    have := congrArg (fun x : MonoidAlgebra R (FreeMonoid X) => (x : truncatedFreeAlgebra R X m)) h0
    simpa using this
  haveI hKf : Finite (truncatedAugmentationIdeal (R := R) (X := X) m) := Subtype.finite
  haveI : Finite (Multiplicative (truncatedAugmentationIdeal (R := R) (X := X) m)) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  have hK : IsPGroup l (Multiplicative (truncatedAugmentationIdeal (R := R) (X := X) m)) := by
    intro g
    refine ⟨c, ?_⟩
    show Multiplicative.ofAdd ((l ^ c) • Multiplicative.toAdd g) = Multiplicative.ofAdd 0
    congr 1
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, nsmul_eq_mul, h1, zero_mul]; rfl
  obtain ⟨e, he⟩ := (IsPGroup.iff_card).1 hK
  have hc : Nat.card (truncatedUnitFiltration (R := R) (X := X) m 1) = l ^ e := by
    rw [Nat.card_congr (unitFiltrationEquivAugmentation m), ← he]
    exact Nat.card_congr Multiplicative.ofAdd
  exact ⟨IsPGroup.of_card hc, Finite.of_equiv _ (unitFiltrationEquivAugmentation m).symm⟩

end G
end PadicSections
