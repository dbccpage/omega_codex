import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.KummerCoverData
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedOfDivisible
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTransport

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime

variable {K : Type} [Field K]

theorem charP_cl (p : ℕ) (kk : Type) [Field kk] [Algebra kk K] [CharP kk p] : CharP (Cl K) p :=
  charP_of_injective_ringHom (f := (algebraMap K (Cl K)).comp (algebraMap kk K))
    ((algebraMap K (Cl K)).injective.comp (algebraMap kk K).injective) p

theorem mem_closureConstantField_iff {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (x : Cl K) :
    x ∈ ClosureConstantField (K := K) p ↔ x ∈ kSet (K := K) p := by
  have := Fact.mk hp
  letI := ZMod.algebra (Cl K) p
  rw [closureConstantField_eq_algebraicClosure hp, mem_kSet_iff_isAlgebraic hp]
  exact mem_algebraicClosure_iff

theorem kSet_map {p : ℕ} (g : Cl K ≃+* Cl K) (x : Cl K) :
    g x ∈ kSet (K := K) p ↔ x ∈ kSet (K := K) p := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, g.injective (by rw [map_pow, h])⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem card_pow (p : ℕ) [Fact p.Prime] (kk : Type) [Field kk] [Finite kk] [CharP kk p] (n : ℕ)
    (hn : 1 ≤ n) : ∃ m : ℕ, 1 ≤ m ∧ Nat.card kk ^ n = p ^ m := by
  letI := Fintype.ofFinite kk
  obtain ⟨r, hp, hr⟩ := FiniteField.card kk p
  refine ⟨(r : ℕ) * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero r.ne_zero (by omega)), ?_⟩
  rw [Nat.card_eq_fintype_card, hr, pow_mul]

theorem root_mem {p Q : ℕ} (m : ℕ) (hm : 1 ≤ m) (hQ : Q = p ^ m) (hp : 1 ≤ p) {x : Cl K}
    (hx : x ^ (Q - 1) = 1) : x ^ Q = x ∧ x ∈ kSet (K := K) p := by
  have hQ1 : 1 ≤ Q := hQ ▸ Nat.one_le_pow _ _ hp
  have h1 : x ^ Q = x := by
    rw [show Q = (Q - 1) + 1 by omega, pow_succ, hx, one_mul]
  exact ⟨h1, ⟨m, hm, hQ ▸ h1⟩⟩

theorem y_ne {Q : ℕ} (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0) {y : Cl K}
    (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at hy
  exact hb ((map_eq_zero_iff _ (algebraMap K (Cl K)).injective).1 hy.symm)

theorem rho_pow {Q : ℕ} (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0) {y : Cl K}
    (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (g : GK K) : (g y / y) ^ (Q - 1) = 1 := by
  have h0 := y_ne hQ hb hy
  rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self]
  rw [← hy]; exact pow_ne_zero _ h0

def ConstantsAndKummerRootField (p : ℕ) (y : Cl K) : Subfield (Cl K) :=
  Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ {y})

theorem closureConstantField_le₂ (p : ℕ) (y : Cl K) : ClosureConstantField (K := K) p ≤ ConstantsAndKummerRootField p y := fun x hx =>
  Subfield.subset_closure (Or.inl (Or.inr hx))

theorem K_mem (p : ℕ) (y : Cl K) (a : K) : algebraMap K (Cl K) a ∈ ConstantsAndKummerRootField p y :=
  Subfield.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))

theorem y_mem (p : ℕ) (y : Cl K) : y ∈ ConstantsAndKummerRootField p y :=
  Subfield.subset_closure (Or.inr rfl)

end KummerConstantField
end G
end PadicSections
