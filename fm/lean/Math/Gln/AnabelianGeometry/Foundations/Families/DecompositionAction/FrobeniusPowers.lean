import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Statements
import Gln.AnabelianGeometry.Foundations.Families.DecompositionAction.EndomorphismExponents
import Gln.AnabelianGeometry.Foundations.Families.DecompositionAction.OrbitwisePowers
import Gln.AnabelianGeometry.Foundations.Families.DecompositionAction.RestrictedFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace RestrictedFrobeniusPowers

open B HR FamCut FiniteSubfieldExponents FiniteOrbitPowers DecompositionFixesFiniteField FrobeniusDatumAction Polynomial

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}

def sg (h : HE.GK K) : HE.Cl K →+* HE.Cl K := h.toRingEquiv.toRingHom

theorem galoisRingHom_apply (h : HE.GK K) (x : HE.Cl K) : sg h x = h x := rfl

theorem iterate_on_constants {L : Type} [Field L] [Algebra (kF (K := K) p) L] (φ : L ≃+* L) {d : ℕ}
    (hk : ∀ x : kF (K := K) p, φ (algebraMap _ L x) = algebraMap _ L (x ^ (p ^ d)))
    (x : kF (K := K) p) (m : ℕ) : (⇑φ)^[m] (algebraMap _ L x) = algebraMap _ L (x ^ (p ^ (d * m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, hk, ← pow_mul, ← pow_add, mul_add, mul_one]

theorem two_le [hp : Fact p.Prime] {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) : 2 ≤ p ^ (d * M) :=
  Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (by omega)) hp.out.one_lt

theorem fin_roots [hp : Fact p.Prime] [CharP (HE.Cl K) p] {q : ℕ} (hq : 1 < q) :
    {c : HE.Cl K | c ^ q = c}.Finite := by
  have hP0 : (Polynomial.X ^ q - Polynomial.X : (HE.Cl K)[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) hq
  apply (Polynomial.rootSet_finite (Polynomial.X ^ q - Polynomial.X : (HE.Cl K)[X]) (HE.Cl K)).subset
  intro c hc
  rw [Polynomial.mem_rootSet_of_ne hP0]
  simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
  exact hc

theorem inertia_fixes_finite_subfield [hp : Fact p.Prime] [CharP (HE.Cl K) p] {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (h : HE.GK K) (hI : ∀ a ∈ u, u.valuation (h a - a) < 1) :
    ∀ x : HE.Cl K, x ^ (p ^ (d * M)) = x → sg h x = x := by
  intro x hx
  have hxu : x ∈ u := mem_valuationSubring_of_pow_eq_self₂ u _ (two_le hd hM) _ hx
  exact close (n := d * M) u (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    (by rw [galoisRingHom_apply, ← map_pow, hx]) hx (hI x hxu)

theorem frobenius_acts_as_pow_on_finite_subfield [hp : Fact p.Prime] [CharP (HE.Cl K) p] {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (h : HE.GK K) (hI : ∀ a ∈ u, u.valuation (h a - a ^ (p ^ d)) < 1) :
    ∀ x : HE.Cl K, x ^ (p ^ (d * M)) = x → sg h x = x ^ (p ^ d) := by
  intro x hx
  have hxu : x ∈ u := mem_valuationSubring_of_pow_eq_self₂ u _ (two_le hd hM) _ hx
  exact close (n := d * M) u (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    (by rw [galoisRingHom_apply, ← map_pow, hx])
    (by rw [← pow_mul, mul_comm, pow_mul, hx]) (hI x hxu)

end RestrictedFrobeniusPowers
end G
end PadicSections
