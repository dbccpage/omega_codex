import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusElementsAtPlace

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

def FrP (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (i : ℕ) : Prop :=
  (∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) ∧ ∀ a : HE.Cl K, a ∈ u → u.valuation (g a - a ^ (p ^ i)) < 1

theorem small_pow (u : ValuationSubring (HE.Cl K)) {x y : HE.Cl K} (h : u.valuation (x - y) < 1) (n : ℕ) :
    u.valuation (x ^ (p ^ n) - y ^ (p ^ n)) < 1 := by
  rw [← sub_pow_char_pow, map_pow]
  exact pow_lt_one₀ zero_le' h (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem small_add (u : ValuationSubring (HE.Cl K)) {x y z : HE.Cl K} (h1 : u.valuation (x - y) < 1)
    (h2 : u.valuation (y - z) < 1) : u.valuation (x - z) < 1 := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem isFrobeniusAtPlace_mul {g h : HE.GK K} {u : ValuationSubring (HE.Cl K)} {i j : ℕ} (hg : FrP p g u i) (hh : FrP p h u j) :
    FrP p (g * h) u (j + i) := by
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hg.1, hh.1], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  have hz := (hh.1 a).2 ha
  refine small_add u (hg.2 _ hz) ?_
  have e : a ^ (p ^ (j + i)) = (a ^ (p ^ j)) ^ (p ^ i) := by rw [← pow_mul, ← pow_add]
  rw [e]
  exact small_pow p u (hh.2 a ha) i

theorem isFrobeniusAtPlace_pow {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {m : ℕ} (hg : FrP p g u m) (a : ℕ) :
    FrP p (g ^ a) u (m * a) := by
  induction a with
  | zero =>
    refine ⟨fun x => Iff.rfl, fun x hx => ?_⟩
    simp
  | succ a ih =>
    rw [pow_succ, show m * (a + 1) = m + m * a by ring]
    exact isFrobeniusAtPlace_mul p ih hg

theorem isFrobeniusAtPlace_mul_inv {g f : HE.GK K} {u : ValuationSubring (HE.Cl K)} {i b : ℕ} (hg : FrP p g u (i + b))
    (hf : FrP p f u i) : FrP p (g * f⁻¹) u b := by
  have hfi : ∀ x, f (f⁻¹ x) = x := fun x => by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have hk : ∀ x, f⁻¹ x ∈ u ↔ x ∈ u := fun x => by rw [← hf.1, hfi]
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hg.1, hk], fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply]
  have hy := (hk x).2 hx
  refine small_add u (hg.2 _ hy) ?_
  have e : (f⁻¹ x) ^ (p ^ (i + b)) = ((f⁻¹ x) ^ (p ^ i)) ^ (p ^ b) := by rw [← pow_mul, ← pow_add]
  rw [e]
  have h1 := hf.2 _ hy
  rw [hfi] at h1
  have h2 : u.valuation ((f⁻¹ x) ^ (p ^ i) - x) < 1 := by rw [← Valuation.map_neg, neg_sub]; exact h1
  exact small_pow p u h2 b

end FrobeniusElementsAtPlace

theorem exists_inertAt_mul_inv_frobenius_pow :
  ∀ (p : ℕ) (K : Type) [Field K] [CharP (HE.Cl K) p], p.Prime →
    ∀ (u : ValuationSubring (HE.Cl K)) (g1 : HE.GK K) (m1 : ℕ), HE.Fr p g1 u m1 →
      (∀ (g : HE.GK K) (m : ℕ), HE.Fr p g u m → m1 ≤ m) →
      ∀ (g : HE.GK K) (m : ℕ), HE.Fr p g u m → ∃ a : ℕ, HE.InertAt (g * (g1 ^ a)⁻¹) u := by
  intro p K _ _ hp u g1 m1 h1 hmin g m hg
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m1 := h1.1
  have e : m = m1 * (m / m1) + m % m1 := (Nat.div_add_mod m m1).symm
  have hg' : FrobeniusElementsAtPlace.FrP p g u (m1 * (m / m1) + m % m1) := by rw [← e]; exact hg.2
  have hd := FrobeniusElementsAtPlace.isFrobeniusAtPlace_mul_inv p hg' (FrobeniusElementsAtPlace.isFrobeniusAtPlace_pow p h1.2 (m / m1))
  refine ⟨m / m1, ?_⟩
  rcases Nat.eq_zero_or_pos (m % m1) with h0 | h0
  · rw [h0] at hd
    refine ⟨hd.1, fun a ha => ?_⟩
    have := hd.2 a ha
    simpa using this
  · exfalso
    have := hmin _ _ ⟨h0, hd.1, hd.2⟩
    have := Nat.mod_lt m (by omega : m1 > 0)
    omega

theorem algEquiv_orbit_finite_of_isAlgebraic :
  ∀ (L0 T : Type) [Field L0] [Field T] [Algebra L0 T], Algebra.IsAlgebraic L0 T →
    ∀ (e : T ≃ₐ[L0] T) (x : T), {y | ∃ j : ℕ, (⇑e)^[j] x = y}.Finite := by
  intro L0 T _ _ _ hA e x
  have hx : IsIntegral L0 x := (hA.isAlgebraic x).isIntegral
  refine ((minpoly L0 x).rootSet_finite T).subset ?_
  rintro y ⟨j, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hx, ?_⟩
  induction j with
  | zero => exact minpoly.aeval L0 x
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := Polynomial.aeval_algHom_apply (e : T →ₐ[L0] T) ((⇑e)^[j] x) (minpoly L0 x)
    rw [AlgEquiv.coe_algHom] at h
    rw [h, ih, map_zero]

end G
end PadicSections
