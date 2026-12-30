import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (D : Datum K)

def ValuationEvalRingHom (i : ℕ) (u : ValuationSubring (Cl K)) (h1 : D.ev i u 1 = 1)
    (hm : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) : D.R i →+* Cl K :=
  RingHom.mk' ⟨⟨fun x => D.ev i u x, h1⟩, fun x y => (hm x x.2 y y.2).2⟩
    (fun x y => (hm x x.2 y y.2).1)

theorem valuationEvalRingHom_apply (i : ℕ) (u : ValuationSubring (Cl K)) (h1 : D.ev i u 1 = 1)
    (hm : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) (x : D.R i) :
    ValuationEvalRingHom D i u h1 hm x = D.ev i u x := rfl

theorem eq_of_ev_eq_of_pow_eq_one {i : ℕ} {u : ValuationSubring (Cl K)} (h1 : D.ev i u 1 = 1)
    (hm : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y)
    (n : ℕ) (hn : (n : Cl K) ≠ 0) {z z' : D.Om} (hz : z ∈ D.R i) (hz' : z' ∈ D.R i)
    (h : z ^ n = 1) (h' : z' ^ n = 1) (he : D.ev i u z' = D.ev i u z) : z' = z := by
  set f := ValuationEvalRingHom D i u h1 hm with hf
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  let Z : D.R i := ⟨z, hz⟩
  let Z' : D.R i := ⟨z', hz'⟩
  let W : D.R i := Z' * Z ^ (n - 1)
  have hWc : (W : D.Om) = z' * z ^ (n - 1) := rfl
  have hW : (W : D.Om) ^ n = 1 := by
    rw [hWc, mul_pow, h', one_mul, ← pow_mul, mul_comm, pow_mul, h, one_pow]
  have hZn : Z ^ n = 1 := Subtype.ext (by simp [Z, h])
  have hfW : f W = 1 := by
    have e1 : f W = f Z' * f Z ^ (n - 1) := by simp [W, map_mul, map_pow]
    have e2 : f Z' = f Z := by
      rw [hf, valuationEvalRingHom_apply, valuationEvalRingHom_apply]
      exact he
    rw [e1, e2, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0), ← map_pow,
      hZn, map_one]
  by_contra hne
  have hW1 : (W : D.Om) ≠ 1 := by
    intro h1'
    apply hne
    have e : z' = z' * z ^ (n - 1) * z := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0), h, mul_one]
    rw [e, ← hWc, h1', one_mul]
  have hsum : ∑ k ∈ Finset.range n, (W : D.Om) ^ k = 0 := by
    have e := geom_sum_mul (W : D.Om) n
    rw [hW, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hW1)
  have hsumR : ∑ k ∈ Finset.range n, W ^ k = 0 := by
    apply Subtype.ext
    push_cast
    exact hsum
  have e := congrArg f hsumR
  rw [map_sum, map_zero] at e
  simp only [map_pow, hfW, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at e
  exact hn e

theorem natCast_prime_pow_ne_zero (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP (Cl K) p]
    (b : ℕ) : ((l ^ b : ℕ) : Cl K) ≠ 0 := by
  rw [Nat.cast_pow]
  apply pow_ne_zero
  intro h
  rw [CharP.cast_eq_zero_iff (Cl K) p] at h
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp h)

theorem charP_algClosure_of_algebra₂ (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] :
    CharP (Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

end G
end PadicSections
