import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointPushforward
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem co_pow_smul_frobenius_pow {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] {ε : ℤˣ} {a : κ} (hs : IsSupersingularParameter l ε a)
    {L : Type} [Field L] [Algebra κ L] (n : ℕ) {P : PtL a L} {x y : L} (h : HasAffineCoordinates₂ P x y) :
    HasAffineCoordinates₂ ((l ^ (2 * n) : ℕ) • P) (x ^ l ^ (4 * n)) (y ^ l ^ (4 * n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h1 := hs.2.2 L _ _ _ (hs.2.2 L _ _ _ ih)
    have hε : ((ε : ℤ)) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with e | e <;> simp [e]
    have e1 : ((ε : ℤ) * l) • (((ε : ℤ) * l) • ((l ^ (2 * n) : ℕ) • P)) = (l ^ (2 * (n + 1)) : ℕ) • P := by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
      congr 1
      push_cast
      linear_combination ((l : ℤ) ^ (2 * n) * (l : ℤ) ^ 2) * hε
    rw [e1, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    have e2 : l ^ (4 * n) * (l ^ 2 * l ^ 2) = l ^ (4 * (n + 1)) := by ring
    rwa [e2] at h1

theorem coeff_prod_X_sub_C_mem_and_residue_eq {K k : Type} [Field K] [Field k] (l : ℕ) [Fact l.Prime] [CharP k l]
    (V : ValuationSubring K) (R : V →+* k) {ι : Type} [Fintype ι] (z : ι → K) (r : k)
    (hz : ∀ i, ∃ h : z i ∈ V, R ⟨z i, h⟩ = r) (s n' : ℕ) (hN : Fintype.card ι = l ^ s * n') (hn : 0 < n') :
    ∃ h : (∏ i, (X - C (z i))).coeff (l ^ s * (n' - 1)) ∈ V,
      R ⟨_, h⟩ = -((n' : k) * r ^ l ^ s) := by
  choose hm hr using hz
  set PV : V[X] := ∏ i, (X - C (⟨z i, hm i⟩ : V))
  have hP : PV.map V.subtype = ∏ i, (X - C (z i)) := by
    simp [PV, Polynomial.map_prod]
  have hR : PV.map R = (X - C r) ^ (l ^ s * n') := by
    simp [PV, Polynomial.map_prod, hr, ← hN]
  have hc : (∏ i, (X - C (z i))).coeff (l ^ s * (n' - 1)) = ((PV.coeff (l ^ s * (n' - 1)) : V) : K) := by
    rw [← hP, Polynomial.coeff_map]; rfl
  refine ⟨hc ▸ (PV.coeff _).2, ?_⟩
  have e0 : (⟨(∏ i, (X - C (z i))).coeff (l ^ s * (n' - 1)), hc ▸ (PV.coeff _).2⟩ : V)
      = PV.coeff (l ^ s * (n' - 1)) := Subtype.ext hc
  rw [e0, ← Polynomial.coeff_map, hR, pow_mul]
  have e1 : (X - C r) ^ l ^ s = expand k (l ^ s) (X + C (-(r ^ l ^ s))) := by
    rw [sub_pow_char_pow, map_add, expand_X, expand_C, ← C_pow, C_neg, sub_eq_add_neg]
  have hp : 0 < l ^ s := pow_pos (Fact.out : l.Prime).pos s
  rw [e1, ← map_pow, coeff_expand hp, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp,
    coeff_X_add_C_pow]
  have e2 : n' - (n' - 1) = 1 := by omega
  rw [e2, pow_one, Nat.choose_symm_of_eq_add (show n' = (n' - 1) + 1 by omega), Nat.choose_one_right]
  ring
end PadicSections.G.LocalCurveModels
