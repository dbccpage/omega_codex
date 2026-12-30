import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.GeometricPart
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace RootNearConstantRoot

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem nearRoot (W : ValuationSubring (HE.Cl K)) {h c w : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p)
    (hc0 : c ≠ 0) (hhc : W.valuation (h - c) < 1) {L : ℕ} (hL : 1 ≤ L) (hpL : Nat.Coprime p L)
    (hw : w ^ L = h) : ∃ κ : HE.Cl K, κ ∈ HE.kSet (K := K) p ∧ κ ^ L = c ∧ W.valuation (w - κ) < 1 := by
  obtain ⟨κ0, hκ0⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < L)
  have hκ0c : κ0 ∈ HE.kSet (K := K) p := by
    obtain ⟨m, hm, hmc⟩ := hc
    exact exists_pow_pow_eq_self_of_pow p (Fact.out) κ0 L hL ⟨m, hm, by rw [hκ0, hmc]⟩
  have hκ00 : κ0 ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hκ0; exact hc0 hκ0.symm
  have hvκ : W.valuation κ0 = 1 := HE.valuation_of_mem_kSet p W hκ0c hκ00
  have hvc : W.valuation c = 1 := HE.valuation_of_mem_kSet p W hc hc0
  set u := w / κ0 with hu
  have hwu : w = κ0 * u := by rw [hu, mul_div_cancel₀ _ hκ00]
  have huL : W.valuation (u ^ L - 1) < 1 := by
    have e : u ^ L - 1 = (h - c) / c := by
      rw [hu, div_pow, hw, hκ0, sub_div, div_self hc0]
    rw [e, map_div₀, hvc, div_one]; exact hhc
  haveI : NeZero (L : HE.Cl K) := ⟨fun h' => by
    have := (CharP.cast_eq_zero_iff (HE.Cl K) p L).1 h'
    have h2 : p ∣ Nat.gcd p L := Nat.dvd_gcd dvd_rfl this
    rw [hpL] at h2; exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h2)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) L
  have hprod := congrArg (Polynomial.eval u) (Polynomial.X_pow_sub_one_eq_prod (by omega) hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at hprod
  have hex : ∃ ξ ∈ Polynomial.nthRootsFinset L (1 : HE.Cl K), W.valuation (u - ξ) < 1 := by
    by_contra hno
    push_neg at hno
    have h1 : 1 ≤ W.valuation (u ^ L - 1) := by
      rw [hprod, map_prod]; exact Finset.one_le_prod' hno
    exact absurd huL (not_lt.2 h1)
  obtain ⟨ξ, hξm, hξv⟩ := hex
  have hξL : ξ ^ L = 1 := (Polynomial.mem_nthRootsFinset (n := L) (by omega) (1 : HE.Cl K)).1 hξm
  obtain ⟨m, hm, hmξ⟩ := exists_pow_pow_eq_self_of_pow_eq_one p L hL hpL ξ hξL
  refine ⟨κ0 * ξ, (HE.constants_closed_add_mul p hκ0c ⟨m, hm, hmξ⟩).2.1, by rw [mul_pow, hκ0, hξL, mul_one], ?_⟩
  have e : w - κ0 * ξ = κ0 * (u - ξ) := by rw [hwu]; ring
  rw [e, map_mul, hvκ, one_mul]; exact hξv

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem keepLt (W : ValuationSubring (HE.Cl K)) (σ : HE.GK K)
    (hσ : ∀ x, σ x ∈ W ↔ x ∈ W) (x : HE.Cl K) : W.valuation (σ x) < 1 ↔ W.valuation x < 1 := by
  rw [FrobeniusOnConstants.val_lt_one_iff, FrobeniusOnConstants.val_lt_one_iff, ← map_inv₀, hσ,
    EmbeddingLike.map_eq_zero_iff]

theorem powFr {g : HE.GK K} {n : ℕ} (hg : ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ n)) :
    ∀ k : ℕ, ∀ x ∈ HE.kSet (K := K) p, (g ^ k) x = x ^ (p ^ (n * k))
  | 0 => fun x _ => by simp
  | k + 1 => fun x hx => by
    rw [pow_succ', AlgEquiv.mul_apply, powFr hg k x hx, hg _ (HE.pow_of_mem_kSet p hx _), ← pow_mul,
      ← pow_add, Nat.mul_succ]

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem keepPow {σ : HE.GK K} {W : ValuationSubring (HE.Cl K)} (hσ : ∀ x, σ x ∈ W ↔ x ∈ W) :
    ∀ k : ℕ, ∀ x, (σ ^ k) x ∈ W ↔ x ∈ W
  | 0 => fun x => by simp
  | k + 1 => fun x => by rw [pow_succ', AlgEquiv.mul_apply, hσ, keepPow hσ k x]

end RootNearConstantRoot
end G
end PadicSections
