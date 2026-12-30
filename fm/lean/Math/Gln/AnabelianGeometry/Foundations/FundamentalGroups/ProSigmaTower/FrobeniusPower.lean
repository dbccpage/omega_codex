import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower
namespace FrobeniusPowerAtPlace

variable {K : Type} [Field K]

theorem val_pow_sub_lt {F : Type} [Field F] (u : ValuationSubring F) {a b : F} (ha : a ∈ u) (hb : b ∈ u)
    (h : u.valuation (a - b) < 1) (q : ℕ) : u.valuation (a ^ q - b ^ q) < 1 := by
  have hc : Commute a b := Commute.all a b
  rw [← hc.geom_sum₂_mul q, map_mul]
  have hs : (∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) ∈ u :=
    Subring.sum_mem _ (fun i _ => Subring.mul_mem _ (Subring.pow_mem _ ha _) (Subring.pow_mem _ hb _))
  have h1 : u.valuation (∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) ≤ 1 := u.valuation_le_one ⟨_, hs⟩
  exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h

theorem fr_pow_aux (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (d : ℕ) (hF : HE.Fr p g u d) (j : ℕ) :
    (∀ a : HE.Cl K, (g ^ j) a ∈ u ↔ a ∈ u) ∧
      ∀ a : HE.Cl K, a ∈ u → u.valuation ((g ^ j) a - a ^ (p ^ (d * j))) < 1 := by
  induction j with
  | zero => refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩; simp
  | succ j ih =>
    obtain ⟨-, hk, hv⟩ := hF
    obtain ⟨ik, iv⟩ := ih
    have hmul : ∀ a : HE.Cl K, (g ^ (j + 1)) a = g ((g ^ j) a) := fun a => by
      rw [pow_succ']; rfl
    refine ⟨fun a => by rw [hmul, hk, ik], fun a ha => ?_⟩
    rw [hmul]
    have hb : (g ^ j) a ∈ u := (ik a).2 ha
    have hc : a ^ (p ^ (d * j)) ∈ u := Subring.pow_mem _ ha _
    have e1 : a ^ (p ^ (d * (j + 1))) = (a ^ (p ^ (d * j))) ^ (p ^ d) := by
      rw [← pow_mul, ← pow_add, Nat.mul_succ]
    rw [e1, show g ((g ^ j) a) - (a ^ (p ^ (d * j))) ^ (p ^ d) =
      (g ((g ^ j) a) - ((g ^ j) a) ^ (p ^ d)) + (((g ^ j) a) ^ (p ^ d) - (a ^ (p ^ (d * j))) ^ (p ^ d)) by ring]
    exact Valuation.map_add_lt _ (hv _ hb) (val_pow_sub_lt u hb hc (iv a ha) _)

theorem fr_pow (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (d k : ℕ) (hF : HE.Fr p g u d)
    (hk : 1 ≤ k) : HE.Fr p (g ^ k) u (d * k) := by
  obtain ⟨h1, h2⟩ := fr_pow_aux p g u d hF k
  exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 hF.1) (Nat.one_le_iff_ne_zero.1 hk)), h1, h2⟩

end FrobeniusPowerAtPlace
end ProSigmaTower
end G
end PadicSections
