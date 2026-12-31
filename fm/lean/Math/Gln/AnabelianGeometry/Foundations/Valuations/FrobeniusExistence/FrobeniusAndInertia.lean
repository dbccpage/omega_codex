import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

open HE

section FrL
variable {K : Type} [Field K] {p : ℕ} {s : ValuationSubring (Cl K)}

theorem galoisGroup_apply_inv_apply (w : GK K) (a : Cl K) : w (w⁻¹ a) = a := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem inertAt_inv {w : GK K} (hw : InertAt w s) : InertAt w⁻¹ s := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · have h := hw.1 (w⁻¹ a)
    rw [galoisGroup_apply_inv_apply] at h
    exact h.symm
  · have hb : w⁻¹ a ∈ s := by
      have h := hw.1 (w⁻¹ a)
      rw [galoisGroup_apply_inv_apply] at h
      exact h.mp ha
    have h2 := hw.2 _ hb
    rw [galoisGroup_apply_inv_apply] at h2
    have : w⁻¹ a - a = -(a - w⁻¹ a) := by ring
    rw [this, Valuation.map_neg]
    exact h2

theorem inert_mul_fr {w g : GK K} {n : ℕ} (hw : InertAt w s) (hg : Fr p g s n) :
    Fr p (w * g) s n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hw.1, hg.2.1]
  · rw [AlgEquiv.mul_apply]
    have hga : g a ∈ s := (hg.2.1 a).mpr ha
    have : w (g a) - a ^ (p ^ n) = (w (g a) - g a) + (g a - a ^ (p ^ n)) := by ring
    rw [this]
    exact Valuation.map_add_lt _ (hw.2 _ hga) (hg.2.2 a ha)

theorem frobenius_mul_inertAt [Fact p.Prime] [CharP (Cl K) p] {w g : GK K} {n : ℕ}
    (hg : Fr p g s n) (hw : InertAt w s) : Fr p (g * w) s n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.2.1, hw.1]
  · rw [AlgEquiv.mul_apply]
    have hwa : w a ∈ s := (hw.1 a).mpr ha
    have : g (w a) - a ^ (p ^ n) = (g (w a) - (w a) ^ (p ^ n)) + (w a - a) ^ (p ^ n) := by
      rw [sub_pow_char_pow]; ring
    rw [this]
    refine Valuation.map_add_lt _ (hg.2.2 _ hwa) ?_
    rw [map_pow]
    exact pow_lt_one₀ zero_le (hw.2 a ha) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem frobenius_pow_succ [Fact p.Prime] [CharP (Cl K) p] {g : GK K} {n : ℕ} (hg : Fr p g s n) :
    ∀ k : ℕ, Fr p (g ^ (k + 1)) s (n * (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    refine ⟨?_, fun a => ?_, fun a ha => ?_⟩
    · have := hg.1; nlinarith
    · rw [pow_succ', AlgEquiv.mul_apply, hg.2.1, ih.2.1]
    · rw [pow_succ', AlgEquiv.mul_apply]
      set x := (g ^ (k + 1)) a with hx
      have hxs : x ∈ s := (ih.2.1 a).mpr ha
      have hpow : a ^ (p ^ (n * (k + 1 + 1))) = (a ^ (p ^ (n * (k + 1)))) ^ (p ^ n) := by
        rw [← pow_mul, ← pow_add, show n * (k + 1) + n = n * (k + 1 + 1) by ring]
      have : g x - a ^ (p ^ (n * (k + 1 + 1))) =
          (g x - x ^ (p ^ n)) + (x - a ^ (p ^ (n * (k + 1)))) ^ (p ^ n) := by
        rw [hpow, sub_pow_char_pow]; ring
      rw [this]
      refine Valuation.map_add_lt _ (hg.2.2 _ hxs) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le (ih.2.2 a ha) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem inertAt_fixes_constants (hp : p.Prime) [CharP (Cl K) p] {w : GK K} (hw : InertAt w s) {c : Cl K}
    (hc : c ∈ kSet (K := K) p) : w c = c := by
  have hd : w c - c ∈ kSet (K := K) p := FrobeniusOnRoots.sub_mem hp (FrobeniusOnRoots.gal_mem w hc) hc
  have hv := hw.2 c (FrobeniusOnRoots.mem_u hp s hc)
  by_contra hne
  have hne' : w c - c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨m, hm, hdm⟩ := hd
  have hq := FrobeniusOnRoots.two_le hp hm
  have h1 := FiniteConstantPowers.unit_of hq hdm hne'
  rw [FrobeniusOnRoots.val_root s (by omega) h1] at hv
  exact lt_irrefl _ hv

theorem mem_kSet_of_pow_eq_one {L : ℕ} (hL : 0 < L) (hcop : Nat.Coprime p L) {z : Cl K}
    (hz : z ^ L = 1) : z ∈ kSet (K := K) p := by
  refine ⟨Nat.totient L, Nat.totient_pos.mpr hL, ?_⟩
  have hmod : p ^ Nat.totient L ≡ 1 [MOD L] := Nat.ModEq.pow_totient hcop
  have hord : orderOf z ∣ L := orderOf_dvd_of_pow_eq_one hz
  have hfo : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨L, hL, hz⟩
  have h := (hfo.pow_eq_pow_iff_modEq (n := p ^ Nat.totient L) (m := 1)).mpr (Nat.ModEq.of_dvd hord hmod)
  rw [pow_one] at h
  exact h

end FrL

end G
end PadicSections

end
