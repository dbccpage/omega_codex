import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.DifferenceUnit

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOnRoots

open HE

variable {K : Type} [Field K] (p : ℕ)

theorem val_root (u : ValuationSubring (Cl K)) {a : Cl K} {k : ℕ} (hk : k ≠ 0) (h : a ^ k = 1) :
    u.valuation a = 1 := by
  have : u.valuation a ^ k = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff_left hk).mp this

theorem two_le {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) : 2 ≤ p ^ n :=
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn

theorem mem_u {p : ℕ} (hp : p.Prime) (u : ValuationSubring (Cl K)) {c : Cl K}
    (hc : c ∈ kSet (K := K) p) : c ∈ u := by
  by_cases h0 : c = 0
  · rw [h0]; exact u.zero_mem
  obtain ⟨m, hm, hcm⟩ := hc
  have hq := two_le hp hm
  have h1 := FiniteConstantPowers.unit_of hq hcm h0
  rw [← ValuationSubring.valuation_le_one_iff, val_root u (by omega) h1]

theorem pow_mem {p : ℕ} {c : Cl K} (hc : c ∈ kSet (K := K) p) (n : ℕ) :
    c ^ (p ^ n) ∈ kSet (K := K) p := by
  obtain ⟨m, hm, hcm⟩ := hc
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hcm]

theorem sub_mem {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {x y : Cl K}
    (hx : x ∈ kSet (K := K) p) (hy : y ∈ kSet (K := K) p) : x - y ∈ kSet (K := K) p := by
  have := Fact.mk hp
  obtain ⟨n, hn, hxn, hyn⟩ := FiniteConstantPowers.common hx hy
  exact ⟨n, hn, by rw [sub_pow_char_pow, hxn, hyn]⟩

theorem gal_mem {p : ℕ} (g : GK K) {c : Cl K} (hc : c ∈ kSet (K := K) p) :
    g c ∈ kSet (K := K) p := by
  obtain ⟨m, hm, hcm⟩ := hc
  exact ⟨m, hm, by rw [← map_pow, hcm]⟩

theorem fr_const {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {ph : GK K}
    {u : ValuationSubring (Cl K)} {n : ℕ} (hF : Fr p ph u n) {c : Cl K}
    (hc : c ∈ kSet (K := K) p) : ph c = c ^ (p ^ n) := by
  have hd : ph c - c ^ (p ^ n) ∈ kSet (K := K) p := sub_mem hp (gal_mem ph hc) (pow_mem hc n)
  have hv := hF.2.2 c (mem_u hp u hc)
  by_contra hne
  have hne' : ph c - c ^ (p ^ n) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨m, hm, hdm⟩ := hd
  have hq := two_le hp hm
  have h1 := FiniteConstantPowers.unit_of hq hdm hne'
  rw [val_root u (by omega) h1] at hv
  exact lt_irrefl _ hv

theorem act_fr {ph : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (hF : Fr p ph u n) :
    act ph u = u := by
  ext a
  unfold act
  rw [ValuationSubring.mem_comap]
  have := hF.2.1 (ph.symm a)
  simp only [AlgEquiv.apply_symm_apply] at this
  change ph.symm a ∈ u ↔ a ∈ u
  exact this.symm

end FrobeniusOnRoots
end G
end PadicSections
