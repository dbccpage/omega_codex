import Mathlib

namespace PadicSections.G.Mv

namespace ClassAnnihilation

variable {P₂ P : Type} [AddCommGroup P₂] [AddCommGroup P]

theorem kill_of_dvd (l : ℕ) (hl : l.Prime) (b r : ℕ) (hrl : ¬ l ^ (b + 1) ∣ r) (w : P₂)
    (hw : w ∈ AddCommGroup.primaryComponent P₂ l) (hr : r • w = 0) : l ^ b • w = 0 := by
  obtain ⟨M, hM⟩ := AddCommGroup.mem_primaryComponent.1 hw
  have h1 : addOrderOf w ∣ l ^ M := addOrderOf_dvd_of_nsmul_eq_zero hM
  obtain ⟨c, hc, hcw⟩ := (Nat.dvd_prime_pow hl).1 h1
  have h2 : addOrderOf w ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hr
  rw [hcw] at h2
  have hcb : c ≤ b := by
    by_contra hcb
    exact hrl ((pow_dvd_pow l (by omega)).trans h2)
  apply addOrderOf_dvd_iff_nsmul_eq_zero.1
  rw [hcw]
  exact pow_dvd_pow l hcb

theorem alg (σ : P₂ →+ P₂) (π : P₂ →+ P) (cE e : P₂) (x : P) (l b s r : ℕ) (hl : l.Prime)
    (hE : cE ∈ AddCommGroup.primaryComponent P₂ l) (he : e ∈ AddCommGroup.primaryComponent P₂ l)
    (hσe : σ e = -e) (hσE : σ cE = cE) (hπe : π e = x) (hπE : π cE = l ^ b • x)
    (hr : ∀ w, π w = 0 → r • w = 0) (hrl : ¬ l ^ (b + 1) ∣ r)
    (hord : ∀ m : ℕ, m • x = 0 → l ^ s ∣ m) : l ^ s ∣ 2 * l ^ (2 * b) := by
  set w := cE - l ^ b • e with hw
  have hwD : w ∈ AddCommGroup.primaryComponent P₂ l :=
    sub_mem hE (AddSubgroup.nsmul_mem _ he _)
  have hπw : π w = 0 := by rw [hw, map_sub, map_nsmul, hπE, hπe, sub_self]
  have h1 : l ^ b • w = 0 := kill_of_dvd l hl b r hrl w hwD (hr w hπw)
  have h2 : l ^ b • σ w = 0 := by rw [← map_nsmul, h1, map_zero]
  have hσw : σ w = cE + l ^ b • e := by rw [hw, map_sub, map_nsmul, hσE, hσe, smul_neg, sub_neg_eq_add]
  rw [hσw] at h2
  rw [hw] at h1
  have h3 : (2 * l ^ (2 * b)) • e = 0 := by
    have h4 : (2 * l ^ (2 * b)) • e = l ^ b • (cE + l ^ b • e) - l ^ b • (cE - l ^ b • e) := by
      rw [smul_add, smul_sub, smul_smul, ← pow_add, show b + b = 2 * b by ring]
      rw [mul_nsmul', two_nsmul]
      abel
    rw [h4, h2, h1, sub_zero]
  apply hord
  rw [← hπe, ← map_nsmul, h3, map_zero]

end ClassAnnihilation

end PadicSections.G.Mv
