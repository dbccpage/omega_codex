import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.WordLengths

namespace PadicSections
namespace B
namespace DigitInduction

open BracketStrictness

section Desc
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁}

theorem prj_top (h : WordCombination₃ Λ.E) (e : ℕ) (he : h.support.sup List.length + 1 ≤ e) : prj e h = 0 := by
  ext l
  rw [prj_apply]
  split_ifs with hl
  · by_contra h0
    have := Finset.le_sup (f := List.length) (Finsupp.mem_support_iff.2 h0)
    omega
  · rfl

theorem prj_zero_P (h : WordCombination₃ Λ.E) (hP : h ∈ Λ.P) : prj 0 h = 0 := by
  ext l
  rw [prj_apply]
  split_ifs with hl
  · rw [List.length_eq_zero_iff.1 hl]; exact Λ.P_nil h hP
  · rfl

theorem desc (hsm : PrimePowSmulWeightShift) (hst : BracketWeightStrict) [Fact p.Prime] (δ : WordDerivationPair Λ r) (v j : ℕ)
    (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (k0 : Fin 3) (hk0 : ¬ (p : ℤ) ∣ u k0)
    (n T : ℕ) (hT : 1 ≤ T) (h : WordCombination₃ Λ.E) (hP : h ∈ Λ.P) (hn : h ∈ Fil p Λ.wt n)
    (hx : (p : ℤ) ^ (n + 1 - w₁) ∣ h [Λ.x k0])
    (hD : ∀ e, T + 1 ≤ e → prj e (δ.D v j u a h) ∈ Fil p Λ.wt (n + v + 1)) :
    ∀ e, T ≤ e → prj e h ∈ Fil p Λ.wt (n + 1) := by
  have main : ∀ t e, T ≤ e → h.support.sup List.length + 1 ≤ e + t →
      prj e h ∈ Fil p Λ.wt (n + 1) := by
    intro t
    induction t with
    | zero =>
      intro e _ hB
      rw [prj_top h e (by omega)]; exact AddSubgroup.zero_mem _
    | succ t ih =>
      intro e he hB
      have h1 := ih (e + 1) (by omega) (by omega)
      have h2 := hD (e + 1) (by omega)
      rw [prj_D] at h2
      have h3 : (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (e + 1) h) + a 1 • δ.der 1 (prj (e + 1) h)) ∈
          Fil p Λ.wt (n + v + 1) := by
        rw [show n + v + 1 = n + 1 + v by omega]
        refine (hsm p Λ.wt (n + 1) v _).2 (AddSubgroup.add_mem _ ?_ ?_)
        · exact zsmul_mem_fil p Λ.wt _ _ _ (δ.der_fil 0 _ _ h1)
        · exact zsmul_mem_fil p Λ.wt _ _ _ (δ.der_fil 1 _ _ h1)
      have h4 : (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj e h) ∈ Fil p Λ.wt (n + v + 1) := by
        have := AddSubgroup.sub_mem _ h2 h3
        rwa [add_sub_cancel_left] at this
      rw [show n + v + 1 = n + w₁ + 1 + j by omega] at h4
      have h5 := (hsm p Λ.wt (n + w₁ + 1) j _).1 h4
      refine hst p w₁ Λ u k0 hk0 n (prj e h) (Λ.P_deg h hP e) ?_ (prj_fil e hn) h5
      rw [prj_apply]
      split_ifs
      · exact hx
      · exact dvd_zero _
  intro e he
  exact main (h.support.sup List.length + 1) e he (by omega)

theorem raise (hsm : PrimePowSmulWeightShift) (hst : BracketWeightStrict) [Fact p.Prime] (δ : WordDerivationPair Λ r) (v j : ℕ)
    (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (k0 : Fin 3) (hk0 : ¬ (p : ℤ) ∣ u k0)
    (n : ℕ) (h : WordCombination₃ Λ.E) (hP : h ∈ Λ.P) (hn : h ∈ Fil p Λ.wt n)
    (hx : (p : ℤ) ^ (n + 1 - w₁) ∣ h [Λ.x k0])
    (hD : ∀ e, 2 ≤ e → prj e (δ.D v j u a h) ∈ Fil p Λ.wt (n + v + 1)) :
    h ∈ Fil p Λ.wt (n + 1) := by
  refine fil_of_prj fun e => ?_
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [prj_zero_P h hP]; exact AddSubgroup.zero_mem _
  · exact desc hsm hst δ v j hv u a k0 hk0 n 1 le_rfl h hP hn hx (fun e he => hD e he) e he

theorem raise_to (hsm : PrimePowSmulWeightShift) (hst : BracketWeightStrict) [Fact p.Prime] (δ : WordDerivationPair Λ r) (v j : ℕ)
    (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (k0 : Fin 3) (hk0 : ¬ (p : ℤ) ∣ u k0)
    (n₀ n₁ : ℕ) (hn01 : n₀ ≤ n₁) (h : WordCombination₃ Λ.E) (hP : h ∈ Λ.P) (hn : h ∈ Fil p Λ.wt n₀)
    (hx : (p : ℤ) ^ (n₁ - w₁) ∣ h [Λ.x k0])
    (hD : ∀ e, 2 ≤ e → prj e (δ.D v j u a h) ∈ Fil p Λ.wt (n₁ + v)) :
    h ∈ Fil p Λ.wt n₁ := by
  have : ∀ t, n₀ + t ≤ n₁ → h ∈ Fil p Λ.wt (n₀ + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hn
    | succ t ih =>
      intro ht
      rw [← Nat.add_assoc]
      refine raise hsm hst δ v j hv u a k0 hk0 _ h hP (ih (by omega))
        ((pow_dvd_pow _ (by omega)).trans hx) fun e he => fil_anti (by omega) (hD e he)
  simpa [Nat.add_sub_cancel' hn01] using this (n₁ - n₀) (by omega)

end Desc

end DigitInduction
end B
end PadicSections
