import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.DegreeOneVanishing

namespace PadicSections
namespace B
namespace NormalFormDeepening

theorem choose12 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (x : ℤ) :
    ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ ¬ (p : ℤ) ∣ x + c := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h => hpz.not_isUnit (isUnit_of_dvd_one h)
  by_cases h : (p : ℤ) ∣ x + 1
  · refine ⟨2, not_dvd_two_of_three_le p hp, fun h2 => hp1 ?_⟩
    have := dvd_sub h2 h
    have e1 : x + 2 - (x + 1) = 1 := by ring
    rwa [e1] at this
  · exact ⟨1, hp1, h⟩

theorem coef_test {p : ℕ} [Fact p.Prime] {w₁ r v j i i₁ wmax : ℕ} {Λ : WeightedWordData p w₁}
    (hn : RankThreeNumericalBounds p w₁ r v j i i₁) (hw : ∀ e, Λ.wt e ≤ wmax) {F : Type} [Group F]
    {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} (hδ : CConst δ i i₁) {G : Type} [Group G]
    {α : G →* MulAut F} (s : PencilAction Φ δ v j G α) {c : G → F} (hc : IsCocycle α c) {N : ℕ}
    (hN : v + r + wmax ≤ N) (hF : IsCocycleNormalForm Φ s i N (r - i) c) (g : G) (hg : s.Test g) :
    ∃ ν : ℤ, (p : ℤ) ^ (N - v - w₁ - i) ∣ ν ∧ ∀ e, (p : ℤ) ^ (N + (r - i) - Λ.wt e) ∣
      Φ.sg N (c g) [e] - (p : ℤ) ^ v * ν * MulVecOnLetters Λ (MatG s g) (s.u g) e := by
  obtain ⟨ν, hν, hmem⟩ := cl3_deg1 p w₁ r v j i i₁ wmax Λ hn hw F Φ δ hδ G α s c hc N hN hF g hg
  refine ⟨ν, hν, fun e => ?_⟩
  have := fil_letter hmem e
  rw [D_vec] at this
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
    der_vec] at this
  rw [Vf_MatG_eq_add_Au]
  convert this using 2


theorem normalFormDegreeOneStep_holds : NormalFormDegreeOneStep := by
  intro p _ w₁ r v j i i₁ wmax Λ hn hw F _ Φ δ hδ G _ α s c hc N hN hF
  have hF' := hF
  obtain ⟨hS, -, hH⟩ := hF'
  have hv := hn.hv
  have hi := hn.hi
  have hi₁ := hn.hi₁
  have hp5 := hn.p5
  have hwr := hn.hw
  have hw0 := hw (Λ.x 0)
  rw [Λ.x_wt] at hw0
  have hNw : w₁ ≤ N := by omega
  have hrv : r ≤ v := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨TT, hTT⟩ : ∃ TT : G → Λ.E → ℤ, ∀ g e, TT g e =
      if Λ.wt e = w₁ then Φ.sg N (c g) [e] / (p : ℤ) ^ (N - w₁) else 0 := ⟨_, fun _ _ => rfl⟩
  have hspec : ∀ g e, Λ.wt e = w₁ → Φ.sg N (c g) [e] = (p : ℤ) ^ (N - w₁) * TT g e := by
    intro g e he
    rw [hTT, if_pos he]
    have := fil_letter (Φ.auxElement_mem N hNw _ (hS g)) e
    rw [he] at this
    exact (Int.mul_ediv_cancel' this).symm
  have hoff : ∀ g e, Λ.wt e ≠ w₁ → TT g e = 0 := fun g e he => by rw [hTT, if_neg he]
  have hVoff : ∀ g u e, Λ.wt e ≠ w₁ → MulVecOnLetters Λ (MatG s g) u e = 0 := fun g u e he => by
    rw [Vf_MatG_eq_add_Au, Au_eq_zero_of_wt_ne (δ := δ) 0 u e he, Au_eq_zero_of_wt_ne (δ := δ) 1 u e he]; ring
  have hadd : ∀ g h e, (p : ℤ) ^ r ∣ TT (g * h) e - TT g e - TT h e := by
    intro g h e
    by_cases he : Λ.wt e = w₁
    · have := fil_letter (cocycleSymbolAdditive_holds p w₁ r v j Λ F Φ δ G α s hrv c hc N hNw hS g h) e
      rw [he] at this
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at this
      rw [hspec _ e he, hspec _ e he, hspec _ e he,
        show N + r - w₁ = (N - w₁) + r by omega, pow_add] at this
      have e1 : (p : ℤ) ^ (N - w₁) * TT (g * h) e - ((p : ℤ) ^ (N - w₁) * TT g e +
          (p : ℤ) ^ (N - w₁) * TT h e) = (p : ℤ) ^ (N - w₁) * (TT (g * h) e - TT g e - TT h e) := by
        ring
      rw [e1] at this
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 this
    · simp [hoff _ e he]
  have hcore : ∀ g, s.Test g → ∃ κ : ℤ, ∀ e,
      (p : ℤ) ^ r ∣ (p : ℤ) ^ i * TT g e - κ * MulVecOnLetters Λ (MatG s g) (s.u g) e := by
    intro g hg
    obtain ⟨ν, ⟨κ, rfl⟩, hν⟩ := coef_test hn hw hδ s hc hN hF g hg
    refine ⟨κ, fun e => ?_⟩
    by_cases he : Λ.wt e = w₁
    · have := hν e
      rw [he, hspec g e he, show N + (r - i) - w₁ = (N - w₁ - i) + r by omega, pow_add] at this
      have e1 : (p : ℤ) ^ (N - w₁) * TT g e - (p : ℤ) ^ v * ((p : ℤ) ^ (N - v - w₁ - i) * κ) *
          MulVecOnLetters Λ (MatG s g) (s.u g) e = (p : ℤ) ^ (N - w₁ - i) *
          ((p : ℤ) ^ i * TT g e - κ * MulVecOnLetters Λ (MatG s g) (s.u g) e) := by
        have hpw1 : (p : ℤ) ^ (N - w₁) = (p : ℤ) ^ (N - w₁ - i) * (p : ℤ) ^ i := by
          rw [← pow_add]; congr 1; omega
        have hpw2 : (p : ℤ) ^ v * (p : ℤ) ^ (N - v - w₁ - i) = (p : ℤ) ^ (N - w₁ - i) := by
          rw [← pow_add]; congr 1; omega
        rw [hpw1]
        linear_combination (-(κ * MulVecOnLetters Λ (MatG s g) (s.u g) e)) * hpw2
      rw [e1] at this
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 this
    · simp [hoff _ e he, hVoff _ _ e he]
  have hall := all_div s TT (by omega) hδ (by omega) (by omega) (by omega) hadd hcore
  have htest : ∀ g, s.Test g → Φ.sg N (c g) ∈ Fil p Λ.wt (N + 1) := by
    intro g hg
    refine fil_of_prj fun d => ?_
    rcases Nat.lt_trichotomy d 1 with hd | rfl | hd
    · obtain rfl : d = 0 := by omega
      intro l; rw [prj_apply]
      split_ifs with h
      · rw [List.length_eq_zero_iff.1 h, Λ.P_nil _ (Φ.symbol_mem_P N hNw _ (hS g))]; exact dvd_zero _
      · exact dvd_zero _
    · intro l; rw [prj_apply]
      split_ifs with h
      · obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 h
        simp only [wordWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases he : Λ.wt e = w₁
        · rw [hspec g e he, he, show N + 1 - w₁ = (N - w₁) + 1 by omega, pow_succ]
          exact mul_dvd_mul_left _ (hall g e)
        · obtain ⟨ν, -, hν⟩ := coef_test hn hw hδ s hc hN hF g hg
          have := hν e
          rw [hVoff g _ e he, mul_zero, sub_zero] at this
          exact (pow_dvd_pow _ (by omega)).trans this
      · exact dvd_zero _
    · exact fil_mono (by omega) (hH g d (by omega))
  intro g
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  obtain ⟨c1, hc1, hc1'⟩ := choose12 p (by omega) (s.u g 0)
  obtain ⟨c2, hc2, hc2'⟩ := choose12 p (by omega) (s.a g 0)
  obtain ⟨h, th⟩ := exists_trk_pencil_combination s TT (Pi.single 0 c1) c2 0
  have ts1 : s.Test h := test_of s TT (c := c2) (d := 0) hδ (by omega) th 0 (by simpa using hc1) hc2
  have tgh : Trk s TT (g * h) (s.u g + Pi.single 0 c1) (Mab δ (s.a g 0 + c2) (s.a g 1))
      (TT g + TT h) :=
    hasClass_congr s TT (hasClass_mul s TT hadd (hasClass_self s TT g) th) rfl
      (by rw [letterMatrix_eq_add s g]; funext e e'; simp [Mab]; ring) rfl
  have ts2 : s.Test (g * h) := test_of s TT hδ (by omega) tgh 0 (by simpa using hc1') hc2'
  have hgh := cocycleSymbolAdditive_holds p w₁ r v j Λ F Φ δ G α s hrv c hc N hNw hS g h
  have hθ : Φ.sg N (c g) ∈ Fil p Λ.wt (N + 1) := by
    have := sub_mem (sub_mem (htest _ ts2) (htest _ ts1)) (fil_mono (by omega) hgh)
    have e1 : Φ.sg N (c (g * h)) - Φ.sg N (c h) -
        (Φ.sg N (c (g * h)) - (Φ.sg N (c g) + Φ.sg N (c h))) = Φ.sg N (c g) := by abel
    rwa [e1] at this
  exact (Φ.auxiliary_compat N (N + 1) hNw (by omega) (by omega) (c g) (hS g)).1 hθ

end NormalFormDeepening
end B
end PadicSections
