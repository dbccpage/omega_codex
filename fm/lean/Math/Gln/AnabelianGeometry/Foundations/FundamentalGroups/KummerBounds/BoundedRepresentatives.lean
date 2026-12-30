import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.DegreeModPowers

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_functionDegree_mul_pow_le (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℕ} (hg : IsGenus K F g)
    {l : ℕ} (hl : 0 < l) (S : Finset (HPlace K F)) (f : Fˣ) (hf : f ∈ twU K F S l) :
    ∃ h : Fˣ, functionDegree₂ K F ((f : F) * (h : F) ^ l) ≤ l * (g + S.card) := by
  classical
  haveI := hK
  obtain ⟨-, hunif, hdivex, hL0, hinf, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨D, hD, hDl⟩ := hf
  have hl0 : (0:ℤ) < l := by exact_mod_cast hl
  set Q : HDiv K F := D.mapRange (fun n => n / (l:ℤ)) (by simp) with hQdef
  set R : HDiv K F := D.mapRange (fun n => n % (l:ℤ)) (by simp) with hRdef
  have hQR : ∀ V, D V = (l:ℤ) * Q V + R V := fun V => by
    simp only [hQdef, hRdef, Finsupp.mapRange_apply]; exact (Int.mul_ediv_add_emod (D V) l).symm
  have hR0 : ∀ V, 0 ≤ R V := fun V => by
    simp only [hRdef, Finsupp.mapRange_apply]; exact Int.emod_nonneg _ hl0.ne'
  have hRl : ∀ V, R V ≤ l := fun V => by
    simp only [hRdef, Finsupp.mapRange_apply]; exact (Int.emod_lt_of_pos _ hl0).le
  have hRS : ∀ V, V ∉ S → R V = 0 := fun V hV => by
    simp only [hRdef, Finsupp.mapRange_apply]; exact Int.emod_eq_zero_of_dvd (hDl V hV)
  have hD0 : D.deg = 0 :=
    PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions K F hF D ⟨(f : F), f.ne_zero, hD⟩
  have hDeq : D = (l:ℤ) • Q + R := by
    ext V; rw [hQR V, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hRdeg0 : 0 ≤ R.deg := divisor_deg_nonneg hR0
  have hRdegS : R.deg ≤ (l:ℤ) * S.card := by
    rw [← deg_sum_single_eq_mul_card₂ S hdeg (l:ℤ)]
    apply divisor_deg_mono
    intro V
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
    split_ifs with hV
    · exact hRl V
    · rw [hRS V hV]
  have hsum : (l:ℤ) * Q.deg + R.deg = 0 := by
    rw [← hD0, hDeq, deg_add_eq_add_deg, deg_smul_eq_mul_deg]
  have hQle : Q.deg ≤ 0 := by nlinarith
  have hQge : -(S.card : ℤ) ≤ Q.deg := by nlinarith
  haveI : Nonempty (HPlace K F) := Infinite.nonempty _
  let P0 : HPlace K F := Classical.arbitrary _
  set c : ℤ := (g : ℤ) - Q.deg with hc
  have hc0 : 0 ≤ c := by omega
  set D2 : HDiv K F := Q + Finsupp.single P0 c with hD2
  have hdegreeD : D2.deg = g := by
    rw [hD2, deg_add_eq_add_deg, divisor_deg_single₇, hdeg P0]; push_cast; omega
  have hdim := (hg.1 D2).2
  rw [hdegreeD] at hdim
  obtain ⟨h0, hh0, hne⟩ : ∃ h0 : F, InL D2 h0 ∧ h0 ≠ 0 := by
    by_contra H
    push_neg at H
    have hbot : LSp D2 = ⊥ := Submodule.span_eq_bot.2 fun x hx => H x hx
    rw [hbot, finrank_bot] at hdim
    push_cast at hdim
    omega
  obtain ⟨Dh, hDh⟩ := hdivex h0 hne
  have hDhge : ∀ V, -(D2 V) ≤ Dh V := by
    intro V
    obtain ⟨t, ht⟩ := hunif V
    by_contra hlt
    push_neg at hlt
    have h1 := valuation_zpow_lt_of_isUnif ht hlt
    have h2 := hh0 V t ht
    rw [hDh V t ht] at h2
    exact absurd (lt_of_le_of_lt h2 h1) (lt_irrefl _)
  set E' : HDiv K F := D + (l:ℤ) • Dh with hE'
  have hE'div : IsDivOf K F ((f : F) * h0 ^ l) E' := by
    intro V t ht
    rw [map_mul, map_pow, hD V t ht, hDh V t ht, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (Voc_unif_ne_zero V ht)]
    congr 1
    rw [hE', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hpole : ∀ V, poleDiv E' V ≤ ((l:ℤ) • (Finsupp.single P0 c : HDiv K F)) V := by
    intro V
    have e1 : poleDiv E' V = max 0 (-(E' V)) := by simp [poleDiv]
    rw [e1, Finsupp.smul_apply, smul_eq_mul]
    have e2 : E' V = (l:ℤ) * Q V + R V + (l:ℤ) * Dh V := by
      rw [hE', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hQR V]
    have e3 := hDhge V
    rw [hD2, Finsupp.add_apply] at e3
    have e4 : 0 ≤ (Finsupp.single P0 c : HDiv K F) V := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    have e5 := hR0 V
    apply max_le (mul_nonneg hl0.le e4)
    rw [e2]
    nlinarith
  have hpdeg : (poleDiv E').deg ≤ (l:ℤ) * c := by
    have := divisor_deg_mono hpole
    rwa [deg_smul_eq_mul_deg, divisor_deg_single₇, hdeg P0, Nat.cast_one, mul_one] at this
  refine ⟨Units.mk0 h0 hne, ?_⟩
  simp only [Units.val_mk0]
  by_cases halg : IsAlgebraic K ((f : F) * h0 ^ l)
  · obtain ⟨a, ha⟩ := hF.2.2 _ halg
    rw [← ha, (fdegFacts_of_deg_poleDivisor K F (g : ℤ) (fdeg_eq_deg_poleDivisor K F (g : ℤ)) hK hF hg).1 a]
    exact Nat.zero_le _
  · have key := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F (g : ℤ)) hK hF hg hunif hdeg hL0 halg hE'div
    have : (functionDegree₂ K F ((f : F) * h0 ^ l) : ℤ) ≤ (l : ℤ) * (g + S.card) := by
      rw [key]; nlinarith
    exact_mod_cast this

end UltralimitFunctionField
end G
end PadicSections
