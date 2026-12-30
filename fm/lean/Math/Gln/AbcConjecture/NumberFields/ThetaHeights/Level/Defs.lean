module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

def siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2

def siegelDenom (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def detDenom (g : ℕ) : ℕ := 2 * (siegelDim g + 1).factorial * (siegelDim g + 1) * 2 ^ (siegelDim g + 1)

def levelAt (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * detDenom g

def thetaLevel (g : ℕ) : ℕ := 2 * levelAt g (siegelDenom g)

def ClassMomentGood (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖classMoment s M τ (fun j => (v j : ℝ) / M) 0 -
          monomialWeight s (fun j => (v j : ℝ) / M) * thetaTerm τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖thetaTerm τ 0 fun j => (v j : ℝ) / M‖

def RadicalGood (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖thetaTerm τ 0 u‖ / 2 ≤ ‖classMoment 0 M τ u fun j => (b j : ℂ)‖

def AnalyticGood (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, ClassMomentGood g' c (1 / detDenom g') M ∧ RadicalGood g' c M

theorem SiegelSet.anti {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelSet c τ) :
    SiegelSet c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem ClassMomentGood.mono {g M : ℕ} {c δ δ' : ℝ} (h : ClassMomentGood g c δ M) (hδ : δ ≤ δ') :
    ClassMomentGood g c δ' M := by
  intro τ hτ v hv s hs
  refine (h τ hτ v hv s hs).trans ?_
  gcongr

theorem AnalyticGood.mono {g g' M : ℕ} {c c' : ℝ} (h : AnalyticGood g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    AnalyticGood g' c' M := by
  intro g'' hg''
  obtain ⟨h₁, h₂⟩ := h g'' (hg''.trans hg)
  exact ⟨fun τ hτ => h₁ τ (SiegelSet.anti hc hτ), fun τ hτ => h₂ τ (SiegelSet.anti hc hτ)⟩

theorem two_le_detDenom (g : ℕ) : 2 ≤ detDenom g := by
  unfold detDenom
  have h₁ := (siegelDim g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (siegelDim g + 1) := by positivity
  have h₃ : 0 < siegelDim g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem card_option_siegelIndex (g : ℕ) : Fintype.card (Option (SiegelIndex g)) = siegelDim g + 1 := by
  rw [Fintype.card_option, siegelDim, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem siegelDenom_pos (g : ℕ) : 0 < siegelDenom g := by
  unfold siegelDenom
  positivity

theorem siegelDenom_mono {g g' : ℕ} (h : g' ≤ g) : siegelDenom g' ≤ siegelDenom g := by
  unfold siegelDenom
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem detDenom_mono {g g' : ℕ} (h : g' ≤ g) : detDenom g' ≤ detDenom g := by
  have hs : siegelDim g' + 1 ≤ siegelDim g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold detDenom
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end AbcNumberFields.ThetaHeights
