import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.WeightedSum
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places

section cutb
variable {B : Places} {G : Type}

def OnePlusVariablesSeries : MvPowerSeries B.P ℝ := fun μ => if μ = 0 then 1 else if ∃ p, μ = Finsupp.single p 1 then 1 else 0

theorem NN_Es : NN (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) := fun μ => by
  show 0 ≤ (if μ = 0 then (1 : ℝ) else if ∃ p, μ = Finsupp.single p 1 then 1 else 0)
  split_ifs <;> norm_num

theorem coeff_Es_le (μ : B.P →₀ ℕ) : MvPowerSeries.coeff μ (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) ≤
    (if μ = 0 then 1 else 0) + (if ∃ p, μ = Finsupp.single p 1 then 1 else 0) := by
  show (if μ = 0 then (1 : ℝ) else if ∃ p, μ = Finsupp.single p 1 then 1 else 0) ≤ _
  split_ifs <;> norm_num

theorem coeff_mul_coeff_le_coeff_onePlusVariablesSeries_sq (μ a b : B.P →₀ ℕ) (h : a + b = μ) :
    MvPowerSeries.coeff a (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * MvPowerSeries.coeff b OnePlusVariablesSeries ≤
      MvPowerSeries.coeff μ ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := by
  rw [MvPowerSeries.coeff_mul]
  exact Finset.single_le_sum (f := fun q : (B.P →₀ ℕ) × (B.P →₀ ℕ) => MvPowerSeries.coeff q.1 (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) *
    MvPowerSeries.coeff q.2 OnePlusVariablesSeries) (fun q _ => mul_nonneg (NN_Es _) (NN_Es _))
    (show ((a, b) : (B.P →₀ ℕ) × (B.P →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal μ from
      Finset.HasAntidiagonal.mem_antidiagonal.2 h)

theorem coeff_single_Es (p : B.P) : MvPowerSeries.coeff (Finsupp.single p 1) (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) = 1 := by
  show (if Finsupp.single p 1 = 0 then (1 : ℝ) else if ∃ q, Finsupp.single p 1 = Finsupp.single q 1 then 1 else 0) = 1
  rw [if_neg (by simp), if_pos ⟨p, rfl⟩]

theorem coeff_zero_onePlusVariablesSeries : MvPowerSeries.coeff 0 (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) = 1 := by
  show (if (0 : B.P →₀ ℕ) = 0 then (1 : ℝ) else if ∃ p, (0 : B.P →₀ ℕ) = Finsupp.single p 1 then 1 else 0) = 1
  rw [if_pos rfl]

def LinearQuadraticMajorant (l : B.P → G → ℂ) (g : G) : MvPowerSeries B.P ℝ := fun μ =>
  ‖MvPowerSeries.coeff μ (lin l - (1 / 2 : ℂ) • quad : MvPowerSeries B.P (G → ℂ)) g‖

theorem Lr_nn (l : B.P → G → ℂ) (g : G) : NN (LinearQuadraticMajorant l g) := fun μ => by
  show (0 : ℝ) ≤ ‖MvPowerSeries.coeff μ (lin l - (1 / 2 : ℂ) • quad : MvPowerSeries B.P (G → ℂ)) g‖
  exact norm_nonneg _

theorem Lr_le (l : B.P → G → ℂ) (g : G) (Bx : ℝ) (hB0 : 0 ≤ Bx) (hB : ∀ p, ‖l p g‖ ≤ Bx) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (LinearQuadraticMajorant l g) ≤ (Bx + 1) * MvPowerSeries.coeff μ ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := by
  have hlin : ‖(lin l : MvPowerSeries B.P (G → ℂ)) μ g‖ ≤ if ∃ p, μ = Finsupp.single p 1 then Bx else 0 := by
    show ‖(∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0) g‖ ≤ _
    split_ifs with h
    · obtain ⟨p, rfl⟩ := h
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton, if_pos rfl]
      exact hB p
    · rw [Finset.sum_eq_zero fun p _ => if_neg fun e => h ⟨p, e⟩]
      simp
  have hquad : ‖(quad : MvPowerSeries B.P (G → ℂ)) μ g‖ ≤
      if ∃ s, μ = Finsupp.single s 1 + Finsupp.single (bar s) 1 then 2 else 0 := by
    show ‖(∑ s ∈ μ.support, if μ = Finsupp.single s 1 + Finsupp.single (bar s) 1 then (1 : G → ℂ) else 0) g‖ ≤ _
    rw [Finset.sum_apply]
    split_ifs with h
    · obtain ⟨s, hs⟩ := h
      refine (norm_sum_le _ _).trans ?_
      calc ∑ x ∈ μ.support, ‖(if μ = Finsupp.single x 1 + Finsupp.single (bar x) 1 then (1 : G → ℂ) else 0) g‖
          ≤ ∑ x ∈ μ.support, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> simp
        _ = μ.support.card := by simp
        _ ≤ 2 := by
            rw [hs]
            have := Finset.card_le_card (Finsupp.support_add (g₁ := Finsupp.single s 1) (g₂ := Finsupp.single (bar s) 1))
            have h1 := Finset.card_union_le (Finsupp.single s 1).support (Finsupp.single (bar s) 1).support
            have h2 : (Finsupp.single s 1).support.card ≤ 1 := by
              rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
            have h3 : (Finsupp.single (bar s) 1).support.card ≤ 1 := by
              rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
            exact_mod_cast (this.trans h1).trans (by omega)
    · rw [Finset.sum_eq_zero fun s _ => by rw [if_neg fun e => h ⟨s, e⟩]; rfl]
      simp
  have hmain : MvPowerSeries.coeff μ (LinearQuadraticMajorant l g) ≤
      (if ∃ p, μ = Finsupp.single p 1 then Bx else 0) +
        (if ∃ s, μ = Finsupp.single s 1 + Finsupp.single (bar s) 1 then 1 else 0) := by
    show ‖((lin l : MvPowerSeries B.P (G → ℂ)) μ - (1 / 2 : ℂ) • (quad : MvPowerSeries B.P (G → ℂ)) μ) g‖ ≤ _
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_sub_le _ _).trans (add_le_add hlin ?_)
    rw [norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    split_ifs at hquad ⊢ <;> linarith [norm_nonneg ((quad : MvPowerSeries B.P (G → ℂ)) μ g)]
  have hEE0 : 0 ≤ MvPowerSeries.coeff μ ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := coeffNonneg_mul NN_Es NN_Es μ
  refine hmain.trans ?_
  have hs : (∃ p, μ = Finsupp.single p 1) → 1 ≤ MvPowerSeries.coeff μ ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := by
    rintro ⟨p, rfl⟩
    have := coeff_mul_coeff_le_coeff_onePlusVariablesSeries_sq (Finsupp.single p 1) 0 (Finsupp.single p 1) (zero_add _)
    rwa [coeff_zero_onePlusVariablesSeries, coeff_single_Es, one_mul] at this
  have hp : (∃ s, μ = Finsupp.single s 1 + Finsupp.single (bar s) 1) →
      1 ≤ MvPowerSeries.coeff μ ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := by
    rintro ⟨s, rfl⟩
    have := coeff_mul_coeff_le_coeff_onePlusVariablesSeries_sq _ (Finsupp.single s 1) (Finsupp.single (bar s) 1) rfl
    rwa [coeff_single_Es, coeff_single_Es, one_mul] at this
  by_cases h1 : ∃ p, μ = Finsupp.single p 1
  · rw [if_pos h1]
    have := hs h1
    split_ifs <;> nlinarith
  · rw [if_neg h1]
    split_ifs with h2
    · have := hp h2; nlinarith
    · nlinarith

theorem weightedSum_Es_le (F : Finset (B.P →₀ ℕ)) (w : B.P → ℝ) (hw : ∀ p, 0 ≤ w p) (hs : Summable w) :
    WeightedCoefficientSum F w OnePlusVariablesSeries ≤ 1 + ∑' p, w p := by
  unfold WeightedCoefficientSum
  calc ∑ μ ∈ F, mw w μ * MvPowerSeries.coeff μ (OnePlusVariablesSeries : MvPowerSeries B.P ℝ)
      ≤ ∑ μ ∈ F, (mw w μ * (if μ = 0 then 1 else 0) + (if ∃ p, μ = Finsupp.single p 1 then mw w μ else 0)) :=
        Finset.sum_le_sum fun μ _ => by
          have := mul_le_mul_of_nonneg_left (coeff_Es_le μ) (mw_nonneg_of_nonneg w hw μ)
          split_ifs at this ⊢ <;> linarith
    _ = ∑ μ ∈ F, mw w μ * (if μ = 0 then 1 else 0) + ∑ μ ∈ F, (if ∃ p, μ = Finsupp.single p 1 then mw w μ else 0) :=
        Finset.sum_add_distrib
    _ ≤ 1 + ∑' p, w p := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_congr rfl fun μ _ => (by rw [mul_ite, mul_one, mul_zero] :
            mw w μ * (if μ = 0 then (1 : ℝ) else 0) = if μ = 0 then mw w μ else 0), Finset.sum_ite_eq']
          split_ifs <;> simp [mw]
        · have hinj : Set.InjOn (fun p : B.P => Finsupp.single p 1) ((fun p : B.P => Finsupp.single p 1) ⁻¹' ↑F) :=
            fun a _ b _ e => (Finsupp.single_left_inj one_ne_zero).1 e
          rw [← Finset.sum_preimage (fun p : B.P => Finsupp.single p 1) F hinj
            (fun μ => if ∃ p, μ = Finsupp.single p 1 then mw w μ else 0)
            (fun μ _ hμ => if_neg fun ⟨p, e⟩ => hμ ⟨p, e.symm⟩)]
          calc ∑ p ∈ F.preimage (fun p : B.P => Finsupp.single p 1) hinj,
                (if ∃ q, Finsupp.single p 1 = Finsupp.single q 1 then mw w (Finsupp.single p 1) else 0)
              = ∑ p ∈ F.preimage (fun p : B.P => Finsupp.single p 1) hinj, w p :=
                Finset.sum_congr rfl fun p _ => by rw [if_pos ⟨p, rfl⟩]; simp [mw]
            _ ≤ ∑' p, w p := hs.sum_le_tsum _ fun p _ => hw p

end cutb
end ArtinGaloisProofs.a12_s12
