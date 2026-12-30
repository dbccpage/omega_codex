import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.SymplecticCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne

theorem schur_bd_y (n : ℕ) {r r' : ℝ} (r0 : 0 ≤ r) (h2 : r < r') (h3 : r' ≤ 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (μ : UnitaryLift.Dom n) (y : Fin n → ℂ), (∀ i, ‖y i‖ ≤ r) →
      ‖SymplecticTransfer.schur μ.1 y‖ ≤ C₀ * ∏ i, r' ^ μ.1 i := by
  obtain ⟨D, D0, hD⟩ := WhittakerFunctionals.hc_geo n r0 h2
  have p : 0 < r' := r0.trans_lt h2
  refine ⟨n.factorial * (D * r' ^ (-(n : ℤ))) ^ n, by positivity, fun μ y hy => ?_⟩
  set L := SymplecticTransfer.lastZ μ.1 with hL
  have hL0 : 0 ≤ L := μ.2.2
  have hb : ‖(Matrix.of fun i j : Fin n => SymplecticTransfer.hc y (μ.1 i - L - i + j)).det‖ ≤
      n.factorial * ∏ i, (D * r' ^ (-(n : ℤ)) * r' ^ (μ.1 i - L)) := WhittakerFunctionals.det_rows fun i j => by
    have := i.2
    refine (hD y (by simp) hy _).trans ?_
    rw [mul_assoc, ← zpow_add₀ p.ne']
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ p h3 (by omega)) D0
  have hc : ‖(∏ i, y i) ^ L‖ ≤ ∏ _i : Fin n, r' ^ L := by
    rw [norm_zpow, norm_prod, Finset.prod_zpow]
    exact zpow_le_zpow_left₀ hL0 (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hy i).trans h2.le)
  have e : ∀ i, r' ^ L * (D * r' ^ (-(n : ℤ)) * r' ^ (μ.1 i - L)) = (D * r' ^ (-(n : ℤ))) * r' ^ μ.1 i := by
    intro i
    calc r' ^ L * (D * r' ^ (-(n : ℤ)) * r' ^ (μ.1 i - L)) = (D * r' ^ (-(n : ℤ))) * (r' ^ L * r' ^ (μ.1 i - L)) := by
          ring
      _ = _ := by rw [← zpow_add₀ p.ne']; congr 2; ring
  rw [SymplecticTransfer.schur, norm_mul]
  calc _ ≤ (∏ _i : Fin n, r' ^ L) * (n.factorial * ∏ i, (D * r' ^ (-(n : ℤ)) * r' ^ (μ.1 i - L))) :=
        mul_le_mul hc hb (norm_nonneg _) (by positivity)
    _ = n.factorial * ∏ i, (r' ^ L * (D * r' ^ (-(n : ℤ)) * r' ^ (μ.1 i - L))) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
    _ = _ := by
        simp only [e]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

theorem symplecticCharacter_bd (n : ℕ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (μ : UnitaryLift.Dom n) (t : Fin n ⊕ Fin n → ℂ), (∀ a, ‖t a‖ ≤ 1) →
      ‖UnitaryLift.symplecticCharacter μ.1 t‖ ≤ C₁ * ∏ i, ρ ^ μ.1 i := by
  obtain ⟨C, C0, hC⟩ := WhittakerFunctionals.hc_geo (2 * n) zero_le_one hρ
  have pρ : 0 < ρ := one_pos.trans hρ
  refine ⟨n.factorial * (2 * C * ρ ^ (n : ℤ)) ^ n, by positivity, fun μ t ht => ?_⟩
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  have a : ‖UnitaryLift.symplecticCharacter μ.1 t‖ ≤ n.factorial * ∏ i, (2 * C * ρ ^ (n : ℤ) * ρ ^ μ.1 i) := WhittakerFunctionals.det_rows fun i j => by
    have k : ∀ e : ℤ, e ≤ n + μ.1 i → ‖SymplecticTransfer.hc t e‖ ≤ C * (ρ ^ (n : ℤ) * ρ ^ μ.1 i) := fun e he =>
      (hC t hcard ht e).trans (mul_le_mul_of_nonneg_left
        (by rw [← zpow_add₀ pρ.ne']; exact zpow_le_zpow_right₀ hρ.le he) C0)
    have := j.2
    have hX : 0 ≤ ρ ^ (n : ℤ) * ρ ^ μ.1 i := by positivity
    simp only [of_apply]
    split_ifs
    · exact (k _ (by omega)).trans (by nlinarith)
    · exact (norm_add_le _ _).trans ((add_le_add (k _ (by omega)) (k _ (by omega))).trans (le_of_eq (by ring)))
  refine a.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem lastZ_eq_apply_last₂ {m : ℕ} (l : Fin (m + 1) → ℤ) : SymplecticTransfer.lastZ l = l (Fin.last m) := by
  unfold SymplecticTransfer.lastZ
  rw [dotProduct, Finset.sum_eq_single (Fin.last m)]
  · simp [SymplecticTransfer.eA]
  · intro b _ hb
    have : (b : ℕ) + 1 ≠ m + 1 := by
      intro h; apply hb; ext; simp; omega
    simp only [SymplecticTransfer.eA, if_neg this, zero_mul]
  · simp

theorem mix_le {n : ℕ} (μ ν : UnitaryLift.Dom n) (a : Fin (2 * n + 1)) (ha : n ≤ a.val) : UnitaryLift.mix μ.1 ν.1 a ≤ 0 := by
  unfold UnitaryLift.mix
  split_ifs with h1 h2
  · omega
  · exact le_refl _
  · simp only [Left.neg_nonpos_iff]; exact WhittakerFunctionals.Dom.nonneg ν _

theorem rho_negL {n : ℕ} (μ ν : UnitaryLift.Dom n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ρ ^ (-SymplecticTransfer.lastZ (UnitaryLift.mix μ.1 ν.1)) ≤ ∏ i, ρ ^ ν.1 i := by
  rw [lastZ_eq_apply_last₂]
  have h1 : ∀ i, 1 ≤ ρ ^ ν.1 i := fun i => one_le_zpow₀ hρ (WhittakerFunctionals.Dom.nonneg ν i)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : UnitaryLift.mix μ.1 ν.1 (Fin.last (2 * 0)) = 0 := by unfold UnitaryLift.mix; simp
    rw [this]; simp
  · have : UnitaryLift.mix μ.1 ν.1 (Fin.last (2 * n)) = -ν.1 ⟨0, hn⟩ := by
      unfold UnitaryLift.mix
      rw [dif_neg (by rw [Fin.val_last]; omega), dif_neg (by rw [Fin.val_last]; omega)]
      exact congrArg (fun i => -ν.1 i) (Fin.ext (by simp))
    rw [this, neg_neg, Fintype.prod_eq_mul_prod_compl (⟨0, hn⟩ : Fin n)]
    exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun i _ => h1 i)

theorem schur_mix_bd (n : ℕ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (μ ν : UnitaryLift.Dom n) (t : Fin (2 * n + 1) → ℂ), (∀ a, ‖t a‖ = 1) →
      ‖SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) t‖ ≤ C₂ * ((∏ i, ρ ^ μ.1 i) * (∏ i, ρ ^ ν.1 i) ^ (2 * n + 1)) := by
  obtain ⟨C, C0, hC⟩ := WhittakerFunctionals.hc_geo (2 * n + 1) zero_le_one hρ
  have pρ : 0 < ρ := one_pos.trans hρ
  refine ⟨(2 * n + 1).factorial * (C * ρ ^ ((2 * n + 1 : ℕ) : ℤ)) ^ (2 * n + 1), by positivity, fun μ ν t ht => ?_⟩
  set lam := UnitaryLift.mix μ.1 ν.1 with hlam
  set L := SymplecticTransfer.lastZ lam with hL
  have hb : ‖(Matrix.of fun i j : Fin (2 * n + 1) => SymplecticTransfer.hc t (lam i - L - i + j)).det‖ ≤
      (2 * n + 1).factorial * ∏ i, (C * ρ ^ ((2 * n + 1 : ℕ) : ℤ) * ρ ^ (lam i - L)) := WhittakerFunctionals.det_rows fun i j => by
    have := j.2
    refine (hC t (by simp) (fun a => (ht a).le) _).trans ?_
    rw [mul_assoc, ← zpow_add₀ pρ.ne']
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hρ.le (by push_cast; omega)) C0
  have hc : ‖(∏ i, t i) ^ L‖ = 1 := by
    rw [norm_zpow, norm_prod]; simp [ht]
  have hh : ∀ a, ρ ^ (lam a - L) ≤ ρ ^ (if a.val < n then lam a else 0) * ρ ^ (-L) := by
    intro a
    rw [← zpow_add₀ pρ.ne']
    refine zpow_le_zpow_right₀ hρ.le ?_
    split_ifs with h
    · exact le_of_eq (by ring)
    · have := mix_le μ ν a (not_lt.mp h); rw [← hlam] at this; linarith
  have hprod : ∏ a, ρ ^ (if a.val < n then lam a else 0) = ∏ i, ρ ^ μ.1 i := by
    rw [← (UnitaryLift.KoikeCauchyDeterminant.eI n).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have e1 : ∀ i : Fin n, ρ ^ (if ((UnitaryLift.KoikeCauchyDeterminant.eI n) (Sum.inl i)).val < n then lam (UnitaryLift.KoikeCauchyDeterminant.eI n (Sum.inl i)) else 0) =
        ρ ^ μ.1 i := by
      intro i
      rw [if_pos (by rw [UnitaryLift.KoikeCauchyDeterminant.eI1]; exact i.2), hlam, UnitaryLift.KoikeCauchyDeterminant.mix1]
    have e2 : ∀ u : Unit, ρ ^ (if ((UnitaryLift.KoikeCauchyDeterminant.eI n) (Sum.inr (Sum.inl u))).val < n then
        lam (UnitaryLift.KoikeCauchyDeterminant.eI n (Sum.inr (Sum.inl u))) else 0) = 1 := by
      intro u; rw [if_neg (by rw [UnitaryLift.KoikeCauchyDeterminant.eI2]; omega)]; simp
    have e3 : ∀ i : Fin n, ρ ^ (if ((UnitaryLift.KoikeCauchyDeterminant.eI n) (Sum.inr (Sum.inr i))).val < n then
        lam (UnitaryLift.KoikeCauchyDeterminant.eI n (Sum.inr (Sum.inr i))) else 0) = 1 := by
      intro i; rw [if_neg (by rw [UnitaryLift.KoikeCauchyDeterminant.eI3]; have := i.2; omega)]; simp
    simp only [e1, e2, e3, Finset.prod_const_one, mul_one]
  have hneg := rho_negL μ ν hρ.le
  rw [SymplecticTransfer.schur, norm_mul, hc, one_mul]
  refine hb.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  calc ∏ a, ρ ^ (lam a - L) ≤ ∏ a, (ρ ^ (if a.val < n then lam a else 0) * ρ ^ (-L)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => hh a
    _ = (∏ i, ρ ^ μ.1 i) * (ρ ^ (-L)) ^ (2 * n + 1) := by
        rw [Finset.prod_mul_distrib, hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hneg _) (by positivity)

end ArtinGaloisProofs.MatchedMeanOne
