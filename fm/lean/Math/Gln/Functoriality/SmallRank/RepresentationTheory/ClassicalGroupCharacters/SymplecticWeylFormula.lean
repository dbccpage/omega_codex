import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.CharacterStatements
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.WeylCharacterFormula
open Matrix Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.SymplecticWeylCharacter
open SymplecticTransfer LocalHarmonicAnalysis.CasselmanShalikaSymplectic
variable {n : ℕ} {μ : Fin n → ℤ}
def zs : Fin n ⊕ Fin n → LA n := Sum.elim (fun i => xx (Pi.single i 1)) fun i => xx (Pi.single i (-1))
theorem eva_zs_eq_symplecticEigenvalues (t : Fin n → ℂˣ) (c) : laurentEval t (zs c) = symplecticEigenvalues t c := by
  rcases c with c | c <;> simp [zs, symplecticEigenvalues, eva_monomial_eq_character, χ_single]
def hS (k : ℤ) : LA n := if 0 ≤ k then MvPolynomial.aeval zs (MvPolynomial.hsymm (Fin n ⊕ Fin n) ℂ k.toNat) else 0
theorem eva_hS_eq_hc (t : Fin n → ℂˣ) (k) : laurentEval t (hS k) = hc (symplecticEigenvalues t) k := by
  unfold hS hc; split_ifs
  · rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← MvPolynomial.coe_aeval_eq_eval]; simp only [eva_zs_eq_symplecticEigenvalues]; rfl
  · simp
def SymplecticDeterminantCharacter (μ : Fin n → ℤ) : LA n := (Matrix.of fun i j : Fin n =>
  if (j : ℕ) = 0 then hS (μ i - i) else hS (μ i - i + j) + hS (μ i - i - j)).det
theorem evalTorus_symplecticCharacter (t : Fin n → ℂˣ) (μ) : laurentEval t (SymplecticDeterminantCharacter μ) = symplecticCharacter μ (symplecticEigenvalues t) := by
  rw [SymplecticDeterminantCharacter, AlgHom.map_det, symplecticCharacter]; congr 1; ext i j; simp only [AlgHom.mapMatrix_apply, map_apply, of_apply]
  split_ifs <;> simp [eva_hS_eq_hc]
def AA (μ : Fin n → ℤ) : LA n := (Matrix.of fun i j : Fin n =>
  xx (Pi.single j (μ i + n - i)) - xx (Pi.single j (-(μ i + n - i)))).det
theorem evalTorus_symplecticAlternant (t : Fin n → ℂˣ) (μ) : laurentEval t (AA μ) = symplecticAlternant μ t := by
  rw [AA, AlgHom.map_det, symplecticAlternant]; congr 1; ext i j; simp [eva_monomial_eq_character, χ_single]
def EigenvalueDifferenceProduct (t : Fin n → ℂˣ) (k : Fin n) : ℂ := ∏ l ∈ univ.erase (Sum.inl k), (symplecticEigenvalues t (.inl k) - symplecticEigenvalues t l)
theorem hQ (t : Fin n → ℂˣ) (k : Fin n) :
    ∏ l ∈ univ.erase (Sum.inr k), (symplecticEigenvalues t (.inr k) - symplecticEigenvalues t l) = -EigenvalueDifferenceProduct t k * (t k : ℂ) ^ (2 - 2 * n : ℤ) := by
  have t0 := (t k).ne_zero
  have z0 : ∀ c, symplecticEigenvalues t c ≠ 0 := by rintro (c | c) <;> simp [symplecticEigenvalues]
  have p : ∏ l ∈ univ.erase (Sum.inl k), symplecticEigenvalues t l = (t k : ℂ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ((mul_prod_erase _ (symplecticEigenvalues t) (mem_univ (Sum.inl k))).trans ?_)
    simp [Fintype.prod_sum_type, symplecticEigenvalues]
    exact mul_inv_cancel₀ (prod_ne_zero_iff.2 fun i _ => (t i).ne_zero)
  have : ∏ l ∈ univ.erase (Sum.inr k), (symplecticEigenvalues t (.inr k) - symplecticEigenvalues t l) = ∏ l ∈ univ.erase (Sum.inl k),
      ((symplecticEigenvalues t (.inl k) - symplecticEigenvalues t l) * (-(t k : ℂ)⁻¹) * (symplecticEigenvalues t l)⁻¹) :=
    (prod_equiv (Equiv.sumComm _ _) (by rintro (c | c) <;> simp) fun l _ => by
      have := z0 l
      rcases l with l | l <;> simp [symplecticEigenvalues] at this ⊢ <;> field_simp <;> ring).symm
  rw [this, prod_mul_distrib, prod_mul_distrib, prod_inv_distrib, p, prod_const, card_erase_of_mem (mem_univ _), EigenvalueDifferenceProduct]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.2; omega⟩
  simp only [card_univ, Fintype.card_sum, Fintype.card_fin, inv_inv]
  rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega, Odd.neg_pow ⟨m, rfl⟩,
    show (2 - 2 * ((m + 1 : ℕ) : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, pow_succ, inv_pow]
  have := pow_ne_zero (2 * m) t0
  field_simp
theorem hcS {t : Fin n → ℂˣ} (h : Function.Injective (symplecticEigenvalues t)) (e : ℤ) (he : 0 ≤ e + 2 * n - 1) :
    hc (symplecticEigenvalues t) e = ∑ k, (t k : ℂ) ^ ((n : ℤ) - 1) * ((t k : ℂ) ^ (e + n) - (t k : ℂ) ^ (-(e + n))) / EigenvalueDifferenceProduct t k := by
  rw [hc_part h e (e + 2 * n - 1) he (by simp; ring), Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hQ]
  have t0 := (t k).ne_zero
  have q0 : EigenvalueDifferenceProduct t k ≠ 0 := prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 fun z => ne_of_mem_erase hl (h z).symm
  change (t k : ℂ) ^ _ / EigenvalueDifferenceProduct t k + ((t k)⁻¹ : ℂˣ).val ^ _ / _ = _
  rw [Units.val_inv_eq_inv_val, _root_.inv_zpow', show e + 2 * n - 1 = ((n : ℤ) - 1) + (e + n) by ring,
    show -((n : ℤ) - 1 + (e + n)) = ((n : ℤ) - 1) + -(e + n) + (2 - 2 * n) by ring,
    zpow_add₀ t0 ((n : ℤ) - 1) (e + n), zpow_add₀ t0 ((n : ℤ) - 1 + -(e + n)) (2 - 2 * n),
    zpow_add₀ t0 ((n : ℤ) - 1) (-(e + n))]
  have := zpow_ne_zero (2 - 2 * n : ℤ) t0
  generalize (t k : ℂ) ^ (2 - 2 * n : ℤ) = d at this ⊢
  generalize (t k : ℂ) ^ ((n : ℤ) - 1) = a
  generalize (t k : ℂ) ^ (e + n) = b
  generalize (t k : ℂ) ^ (-(e + n)) = c
  field_simp; ring
theorem exists_symplecticCharacter_eq_alternant_mul {t : Fin n → ℂˣ} (h : Function.Injective (symplecticEigenvalues t)) : ∃ c, ∀ μ : Fin n → ℤ, (∀ i, 0 ≤ μ i) →
    symplecticCharacter μ (symplecticEigenvalues t) = symplecticAlternant μ t * c := by
  refine ⟨(Matrix.of fun k j : Fin n => (t k : ℂ) ^ ((n : ℤ) - 1) *
    (if (j : ℕ) = 0 then 1 else (t k : ℂ) ^ (j : ℤ) + (t k : ℂ) ^ (-(j : ℤ))) / EigenvalueDifferenceProduct t k).det, fun μ hμ => ?_⟩
  rw [symplecticAlternant, ← det_mul, symplecticCharacter]
  congr 1; ext i j
  have := hμ i; have := i.2; have := j.2
  rw [of_apply, mul_apply]
  split_ifs with hj
  · rw [hcS h _ (by omega)]
    refine sum_congr rfl fun k _ => ?_
    simp only [of_apply, if_pos hj, show μ i - i + n = μ i + n - i by ring]
    ring
  · rw [hcS h _ (by omega), hcS h _ (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have t0 := (t k).ne_zero
    simp only [of_apply, if_neg hj]
    rw [show μ i - i + j + n = (μ i + n - i) + j by ring, show μ i - i - j + n = (μ i + n - i) + -j by ring,
      show -(μ i + n - i + j) = -(μ i + n - i) + -j by ring, show -(μ i + n - i + -j) = -(μ i + n - i) + j by ring,
      zpow_add₀ t0, zpow_add₀ t0, zpow_add₀ t0, zpow_add₀ t0]
    ring
theorem symplecticCharacter_zero {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) : symplecticCharacter (0 : Fin n → ℤ) y = 1 := by
  rw [symplecticCharacter, det_of_isUpperTriangular fun i j hij => by
    have : (j : ℕ) < i := hij
    simp only [of_apply, Pi.zero_apply, zero_sub]
    split_ifs
    · rw [WhittakerFunctionals.hc_eq, if_neg (by omega)]
    · rw [WhittakerFunctionals.hc_eq, WhittakerFunctionals.hc_eq, if_neg (by omega), if_neg (by omega), add_zero]]
  refine prod_eq_one fun i _ => ?_
  simp only [of_apply, Pi.zero_apply, zero_sub]
  split_ifs with h
  · rw [WhittakerFunctionals.hc_eq, if_pos (by omega)]; simp [h, WhittakerFunctionals.completeHomogeneous_zero₂]
  · rw [WhittakerFunctionals.hc_eq, WhittakerFunctionals.hc_eq, if_pos (by omega), if_neg (by omega)]; simp [WhittakerFunctionals.completeHomogeneous_zero₂]
theorem weyl_character_mul_alternant_zero (h : ∀ i, 0 ≤ μ i) : SymplecticDeterminantCharacter μ * AA 0 = AA μ := by
  let Δ : LA n := ∏ c, ∏ l ∈ univ.erase c, (zs c - zs l)
  have e : ∀ t, laurentEval t Δ ≠ 0 ↔ Function.Injective (symplecticEigenvalues t) := fun t => by
    simp only [Δ, map_prod, map_sub, eva_zs_eq_symplecticEigenvalues, prod_ne_zero_iff, sub_ne_zero, mem_univ, mem_erase]
    exact ⟨fun H c l e => by_contra fun z => H c trivial l ⟨Ne.symm z, trivial⟩ e, fun H c _ l z e => z.1 (H e).symm⟩
  have h0 : Δ ≠ 0 := fun z => (e fun i => Units.mk0 2 two_ne_zero ^ (i + 1 : ℤ)).2 (fun c l y => by
    have kl : ∀ c : Fin n, ‖symplecticEigenvalues (fun i : Fin n => Units.mk0 (2 : ℂ) two_ne_zero ^ (i + 1 : ℤ)) (.inl c)‖ =
        (2 : ℝ) ^ ((c : ℤ) + 1) := fun c => by simp [symplecticEigenvalues]
    have kr : ∀ c : Fin n, ‖symplecticEigenvalues (fun i : Fin n => Units.mk0 (2 : ℂ) two_ne_zero ^ (i + 1 : ℤ)) (.inr c)‖ =
        (2 : ℝ) ^ (-((c : ℤ) + 1)) := fun c => by simp [symplecticEigenvalues]; rw [← _root_.zpow_neg]; congr 1; ring
    have y' := congrArg norm y
    rcases c with c | c <;> rcases l with l | l <;> simp only [kl, kr] at y' <;>
      have := zpow_right_injective₀ (G₀ := ℝ) two_pos (by norm_num) y' <;> simp [Fin.ext_iff] at this ⊢ <;> omega)
      (by simp [z])
  refine mul_right_cancel₀ h0 (laurent_ext_eval fun t => ?_)
  by_cases z : laurentEval t Δ = 0
  · simp [z]
  obtain ⟨c, hc⟩ := exists_symplecticCharacter_eq_alternant_mul ((e t).1 z)
  have := hc 0 fun _ => le_rfl
  rw [symplecticCharacter_zero] at this
  rw [map_mul, map_mul, map_mul, evalTorus_symplecticCharacter, evalTorus_symplecticAlternant, evalTorus_symplecticAlternant, hc μ h, mul_assoc _ c, mul_comm c, ← this, mul_one]
theorem symplecticWeylCharacterFormula_holds : SymplecticWeylCharacterFormula := fun n μ z hμ hl => by
  rw [← evalTorus_symplecticCharacter, ← evalTorus_symplecticAlternant, ← evalTorus_symplecticAlternant, ← map_mul, weyl_character_mul_alternant_zero fun i => hl.trans (WhittakerFunctionals.lastEntry_le_of_antitone hμ i)]
end UnitaryLift.SymplecticWeylCharacter
