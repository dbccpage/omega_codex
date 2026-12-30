import Gln.ForMathlib.NumberField.Presentation.Separation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {k : ℕ}

theorem IntegerVarPolynomial.IsShort.exists_separatesConjugates {Y : ℝ} {E : IntegerVarPolynomial F}
    (hE : IsShort F S Y k E) (hY : 2 ≤ Y)
    (value_eq : value E = 1)
    (small : Pairwise fun τ σ => ‖conjValue τ σ E‖ ≤ 1 / (2 * finrank ℚ F)) :
    ∃ E', IsShort F S Y (k + 1) E' ∧ SeparatesConjugates E' ∧ value E' = 1 := by
  classical
  let Ψ (Q : IntegerVarPolynomial F) : F →ₗ[ℚ] F :=
    ∑ m ∈ E.support, (Algebra.traceForm ℚ F (value (monomial m 1))).smulRight (Q.coeff m)
  have matrix {Q : IntegerVarPolynomial F} (hQ : Q.support ⊆ E.support) (σ : F →+* ℂ) (x) :
      ∑ τ, conjValue τ σ Q * τ x = σ (Ψ Q x) := by
    have expand (τ) : conjValue τ σ Q = ∑ m ∈ E.support, σ (Q.coeff m) *
        ∏ i ∈ m.support, τ i ^ m i :=
      (eval₂_eq ..).trans (sum_subset hQ (by simp +contextual))
    simp [expand, Ψ, Rat.smul_def, ratCast_trace_eq_sum, value, aeval_monomial,
      Finsupp.prod, sum_mul,
      sum_comm (γ := F →+* ℂ), mul_rotate (σ _)]
  have error (x : F) : house (Ψ E x - x) ≤ house x / 2 := house_le_iff_forall_embedding.2 fun σ =>
    calc ‖σ (Ψ E x - x)‖ = ‖∑ τ ∈ univ.erase σ, conjValue τ σ E * τ x‖ := by
          simp [matrix, conjValue_self, value_eq]
      _ ≤ ∑ _τ ∈ univ.erase σ, 1 / (2 * finrank ℚ F) * house x := norm_sum_le_of_le _ fun τ hτ =>
          norm_mul_le_of_le (small (ne_of_mem_erase hτ)) (norm_embedding_le_house x τ)
      _ ≤ house x / 2 := by
          have nonneg := house_nonneg x
          have degree_pos : 0 < finrank ℚ F := finrank_pos
          grw [erase_subset]
          simp [Embeddings.card, field]
  have house_le (x : F) : house x ≤ 2 * house (Ψ E x) := by
    have triangle : house x ≤ house (Ψ E x) + house (Ψ E x - x) := by
      simpa using house_sub_le (Ψ E x) (Ψ E x - x)
    linarith [error x]
  have injective : Function.Injective (Ψ E) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by simpa [hx, house] using house_le x
  obtain ⟨L, hL⟩ := (Ψ E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
  have left (x) : L (Ψ E x) = x := congr($hL x)
  have L_le : ∀ y, house (L y) ≤ 2 * house y :=
    (LinearMap.surjective_of_injective injective).forall.2 (by simpa only [left])
  have inverse (x : F) : Ψ (mapCoeff L E) x = x := by simpa [Ψ] using left x
  exact ⟨mapCoeff L E,
    { mem := ofDegreeLE_mono k.le_succ subset_rfl (mapCoeff_mem _ hE.mem fun _ => ⟨_, rfl⟩)
      norm_le := by grw [norm_mapCoeff_le _ L_le, hE.norm_le, hY, pow_succ'] },
    separatesConjugates_of_sum_eq fun σ x => by rw [matrix (support_mapCoeff_subset ..), inverse]⟩

theorem IntegerVarPolynomial.IsShort.exists_rat_approx_of_separatesConjugates
    {E P : IntegerVarPolynomial F} (short : IsShort F S 3 k E) (hE : SeparatesConjugates E)
    (value_eq : value E = 1) (finrank_le : finrank ℚ F ≤ 3 ^ k) {n i j : ℕ}
    (hi : (n + 1) ^ 2 * (k + 1) ≤ i) (hP : P ∈ ofDegreeLE F S j) :
    ∃ p ∈ ofDegreeLE ℚ S
    (j + i), p - P ∈ vanishingIdealAt ^ n ∧ houseNorm p ≤ 3 ^ i * houseNorm P := by
  have one_le : (1 : ℝ) ≤ 3 := by norm_num
  have one_sub {l Q} (hQ : IsShort F S 3 l Q) : IsShort F S 3 (l + 1) (1 - Q) :=
    (isShort_one.mono one_le).sub (by norm_num) hQ
  let R := 1 - (1 - E ^ n) ^ n
  have hR : IsShort F S 3 (n * (n * k + 1) + 1) R := one_sub ((one_sub (short.pow n)).pow n)
  have near : IntegerVarPolynomial.trace (P * R) - P ∈ vanishingIdealAt ^ n :=
    hE.trace_hermite_interpolation value_eq (by simp) (zero_add n).symm
  have level_le : k + (n * (n * k + 1) + 1) ≤ i := by nlinarith [(n * k).zero_le]
  refine ⟨_, trace_mem (SetLike.mul_mem_graded hP (hR.mono one_le).mem), near, ?_⟩
  calc _ ≤ (3 ^ k : ℕ) * (houseNorm P * 3 ^ (n * (n * k + 1) + 1)) := by
        grw [houseNorm_trace_le, map_mul_le_mul, hR.norm_le, finrank_le]
    _ = 3 ^ (k + (n * (n * k + 1) + 1)) * houseNorm P := by grind
    _ ≤ _ := by grw [level_le]

open ComplexEmbedding Complex in
theorem exists_nearly_opposite {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) {ρ : ℝ}
    (hρ : Real.exp (logDegreeRootDiscr F) ≤ ρ) :
    ∃ g : Fin l ⊕ Fin l → 𝓞 F, (∀ j (σ : F →+* ℂ), ‖σ (g j)‖ ∈ Set.Icc ρ (3 * ρ)) ∧
      ∀ σ τ : F →+* ℂ, σ ≠ τ → ∃ j, ‖σ (g j) + τ (g j)‖ ≤ 2 * Real.exp (logDegreeRootDiscr F) := by
  obtain ⟨label⟩ : Nonempty ((F →+* ℂ) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Embeddings.card] using hl)
  let ζ (j σ) : ℂ := if j ∈ label σ then if j ∈ label (conjugate σ) then 1 else I
    else if j ∈ label (conjugate σ) then -I else -1
  let ε := Sum.elim ζ (ζ ^ 2)
  have norm_eq : ∀ j σ, ‖ε j σ‖ = 1 := by simp [ε, ζ, apply_ite norm]
  have conj_eq : ∀ j σ, ε j (conjugate σ) = star (ε j σ) := by
    have eq (j σ) : ζ j (conjugate σ) = star (ζ j σ) := by
      simp only [ζ, conjugate, star_star]
      split_ifs <;> simp
    simp [ε, eq]
  have opposite {σ τ} (ne : σ ≠ τ) : ∃ j, ε j σ = -ε j τ := by
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ label σ ↔ j ∈ label τ) :=
      not_forall.1 (mt Finset.ext (label.injective.ne ne))
    refine Sum.exists.2 (exists_or.1 ⟨j, ?_⟩)
    simp only [ε, ζ, Sum.elim_inl, Sum.elim_inr, Pi.pow_apply]
    split_ifs <;> simp_all
  have ρ_pos : 0 < ρ := (Real.exp_pos _).trans_le hρ
  choose g near using fun j => exists_integer_norm_sub_le
    (x := fun σ => 2 * ρ * ε j σ) fun σ => by simp [conj_eq, map_ofNat]
  refine ⟨g, fun j σ => ?_, fun σ τ ne => (opposite ne).imp fun j hj => ?_⟩
  · have close : |2 * ρ - ‖σ (g j)‖| ≤ ρ := by
      simpa [norm_eq, abs_of_pos ρ_pos] using
        (abs_norm_sub_norm_le _ _).trans ((near j σ).trans hρ)
    constructor <;> linarith [abs_le.1 close]
  · calc _ = ‖(2 * ρ * ε j σ - σ (g j)) + (2 * ρ * ε j τ - τ (g j))‖ := by
          rw [hj, ← norm_neg]
          ring_nf
      _ ≤ 2 * Real.exp (logDegreeRootDiscr F) := by grw [norm_add_le, near, near, two_mul]

theorem BoundsDegreeDiscr.exists_finset_rat_approx_houseNorm_le {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), #S ≤ 2 * l ∧ (∀ x ∈ S, house (x : F) ≤ X ^ (2 * l + 3)) ∧
      ∀ {n i j : ℕ}, (n + 1) ^ 2 * (2 * l + 2) ≤ i → ∀ P ∈ ofDegreeLE F S j,
        ∃ p ∈ ofDegreeLE ℚ S
        (j + i), p - P ∈ vanishingIdealAt ^ n ∧ houseNorm p ≤ 3 ^ i * houseNorm P := by
  classical
  let ρ := X ^ (2 * l + 2)
  have one_le := h.one_le
  have three_le : 3 ≤ X := by linarith [h.seven_le]
  have le_ρ : X ≤ ρ := le_self_pow₀ one_le (by omega)
  obtain ⟨g, size, opposite⟩ := exists_nearly_opposite hl (h.coveringConstant_le.trans le_ρ)
  let S := univ.image g
  have house_le (j) : house (g j : F) ≤ 3 * ρ :=
    house_le_iff_forall_embedding.2 fun σ => (size j σ).2
  have inv_le (j) (σ : F →+* ℂ) : ‖σ (2 * g j : F)⁻¹‖ ≤ (2 * ρ)⁻¹ := by
    grw [(size j σ).1]
    simp [map_ofNat]
  let f (j) : IntegerVarPolynomial F := (2 * g j : F)⁻¹ • (C (g j : F) + .X (g j))
  have short (j) : IsShort F S 3 1 (f j) :=
    have hX : IsShort F S (3 * ρ) 1 (.X (g j)) := isShort_X (by linarith) (by simp [S]) (house_le j)
    { mem := Submodule.smul_mem _ _ (add_mem (C_mem_ofDegreeLE _) hX.mem)
      norm_le :=
        calc _ ≤ (2 * ρ)⁻¹ * (3 * ρ + (3 * ρ) ^ 1) := by
              grw [IntegerVarPolynomial.houseNorm_smul_le, Algebra.algebraMap_self_apply,
                house_le_iff_forall_embedding.2 (inv_le j), map_add_le_add, houseNorm_C, house_le,
                  hX.norm_le]
          _ = _ := by field }
  have short_prod (I) : IsShort F S 3 (2 * l) (∏ j ∈ I, f j) :=
    (IsShort.prod fun j _ => short j).mono (by norm_num) (by simpa [two_mul] using card_le_univ I)
  have value_eq (j) : value (f j) = 1 := by
    have ne : (g j : F) ≠ 0 := fun zero => by
      linarith [show ρ ≤ 0 by simpa [zero] using (size j (Classical.arbitrary _)).1]
    simp [f, ← two_mul, field]
  have small ⦃τ σ⦄ (ne : τ ≠ σ) : ‖conjValue τ σ (∏ j, f j)‖ ≤ 1 / (2 * finrank ℚ F) := by
    obtain ⟨j, cancel⟩ := opposite σ τ ne.symm
    have conjValue_eq : conjValue τ σ (f j) = σ (2 * g j : F)⁻¹ * (σ (g j) + τ (g j)) := by
      simp [f, conjValue, smul_eq_C_mul, mul_add]
    have pos : 0 < finrank ℚ F := finrank_pos
    calc _ = ‖conjValue τ σ (f j)‖ * ‖conjValue τ σ (∏ i ∈ univ.erase j, f i)‖ := by
          rw [← mul_prod_erase _ _ (mem_univ j), map_mul, norm_mul]
      _ ≤ (2 * ρ)⁻¹ * (2 * X) * X ^ (2 * l) := by
          grw [conjValue_eq, norm_mul, inv_le, cancel, h.coveringConstant_le, norm_conjValue_le,
            (short_prod _).norm_le, three_le]
      _ = 1 / X := by simp [ρ, pow_add, field]
      _ ≤ _ := by grw [h.two_mul_finrank_le]
  obtain ⟨E, E_short, separates, value_E⟩ :=
    (short_prod univ).exists_separatesConjugates (by norm_num) (by simp [value_eq]) small
  have finrank_le : finrank ℚ F ≤ 3 ^ (2 * l + 1) := hl.trans (by gcongr <;> omega)
  exact ⟨S, card_image_le.trans (by simp [two_mul]),
    forall_mem_image.2 fun j _ => by grw [house_le, three_le, ← pow_succ'],
    fun hi _ => E_short.exists_rat_approx_of_separatesConjugates separates value_E finrank_le hi⟩

end WittVanishing
