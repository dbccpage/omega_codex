import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FrechetLieDerivative
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem sum_le_card (F : Fin n → 𝕜) (c : ℝ) (h : ∀ k, ‖F k‖ ≤ c) : ‖∑ k, F k‖ ≤ n * c := by
  calc ‖∑ k, F k‖ ≤ ∑ k, ‖F k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, c := Finset.sum_le_sum fun k _ => h k
    _ = n * c := by simp

theorem mul_entry_le (U V : Matrix (Fin n) (Fin n) 𝕜) (a b : ℝ) (ha : 0 ≤ a) (hU : ∀ i j, ‖U i j‖ ≤ a)
    (hV : ∀ i j, ‖V i j‖ ≤ b) (i j : Fin n) : ‖(U * V) i j‖ ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  refine sum_le_card _ _ fun k => ?_
  rw [norm_mul]
  exact mul_le_mul (hU i k) (hV k j) (norm_nonneg _) ha

theorem one_le (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem inv_bd (U V : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ) (h0 : 0 ≤ η) (hη : n * η ≤ 1 / 2) (hU : ∀ a b, ‖U a b‖ ≤ η)
    (h : (1 + U) * V = 1) : (∀ a b, ‖V a b‖ ≤ 2) ∧ ∀ a b, ‖(V - 1) a b‖ ≤ 2 * n * η := by
  have e : V = 1 - U * V := by rw [← h]; noncomm_ring
  obtain ⟨m, hm0, hm, hle⟩ : ∃ m : ℝ, 0 ≤ m ∧ (∀ a b, ‖V a b‖ ≤ m) ∧ ∀ c : ℝ, 0 ≤ c → (∀ a b, ‖V a b‖ ≤ c) → m ≤ c := by
    letI := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := 𝕜)
    exact ⟨‖V‖, norm_nonneg _, fun a b => Matrix.norm_entry_le_entrywise_sup_norm V, fun c hc hh => (Matrix.norm_le_iff hc).2 hh⟩
  have h2 : ∀ a b, ‖V a b‖ ≤ 1 + m / 2 := fun a b => by
    have := mul_entry_le U V η m h0 hU hm a b
    have h3 : ‖V a b‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ + ‖(U * V) a b‖ := by
      conv_lhs => rw [e]
      rw [Matrix.sub_apply]; exact norm_sub_le _ _
    have h4 : (n : ℝ) * (η * m) ≤ m / 2 := by nlinarith
    linarith [one_le (𝕜 := 𝕜) a b]
  have hm2 : m ≤ 2 := by linarith [hle (1 + m / 2) (by positivity) h2]
  have hV : ∀ a b, ‖V a b‖ ≤ 2 := fun a b => (hm a b).trans hm2
  refine ⟨hV, fun a b => ?_⟩
  have e' : V - 1 = -(U * V) := by
    conv_lhs => rw [e]
    noncomm_ring
  rw [e', Matrix.neg_apply, norm_neg]
  linarith [mul_entry_le U V η 2 h0 hU hV a b]

theorem unit_of (U : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ) (hη : n * η ≤ 1 / 2) (hU : ∀ a b, ‖U a b‖ ≤ η) : IsUnit (1 + U) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  apply hv
  have e : ∀ i, v i = -∑ k, U i k * v k := fun i => by
    have := congrFun hz i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at this
    have h2 : (U *ᵥ v) i = ∑ k, U i k * v k := rfl
    rw [h2] at this
    exact eq_neg_of_add_eq_zero_left this
  have hb : ‖v‖ ≤ ‖v‖ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [e i, norm_neg]
    have h0 : 0 ≤ η := (norm_nonneg _).trans (hU i i)
    have := sum_le_card (fun k => U i k * v k) (η * ‖v‖) fun k => by
      rw [norm_mul]; exact mul_le_mul (hU i k) (norm_le_pi_norm v k) (norm_nonneg _) h0
    have h4 : (n : ℝ) * (η * ‖v‖) ≤ ‖v‖ / 2 := by nlinarith [norm_nonneg v]
    linarith
  have : ‖v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact norm_eq_zero.1 this

abbrev RightTranslate₂ (g : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := fun x => f (x * g)

theorem derivBound_basisField {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (h : PBk (N + 1) f B) (p : Fin n × Fin n × Bool) : PBk N (fld p f) B :=
  fun w hw x hx => by
    rw [← wordDeriv_concat₂]; exact h _ (by simp; omega) x hx

theorem lin_sum {ι : Type} (s : Finset ι) (a : ι → ℂ) (g : ι → GL (Fin n) 𝕜 → ℂ) (hg : ∀ i, Sm (g i))
    (g' : GL (Fin n) 𝕜 → ℂ) (hg' : Sm g') : Sm (∑ i ∈ s, a i • g i + g') ∧
      ∀ w, wordDerivative w (∑ i ∈ s, a i • g i + g') = ∑ i ∈ s, a i • wordDerivative w (g i) + wordDerivative w g' := by
  induction s using Finset.induction_on with
  | empty => simpa using hg'
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_assoc]
    refine ⟨smooth_smul_add₃ (hg i) ih.1 (a i), fun w => ?_⟩
    rw [wordDeriv_smul_add₂ (hg i) ih.1, ih.2 w, Finset.sum_insert hi, add_assoc]

theorem r3' (h3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (R : ℝ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M,
    ∀ (B : ℝ) (g : GL (Fin n) 𝕜), HasEntriesBoundedBy 2 g → PBk N f B → PBk N (RightTranslate₂ g f) (A * B) := by
  obtain ⟨A, r, h⟩ := h3 𝕜 n L R N
  refine ⟨|A| * 2 ^ r, by positivity, fun M hM f hf B g hg hB w hw x hx => ?_⟩
  refine ((h M hM f hf).2 B g 2 (by norm_num) hg hB w hw x hx).trans ?_
  have := derivBound_nonneg₂ hB
  gcongr
  exact le_abs_self A

theorem near (y : GL (Fin n) 𝕜) (ε : ℝ) (h0 : 0 ≤ ε) (hn : ((n : ℝ) + 1) * ε ≤ 1 / 4) (hy : ∀ a b, ‖(y.val - 1) a b‖ ≤ ε) :
    HasEntriesBoundedBy 2 y ∧ ∀ a b, ‖(y.inv - 1) a b‖ ≤ 2 * n * ε := by
  have hn' : (n : ℝ) * ε ≤ 1 / 2 := by nlinarith
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h0]
  have := inv_bd (y.val - 1) y.inv ε h0 hn' hy (by rw [add_sub_cancel]; exact y.val_inv)
  refine ⟨fun a b => ⟨?_, this.1 a b⟩, this.2⟩
  have e : y.val a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b + (y.val - 1) a b := by simp
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [one_le (𝕜 := 𝕜) a b, hy a b])

theorem Rep.expand {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (z : GL (Fin n) 𝕜) (Y : Matrix (Fin n) (Fin n) 𝕜) :
    fderiv ℝ Φ (vl z) (uv Y) = li (z⁻¹.val * Y) f z := by
  rw [H.lieDeriv_eq_fderiv_of_rep]
  congr 1
  show (Y : Matrix _ _ 𝕜) = z.val * (z⁻¹.val * Y)
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end GeneralLinearForms.Proofs₂.FrechetLieDerivative
