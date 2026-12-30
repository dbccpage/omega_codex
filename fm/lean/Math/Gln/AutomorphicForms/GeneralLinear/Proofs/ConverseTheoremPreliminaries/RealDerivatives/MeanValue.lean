import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.MatricesNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WordLengthInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {n : ℕ}

abbrev RealRightTranslate (g : GL (Fin n) ℝ) (f : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ := fun x => f (x * g)

theorem wd_app (w : List (Fin n × Fin n)) (p : Fin n × Fin n) (f : GL (Fin n) ℝ → ℂ) :
    wd (w ++ [p]) f = wd w (wd [p] f) := by simp [wd, List.foldr_append]

theorem invTranspose_one_real_eq : transposeInverse₃ (1 : GL (Fin n) ℝ) = 1 := by
  apply Units.ext
  show ((1 : GL (Fin n) ℝ).inv)ᵀ = 1
  rw [Units.inv_eq_val_inv]; simp

theorem nonneg_of_derivBound {N : ℕ} {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (h : HasOrthogonalDerivativeBound N f B) : 0 ≤ B :=
  (norm_nonneg _).trans (h [] (Nat.zero_le _) 1 invTranspose_one_real_eq)

theorem derivBound_of_le {N M : ℕ} (hM : M ≤ N) {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (h : HasOrthogonalDerivativeBound N f B) : HasOrthogonalDerivativeBound M f B :=
  fun w hw x hx => h w (hw.trans hM) x hx

theorem derivBound_wordDeriv_singleton {N : ℕ} {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (h : HasOrthogonalDerivativeBound (N + 1) f B) (p : Fin n × Fin n) : HasOrthogonalDerivativeBound N (wd [p] f) B :=
  fun w hw x hx => by
    rw [← wd_app]; exact h _ (by simp; omega) x hx

theorem lin_sum (h1 : St_r1) {ι : Type} (s : Finset ι) (a : ι → ℂ) (g : ι → GL (Fin n) ℝ → ℂ) (hg : ∀ i, IsSmoothOnRealGroup (g i))
    (g' : GL (Fin n) ℝ → ℂ) (hg' : IsSmoothOnRealGroup g') : IsSmoothOnRealGroup (∑ i ∈ s, a i • g i + g') ∧
      ∀ w, wd w (∑ i ∈ s, a i • g i + g') = ∑ i ∈ s, a i • wd w (g i) + wd w g' := by
  induction s using Finset.induction_on with
  | empty => simpa using hg'
  | insert i s hi ih =>
    have := (h1 n (g i) (hg i)).2.2.1 _ (a i) ih.1
    rw [Finset.sum_insert hi, add_assoc]
    refine ⟨this.1, fun w => ?_⟩
    rw [this.2 w, ih.2 w, Finset.sum_insert hi, add_assoc]

theorem r3' (h3 : InducedDerivativeBounds) (χ : ℕ → ℝˣ → ℂ) (hχ : Mod χ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : GL (Fin n) ℝ → ℂ), Ind χ f → IsSmoothOnRealGroup f →
    ∀ (B : ℝ) (g : GL (Fin n) ℝ), HasEntriesBoundedBy 2 g → HasOrthogonalDerivativeBound N f B → HasOrthogonalDerivativeBound N (RealRightTranslate g f) (A * B) := by
  obtain ⟨A, r, h⟩ := h3 n χ N hχ
  refine ⟨|A| * 2 ^ r, by positivity, fun f hI hS B g hg hB w hw x hx => ?_⟩
  refine ((h f hI hS).2 B g 2 (by norm_num) hg hB w hw x hx).trans ?_
  have := nonneg_of_derivBound hB
  gcongr
  exact le_abs_self A

theorem one_le (a b : Fin n) : |(1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem near (y : GL (Fin n) ℝ) (ε : ℝ) (h0 : 0 ≤ ε) (hn : ((n : ℝ) + 1) * ε ≤ 1 / 4) (hy : ∀ a b, |(y.val - 1) a b| ≤ ε) :
    HasEntriesBoundedBy 2 y ∧ ∀ a b, |(y.inv - 1) a b| ≤ 2 * n * ε := by
  have hn' : (n : ℝ) * ε ≤ 1 / 2 := by nlinarith
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h0]
  have := inv_bd (y.val - 1) y.inv ε h0 hn' hy (by rw [add_sub_cancel]; exact y.val_inv)
  refine ⟨fun a b => ⟨?_, this.1 a b⟩, this.2⟩
  have e : y.val a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b + (y.val - 1) a b := by simp
  rw [e, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (by linarith [one_le a b, hy a b])

theorem base (h1 : St_r1) (h3 : InducedDerivativeBounds) (χ : ℕ → ℝˣ → ℂ) (hχ : Mod χ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : GL (Fin n) ℝ → ℂ) (B : ℝ)
    (y : GL (Fin n) ℝ) (ε : ℝ), Ind χ f → IsSmoothOnRealGroup f → 0 ≤ ε → ((n : ℝ) + 1) * ε ≤ 1 / 4 → (∀ a b, |(y.val - 1) a b| ≤ ε) → HasOrthogonalDerivativeBound 1 f B →
    ∀ x, transposeInverse₃ x = x → ‖f (x * y) - f x‖ ≤ A * ε * B := by
  obtain ⟨A', hA', hr⟩ := r3' (n := n) h3 χ hχ 0
  refine ⟨n * (n * (n * 2 * A')), by positivity, fun f B y ε hI hS h0 hn hy hB x hx => ?_⟩
  have hB0 := nonneg_of_derivBound hB
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set U := y.val - 1 with hU
  have hsU : ∀ s : ℝ, |s| ≤ 2 → ∀ a b, |(s • U) a b| ≤ 2 * ε := fun s hs a b => by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul hs (hy a b) (abs_nonneg _) (by norm_num)
  have hn2 : (n : ℝ) * (2 * ε) ≤ 1 / 2 := by nlinarith
  have hun : ∀ s : ℝ, |s| ≤ 2 → IsUnit (1 + s • U) := fun s hs => unit_of _ _ hn2 (hsU s hs)
  let gs : ℝ → GL (Fin n) ℝ := fun s => if h : IsUnit (1 + s • U) then h.unit else 1
  have hval : ∀ s : ℝ, |s| ≤ 2 → (gs s).val = 1 + s • U := fun s hs => by
    simp only [gs, dif_pos (hun s hs)]; exact IsUnit.unit_spec _
  have hg1 : gs 1 = y := Units.ext (by rw [hval 1 (by norm_num), one_smul, hU, add_sub_cancel])
  have hg0 : gs 0 = 1 := Units.ext (by rw [hval 0 (by norm_num), zero_smul, add_zero]; rfl)
  have hinv : ∀ s : ℝ, |s| ≤ 2 → ∀ a b, |(gs s).inv a b| ≤ 2 := fun s hs =>
    (inv_bd (s • U) (gs s).inv (2 * ε) (by positivity) hn2 (hsU s hs) (by rw [← hval s hs]; exact (gs s).val_inv)).1
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg hnn h0]
  have hbn : ∀ s : ℝ, |s| ≤ 2 → HasEntriesBoundedBy 2 (gs s) := fun s hs a b => ⟨by
    rw [hval s hs, Matrix.add_apply, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [one_le a b, hsU s hs a b]), hinv s hs a b⟩
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => f (x * gs u))
      (∑ c, ∑ d, ((((gs s).inv * U) c d : ℝ) : ℂ) * wd [(c, d)] f (x * gs s)) s := fun s hs => by
    have hs2 : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have := (h1 n f hS).2.2.2.2 (fun u => x * gs u) (x.val * U) s (by
      filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < s by linarith [hs.1]) (show s < 2 by linarith [hs.2])] with u hu
      have hu2 : |u| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      rw [Units.val_mul, Units.val_mul, hval u hu2, hval s hs2, mul_add, mul_add, mul_smul_comm, mul_smul_comm, sub_smul]
      abel)
    have e : (x * gs s).inv * (x.val * U) = (gs s).inv * U := by
      rw [Units.inv_eq_val_inv, Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc (x⁻¹).val,
        Units.inv_mul, one_mul]
    rw [e] at this
    exact this
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u => f (x * gs u)) (C := n * (n * (n * 2 * A')) * ε * B)
    (fun s hs => (hd s hs).hasDerivWithinAt) (fun s hs => by
      have hs2 : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hterm : ∀ c d, ‖((((gs s).inv * U) c d : ℝ) : ℂ) * wd [(c, d)] f (x * gs s)‖ ≤ n * (2 * ε) * (A' * B) := fun c d => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have k1 := mul_entry_le (gs s).inv U 2 ε (by norm_num) (hinv s hs2) hy c d
        have k2 := hr (wd [(c, d)] f) (((h1 n f hS).2.2.2.1 (c, d)).2.1 χ hI) ((h1 n f hS).2.2.2.1 (c, d)).1 B (gs s) (hbn s hs2)
          (derivBound_wordDeriv_singleton hB (c, d)) [] le_rfl x hx
        exact mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
      calc _ ≤ ∑ c : Fin n, ∑ d : Fin n, n * (2 * ε) * (A' * B) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => hterm c d))
        _ = _ := by simp; ring)
  simpa [hg1, hg0] using key

end GeneralLinearForms.Proofs₂.WordLengthInduction
