import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.A6Schur

lemma int_bdd {Ξ : Type} [MeasurableSpace Ξ] {m : Measure Ξ} [IsFiniteMeasure m] {E : Type}
    [NormedAddCommGroup E] {f : Ξ → E} (hf : AEStronglyMeasurable f m) {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) :
    Integrable f m :=
  Integrable.of_bound hf b (Filter.Eventually.of_forall hb)

theorem schur {Ξ J : Type} [MeasurableSpace Ξ] (m : Measure Ξ) [IsFiniteMeasure m] [Fintype J] (v : J → Ξ → ℂ)
    (w : J → ℝ) (κ : ℝ) (h : ∀ j, Measurable (v j) ∧ (∃ b, ∀ ξ, ‖v j ξ‖ ≤ b) ∧ 0 ≤ w j)
    (hk : ∀ ξ, ∫ ξ₁, ‖∑ j, (w j : ℂ) * v j ξ * conj (v j ξ₁)‖ ∂m ≤ κ) (hκ : 0 ≤ κ)
    (g : J → ℂ) (hg : ∀ j, g j ≠ 0 → 1 ≤ w j) :
    ∫ ξ, ‖∑ j, g j * v j ξ‖ ^ 2 ∂m ≤ κ * ∑ j, ‖g j‖ ^ 2 := by
  choose b hb using fun j => (h j).2.1
  have hv : ∀ j, Measurable (v j) := fun j => (h j).1
  have hw : ∀ j, 0 ≤ w j := fun j => (h j).2.2
  set F : Ξ → ℂ := fun ξ => ∑ j, g j * v j ξ with hF
  set K : Ξ → Ξ → ℂ := fun ξ ξ₁ => ∑ j, (w j : ℂ) * v j ξ * conj (v j ξ₁) with hK
  set BF : ℝ := ∑ j, ‖g j‖ * b j
  set BK : ℝ := ∑ j, w j * b j * b j
  have hFm : Measurable F := by fun_prop
  have hKm : Measurable (Function.uncurry K) := by
    simp only [hK, Function.uncurry_def]; fun_prop
  have hFb : ∀ ξ, ‖F ξ‖ ≤ BF := fun ξ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb j ξ) (norm_nonneg _))
  have hKb : ∀ ξ ξ₁, ‖K ξ ξ₁‖ ≤ BK := fun ξ ξ₁ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw j)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j ξ) (hw j)) (hb j ξ₁) (norm_nonneg _)
      (mul_nonneg (hw j) ((norm_nonneg _).trans (hb j ξ))))
  have hcF : ∀ j, Integrable (fun ξ => v j ξ * conj (F ξ)) m := fun j =>
    int_bdd (by fun_prop) (b := b j * BF) fun ξ => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hb j ξ) (hFb ξ) (norm_nonneg _) ((norm_nonneg _).trans (hb j ξ))
  set cj : J → ℂ := fun j => ∫ ξ, v j ξ * conj (F ξ) ∂m with hcj
  set I := ∫ ξ, ‖F ξ‖ ^ 2 ∂m with hI
  show I ≤ κ * ∑ j, ‖g j‖ ^ 2
  have eI : (I : ℂ) = ∑ j, g j * cj j := by
    simp only [hcj, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hcF j).const_mul _, hI, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [← mul_assoc, ← Finset.sum_mul, Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  have eW : ((∑ j, w j * ‖cj j‖ ^ 2 : ℝ) : ℂ) = ∫ ξ, (∫ ξ₁, K ξ ξ₁ * F ξ₁ ∂m) * conj (F ξ) ∂m := by
    have e1 : ∀ ξ, ∫ ξ₁, K ξ ξ₁ * F ξ₁ ∂m = ∑ j, (w j : ℂ) * v j ξ * conj (cj j) := fun ξ => by
      simp only [hcj, ← integral_conj, ← integral_const_mul]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ₁ => ?_)
        simp only [hK, Finset.sum_mul, map_mul, Complex.conj_conj]
        exact Finset.sum_congr rfl fun j _ => by ring
      · exact fun j _ => ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hcF j)).const_mul _
    simp only [e1, Finset.sum_mul]
    rw [integral_finsetSum]
    · push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun ξ => (w j : ℂ) * v j ξ * conj (cj j) * conj (F ξ))
        = fun ξ => ((w j : ℂ) * conj (cj j)) * (v j ξ * conj (F ξ)) from funext fun ξ => by ring,
        integral_const_mul, ← Complex.mul_conj']
      ring
    · intro j _
      exact ((hcF j).const_mul ((w j : ℂ) * conj (cj j))).congr (Filter.Eventually.of_forall fun ξ => by ring)
  set A : Ξ × Ξ → ℝ := fun p => ‖K p.1 p.2‖ * ‖F p.1‖ ^ 2
  set A' : Ξ × Ξ → ℝ := fun p => ‖K p.1 p.2‖ * ‖F p.2‖ ^ 2
  set A₀ : Ξ × Ξ → ℝ := fun p => ‖K p.1 p.2‖ * (‖F p.1‖ * ‖F p.2‖)
  have hKn : Measurable fun p : Ξ × Ξ => ‖K p.1 p.2‖ := hKm.norm
  have hF1 : Measurable fun p : Ξ × Ξ => ‖F p.1‖ := (hFm.comp measurable_fst).norm
  have hF2 : Measurable fun p : Ξ × Ξ => ‖F p.2‖ := (hFm.comp measurable_snd).norm
  have iA : Integrable A (m.prod m) := int_bdd (hKn.mul (hF1.pow_const 2)).aestronglyMeasurable (b := BK * BF ^ 2) fun p => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hKb _ _) (pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2) (by positivity) ((norm_nonneg _).trans (hKb p.1 p.2))
  have iA' : Integrable A' (m.prod m) := int_bdd (hKn.mul (hF2.pow_const 2)).aestronglyMeasurable (b := BK * BF ^ 2) fun p => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hKb _ _) (pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2) (by positivity) ((norm_nonneg _).trans (hKb p.1 p.2))
  have iA₀ : Integrable A₀ (m.prod m) := int_bdd (hKn.mul (hF1.mul hF2)).aestronglyMeasurable (b := BK * (BF * BF)) fun p => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hKb _ _) (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) ((norm_nonneg _).trans (hFb p.1)))
      (by positivity) ((norm_nonneg _).trans (hKb p.1 p.2))
  have Ksym : ∀ x y, ‖K x y‖ = ‖K y x‖ := fun x y => by
    rw [← RCLike.norm_conj (K x y)]
    congr 1
    simp only [hK, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun j _ => by ring
  have bA : ∫ p, A p ∂(m.prod m) ≤ κ * I := by
    rw [integral_prod A iA, hI, ← integral_const_mul]
    refine integral_mono iA.integral_prod_left ((int_bdd ((hFm.norm.pow_const 2).aestronglyMeasurable)
      (b := BF ^ 2) fun ξ => ?_).const_mul κ) fun ξ => ?_
    · rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2
    · show ∫ y, ‖K ξ y‖ * ‖F ξ‖ ^ 2 ∂m ≤ _
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hk ξ) (by positivity)
  have bA' : ∫ p, A' p ∂(m.prod m) = ∫ p, A p ∂(m.prod m) := by
    rw [← integral_prod_swap]
    congr 1; funext p
    simp only [A, A', Prod.fst_swap, Prod.snd_swap, Ksym p.2 p.1]
  have bW : ∑ j, w j * ‖cj j‖ ^ 2 ≤ κ * I := by
    calc ∑ j, w j * ‖cj j‖ ^ 2 = ‖((∑ j, w j * ‖cj j‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity))]
      _ ≤ ∫ ξ, ∫ ξ₁, A₀ (ξ, ξ₁) ∂m ∂m := by
          rw [eW]
          refine norm_integral_le_of_norm_le iA₀.integral_prod_left (Filter.Eventually.of_forall fun ξ => ?_)
          rw [norm_mul, RCLike.norm_conj]
          calc _ ≤ (∫ ξ₁, ‖K ξ ξ₁ * F ξ₁‖ ∂m) * ‖F ξ‖ :=
                mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)
            _ = ∫ ξ₁, A₀ (ξ, ξ₁) ∂m := by
                rw [← integral_mul_const]; congr 1; funext y; simp only [A₀, norm_mul]; ring
      _ = ∫ p, A₀ p ∂(m.prod m) := (integral_prod A₀ iA₀).symm
      _ ≤ ∫ p, (A p + A' p) / 2 ∂(m.prod m) := integral_mono iA₀ ((iA.add iA').div_const 2) fun p => by
          simp only [A, A', A₀]
          nlinarith [mul_nonneg (norm_nonneg (K p.1 p.2)) (sq_nonneg (‖F p.1‖ - ‖F p.2‖))]
      _ ≤ κ * I := by
          rw [integral_div, integral_add iA iA', bA']; linarith
  have h1 : I ≤ ∑ j, ‖g j‖ * ‖cj j‖ := by
    calc I ≤ ‖(I : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self I
      _ ≤ _ := by rw [eI]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
  rcases hκ.eq_or_lt with hz | hp
  · have : ∀ j, ‖g j‖ * ‖cj j‖ = 0 := fun j => by
      by_cases hj : g j = 0
      · simp [hj]
      · have h0 : w j * ‖cj j‖ ^ 2 ≤ 0 := by
          refine (Finset.single_le_sum (f := fun i => w i * ‖cj i‖ ^ 2) (fun i _ => mul_nonneg (hw i) (by positivity)) (Finset.mem_univ j)).trans ?_
          simpa [← hz] using bW
        have h2 := hg j hj
        have : ‖cj j‖ = 0 := by nlinarith [norm_nonneg (cj j)]
        simp [this]
    simp only [this, Finset.sum_const_zero] at h1
    simpa [← hz] using h1
  · have h2 : ∀ j, 2 * κ * (‖g j‖ * ‖cj j‖) ≤ κ ^ 2 * ‖g j‖ ^ 2 + w j * ‖cj j‖ ^ 2 := fun j => by
      by_cases hj : g j = 0
      · simp [hj, mul_nonneg (hw j) (sq_nonneg ‖cj j‖)]
      · nlinarith [mul_nonneg (sub_nonneg.2 (hg j hj)) (sq_nonneg ‖cj j‖), sq_nonneg (κ * ‖g j‖ - ‖cj j‖)]
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    nlinarith

theorem tree {Ξ : Type} [MeasurableSpace Ξ] (m : Measure Ξ) [SigmaFinite m] (κ : ℝ≥0∞) :
    ∀ (n : ℕ) (par : Fin (n + 1) → Fin (n + 1)) (s : Fin (n + 1) → Ξ → Ξ → ℝ≥0∞) (ρ : Ξ → ℝ≥0∞),
    (∀ a, a ≠ 0 → par a < a) → (∀ a, Measurable (Function.uncurry (s a))) → Measurable ρ →
    (∀ a ξ, ∫⁻ ξ₁, s a ξ ξ₁ ∂m ≤ κ) → ∫⁻ ξ, ρ ξ ∂m ≤ κ →
    ∫⁻ ξ : Fin (n + 1) → Ξ, ρ (ξ 0) * ∏ a : Fin n, s a.succ (ξ (par a.succ)) (ξ a.succ) ∂(Measure.pi fun _ => m)
      ≤ κ ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro par s ρ _ _ hρ _ hr
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_add, pow_one]
    exact ((measurePreserving_funUnique m (Fin 1)).lintegral_comp hρ).trans_le hr
  | succ n ih =>
    intro par s ρ hp hs hρ hk hr
    let par' : Fin (n + 1) → Fin (n + 1) := fun a =>
      if h : (par a.castSucc : ℕ) < n + 1 then ⟨par a.castSucc, h⟩ else 0
    have hlt : ∀ a : Fin (n + 2), a ≠ 0 → (par a : ℕ) < n + 1 := fun a ha => by
      have h1 : (par a : ℕ) < (a : ℕ) := hp a ha
      have h2 := a.isLt
      omega
    have epar : ∀ a : Fin (n + 1), a ≠ 0 → par a.castSucc = (par' a).castSucc := fun a ha => by
      have h1 := hlt a.castSucc (by simpa using ha)
      simp only [par', dif_pos h1]; rfl
    have hp' : ∀ a : Fin (n + 1), a ≠ 0 → par' a < a := fun a ha => by
      have h1 := hp a.castSucc (by simpa using ha)
      rw [epar a ha] at h1
      simpa using h1
    obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), par (Fin.last (n + 1)) = q.castSucc :=
      ⟨⟨_, hlt (Fin.last (n + 1)) (Fin.last_pos.ne')⟩, rfl⟩
    set P : (Fin (n + 1) → Ξ) → ℝ≥0∞ := fun y => ρ (y 0) * ∏ a : Fin n, s a.succ.castSucc (y (par' a.succ)) (y a.succ)
    have hP : Measurable P := by
      refine (hρ.comp (measurable_pi_apply 0)).mul (Finset.measurable_prod _ fun a _ => ?_)
      exact (hs a.succ.castSucc).comp (f := fun y : Fin (n + 1) → Ξ => (y (par' a.succ), y a.succ)) ((measurable_pi_apply (par' a.succ)).prodMk (measurable_pi_apply a.succ))
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Ξ) (Fin.last (n + 1))
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => m) (Fin.last (n + 1))).symm e
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
    have eq : ∀ p : Ξ × (Fin (n + 1) → Ξ), ρ ((e.symm p) 0) * ∏ a : Fin (n + 1), s a.succ ((e.symm p) (par a.succ)) ((e.symm p) a.succ)
        = P p.2 * s (Fin.last (n + 1)) (p.2 q) p.1 := fun p => by
      have s1 : ∀ k : Fin (n + 1), (e.symm p) k.castSucc = p.2 k := fun k => by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
      have s2 : (e.symm p) (Fin.last (n + 1)) = p.1 := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
      rw [Fin.prod_univ_castSucc, Fin.succ_last, hq, s2, s1, ← Fin.castSucc_zero, s1, ← mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Fin.succ_castSucc, epar a.succ (Fin.succ_ne_zero a), s1, s1]
    simp only [eq]
    have hm : Measurable fun p : Ξ × (Fin (n + 1) → Ξ) => P p.2 * s (Fin.last (n + 1)) (p.2 q) p.1 :=
      (hP.comp measurable_snd).mul ((hs (Fin.last (n + 1))).comp (f := fun p : Ξ × (Fin (n + 1) → Ξ) => (p.2 q, p.1)) (((measurable_pi_apply q).comp measurable_snd).prodMk measurable_fst))
    rw [lintegral_prod_symm _ hm.aemeasurable]
    calc _ ≤ ∫⁻ y, P y * κ ∂(Measure.pi fun _ => m) := lintegral_mono fun y => by
          show ∫⁻ x, P y * s (Fin.last (n + 1)) (y q) x ∂m ≤ _
          rw [lintegral_const_mul _ (f := fun x => s (Fin.last (n + 1)) (y q) x) ((hs (Fin.last (n + 1))).comp (f := fun x : Ξ => (y q, x)) (measurable_const.prodMk measurable_id))]
          exact mul_le_mul_right (hk _ _) _
      _ = (∫⁻ y, P y ∂(Measure.pi fun _ => m)) * κ := lintegral_mul_const _ hP
      _ ≤ κ ^ (n + 1) * κ := by
          gcongr
          exact ih par' (fun a => s a.castSucc) ρ hp' (fun a => hs _) hρ (fun a => hk _) hr
      _ = _ := (pow_succ κ (n + 1)).symm

end ArtinGaloisProofs.A6Schur

namespace ArtinGalois.MeanValueTheory
theorem schur_holds : ArtinGalois.MeanValueTheory.Schur := by
  intro Ξ J _ m _ _ v w κ h hk hκ g hg
  exact ArtinGaloisProofs.A6Schur.schur m v w κ h hk hκ g hg

theorem tree_holds : ArtinGalois.MeanValueTheory.Tree := by
  intro Ξ _ m _ n par s ρ κ hp hs hρ hk hr
  have e : ∀ f : Fin (n + 1) → ℝ≥0∞, ∏ a ∈ Finset.univ.erase 0, f a = ∏ a : Fin n, f a.succ := fun f => by
    rw [show (Finset.univ : Finset (Fin (n + 1))).erase 0 = Finset.univ.image Fin.succ by
      ext a; simp, Finset.prod_image (Fin.succ_injective n).injOn]
  simp only [e]
  exact ArtinGaloisProofs.A6Schur.tree m κ n par s ρ hp hs hρ hk hr
end ArtinGalois.MeanValueTheory
