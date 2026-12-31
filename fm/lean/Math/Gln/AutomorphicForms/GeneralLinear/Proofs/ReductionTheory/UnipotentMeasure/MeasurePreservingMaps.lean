import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure

open NumberField Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology
open RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem key (hZA : ColumnStepIteratedIntegral) (hC : St_cont) {l : ℕ} {ν : Measure (G k n)} {B : Set (G k n)}
    (hl : l < n) (hZ : UnipotentHaarMeasureProperties (l + 1) ν B) (T : G k n → G k n) (hT : Measurable T)
    (σ : (Fin l → Ad k) → (Fin l → Ad k)) (hσ : Measurable σ) (hσμ : (muP k (Fin l)).map σ = muP k (Fin l))
    (c : (Fin l → Ad k) → G k n → G k n) (hc : Measurable (Function.uncurry c)) (hcν : ∀ x, ν.map (c x) = ν)
    (hTc : ∀ x y, T (y * RankinSelbergDefinitions.col l x) = c x y * RankinSelbergDefinitions.col l (σ x)) : (columnStepMeasure l ν).map T = columnStepMeasure l ν := by
  have := hZ.sf
  have hcol : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad k) → G k n) := (hC k n l).1
  have hF := (hZA k n l ν B hl hZ).1
  have hm : Measurable fun p : (Fin l → Ad k) × G k n => p.2 * RankinSelbergDefinitions.col l p.1 :=
    (continuous_snd.mul (hcol.comp continuous_fst)).measurable
  ext s hs
  rw [Measure.map_apply hT hs]
  have hind : Measurable (s.indicator (1 : G k n → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one (hT hs), ← lintegral_indicator_one hs, hF _ (measurable_one.indicator (hT hs)),
    hF _ hind]
  have h1 : ∀ x y, (T ⁻¹' s).indicator (1 : G k n → ℝ≥0∞) (y * RankinSelbergDefinitions.col l x) =
      s.indicator 1 (c x y * RankinSelbergDefinitions.col l (σ x)) := by
    intro x y
    rw [← hTc]
    rfl
  simp only [h1]
  have h2 : ∀ x, ∫⁻ y, s.indicator (1 : G k n → ℝ≥0∞) (c x y * RankinSelbergDefinitions.col l (σ x)) ∂ν =
      ∫⁻ y, s.indicator 1 (y * RankinSelbergDefinitions.col l (σ x)) ∂ν := by
    intro x
    have hcx : Measurable (c x) := hc.comp (measurable_const.prodMk measurable_id)
    have hf : Measurable fun g : G k n => s.indicator (1 : G k n → ℝ≥0∞) (g * RankinSelbergDefinitions.col l (σ x)) :=
      hind.comp (measurable_mul_const _)
    calc ∫⁻ y, s.indicator (1 : G k n → ℝ≥0∞) (c x y * RankinSelbergDefinitions.col l (σ x)) ∂ν
        = ∫⁻ y, (fun g => s.indicator (1 : G k n → ℝ≥0∞) (g * RankinSelbergDefinitions.col l (σ x))) y ∂(ν.map (c x)) :=
          (lintegral_map hf hcx).symm
      _ = _ := by rw [hcν x]
  simp only [h2]
  have hG : Measurable fun x => ∫⁻ y, s.indicator (1 : G k n → ℝ≥0∞) (y * RankinSelbergDefinitions.col l x) ∂ν :=
    (hind.comp hm).lintegral_prod_right'
  conv_rhs => rw [← hσμ]
  rw [lintegral_map hG hσ]

theorem col_add (hM : St_mat) (l : ℕ) (x x' : Fin l → Ad k) :
    (RankinSelbergDefinitions.col l (x + x') : G k n) = RankinSelbergDefinitions.col l x * RankinSelbergDefinitions.col l x' := ((hM (Ad k) n).col l x x').2.1

theorem col_zero (hM : St_mat) (l : ℕ) : (RankinSelbergDefinitions.col l (0 : Fin l → Ad k) : G k n) = 1 := by
  have h := col_add (k := k) (n := n) hM l 0 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

theorem col_neg (hM : St_mat) (l : ℕ) (x : Fin l → Ad k) : (RankinSelbergDefinitions.col l (-x) : G k n) = (RankinSelbergDefinitions.col l x)⁻¹ := by
  have h := col_add (k := k) (n := n) hM l x (-x)
  rw [add_neg_cancel, col_zero hM] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem mirabolic_of_unipotent₃ {R : Type} [CommRing R] {m : ℕ} (p : ℕ) (g : GL (Fin m) R) (h : Uni g) : IsUnipotentFromRow p g :=
  fun a b _ hb => h a b hb

theorem map_conj_col_eq_self (hL : AdelicAnalysis.AllIdeleLogNormProperties) (hM : St_mat) {l : ℕ} {ν : Measure (G k n)} {B : Set (G k n)}
    (hl : l < n) (hZ : UnipotentHaarMeasureProperties (l + 1) ν B) (x : Fin l → Ad k) :
    ν.map (fun y => (RankinSelbergDefinitions.col l x : G k n)⁻¹ * y * RankinSelbergDefinitions.col l x) = ν := by
  have hu : up hl (RankinSelbergDefinitions.col l x : G k (l + 1)) = (RankinSelbergDefinitions.col l x : G k n) :=
    ((hM (Ad k) n).reductionTheoryField1.2 l (l + 1) (Nat.le_succ l) hl).2 (Nat.lt_succ_self l) x
  have hdet : GeneralLinearGroup.det (RankinSelbergDefinitions.col l x : G k (l + 1)) = 1 :=
    (hM (Ad k) (l + 1)).z0 (RankinSelbergDefinitions.col l x) |>.2.2.2.2.2.2 ((hM (Ad k) (l + 1)).col l x x).1.1
  have h := hZ.cjU hl (RankinSelbergDefinitions.col l x)
  rw [hu] at h
  rw [h]
  have h0 : lnd (RankinSelbergDefinitions.col l x : G k (l + 1)) = 0 := by
    unfold lnd
    rw [hdet]
    have h3 := (hL k).mul 1 1
    rw [mul_one] at h3
    linarith
  rw [h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul]

end GeneralLinearForms.Proofs₂.UnipotentMeasureInvariance
