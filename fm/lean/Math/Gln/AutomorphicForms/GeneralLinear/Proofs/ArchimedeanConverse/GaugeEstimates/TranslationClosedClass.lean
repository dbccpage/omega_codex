import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteTranslateGauge
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealPlacePoles
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.LocalMajorants

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeEstimatesMain
open GeneralLinearForms.GodementJacquet.CosetSumTermBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Good (T : Finset (Pl k)) (P : (G k (m + 1) → ℂ) → Prop) : Prop := ∀ W, P W → IsDominatedByGauge T W ∧ Fam T 1 W ∧
  (∃ c : ℕ, ∀ (z : (EE k)ˣ) g, ‖W (jE (blockScalarDiagonal (m + 1) z) * g)‖ ≤ (‖z.val‖ + ‖z.inv‖) ^ c * ‖W g‖) ∧ ∀ y, P fun g => W (g * y)

theorem maj (hb : St_base) (hfam : St_fam) (hgw : RankinSelbergUniformGauge) (hmaj : UnipotentCosetSumMajorant) {T : Finset (Pl k)} {P : (G k (m + 1) → ℂ) → Prop} (hP : Good T P)
    {W : G k (m + 1) → ℂ} {a : G k m → ℂ} (hW : P W) (ha : IsWhittakerTypeWeight T 1 a) (x : G k (m + 1)) (C' : ℝ) :
    ∃ (C : ℝ) (r : ℕ), ∀ h : GL (Fin m) (EE k), ∑' γ : RationalUnipotentCosets k m, ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))),
      ‖W (up m.le_succ (rat γ.out * jE h) * o' * x) * a (rat γ.out * jE h)‖ₑ ≤ ENNReal.ofReal (C * (1 + nm h) ^ r) := by
  have := hb.adl k
  have hW' : P fun g : G k (m + 1) => W (g * x) := (hP W hW).2.2.2 x
  obtain ⟨hG1, hG2, -, hG4⟩ := hP _ hW'
  obtain ⟨ca, hG⟩ := hgw k m T 1 1 _ a hG1 hG2 ha
  have cW := hG1.1
  have := hmaj k m (fun o' => rs (fun g => (fun g : G k (m + 1) => W (g * x)) (g * o')) a) C' hG fun o' =>
    ⟨(cW.comp ((cont_up m.le_succ).mul continuous_const)).mul ca, (hfam k T 1).2 m _ a (hP _ (hG4 o')).2.1 ha⟩
  exact this

theorem grow (hb : St_base) (hfam : St_fam) (hgw : RankinSelbergUniformGauge) (hiw : ArchimedeanIwasawaBounds) (hmaj : UnipotentCosetSumMajorant)
    {T : Finset (Pl k)} {P : (G k (m + 1) → ℂ) → Prop} (hP : Good T P) {W : G k (m + 1) → ℂ} {a : G k m → ℂ} (hW : P W) (ha : IsWhittakerTypeWeight T 1 a)
    (x : G k (m + 1)) : ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin (m + 1)) (EE k),
      ‖∑' γ : RationalUnipotentCosets k m, W (up m.le_succ (rat γ.out) * (jE y * x)) * a (rat γ.out)‖ ≤ C * nm y ^ r := by
  obtain ⟨C, r, hC⟩ := maj hb hfam hgw hmaj hP hW ha x 1
  obtain ⟨-, hF, ⟨c, hc⟩, -⟩ := hP W hW
  obtain ⟨C0, h0⟩ := hiw k m
  refine ⟨|C0| ^ c * |(|C|)| * (1 + |C0|) ^ r, c + 2 * r, fun y => ?_⟩
  obtain ⟨z, u, o, h, e, hu, ho, hz, hh⟩ := h0 y
  have hnh : 0 ≤ nm h := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZ0 : 0 ≤ ‖z.val‖ + ‖z.inv‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine le_trans ?_ (fin_ineq C0 |C| (‖z.val‖ + ‖z.inv‖) (nm h) (nm y) c r (one_le_archimedeanSize y) hZ0 hnh hz hh)
  refine sum_bd _ (fun γ : RationalUnipotentCosets k m => ⨆ o' ∈ (BoundedEntriesSet₂ 1 : Set (G k (m + 1))),
      ‖W (up m.le_succ (rat γ.out * jE h) * o' * x) * a (rat γ.out * jE h)‖ₑ) _ _ (pow_nonneg hZ0 c) (fun γ => ?_)
    ((hC h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))) (by positivity)
  have ea : a (rat γ.out * jE h) = a (rat γ.out) := ha.dep _ _ fun v _ => by
    rw [map_mul, ((hb.cmp k m).jE h).2 v, mul_one]
  have h1 : ‖W (up m.le_succ (rat γ.out) * (jE y * x)) * a (rat γ.out)‖ₑ ≤ ENNReal.ofReal ((‖z.val‖ + ‖z.inv‖) ^ c) *
      ‖W (up m.le_succ (rat γ.out * jE h) * jE o * x) * a (rat γ.out * jE h)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hZ0 c), ea, norm_mul, norm_mul, e]
    have t := mul_le_mul_of_nonneg_right (term hb hF c hc γ.out z u o h hu x) (norm_nonneg (a (rat γ.out)))
    exact ENNReal.ofReal_le_ofReal (t.trans_eq (mul_assoc _ _ _))
  refine h1.trans ?_
  gcongr
  exact le_iSup₂ (f := fun o' (_ : o' ∈ (BoundedEntriesSet₂ 1 : Set (G k (m + 1)))) =>
    ‖W (up m.le_succ (rat γ.out * jE h) * o' * x) * a (rat γ.out * jE h)‖ₑ) (jE o) ho

theorem fin_sum (hb : St_base) (hfam : St_fam) (hgw : RankinSelbergUniformGauge) (hmaj : UnipotentCosetSumMajorant) {T : Finset (Pl k)} {P : (G k (m + 1) → ℂ) → Prop} (hP : Good T P)
    {W : G k (m + 1) → ℂ} {a : G k m → ℂ} (hW : P W) (ha : IsWhittakerTypeWeight T 1 a) (x : G k (m + 1)) :
    ∑' γ : RationalUnipotentCosets k m, LocalMajorant₂ (fun (γ : RationalUnipotentCosets k m) (g : G k (m + 1)) => W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)) (BoundedEntriesSet₂ 2) x γ ≠ ⊤ := by
  obtain ⟨C, r, hC⟩ := maj hb hfam hgw hmaj hP hW ha x 2
  have := hC 1
  simp only [map_one, mul_one] at this
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) this)
  simp only [LocalMajorant₂, mul_assoc]

theorem uwG (hb : St_base) (hfam : St_fam) (hgw : RankinSelbergUniformGauge) (hiw : ArchimedeanIwasawaBounds) (hmaj : UnipotentCosetSumMajorant) {T : Finset (Pl k)} {P : (G k (m + 1) → ℂ) → Prop}
    (hP : Good T P) {W : G k (m + 1) → ℂ} {a : G k m → ℂ} (hW : P W) (ha : IsWhittakerTypeWeight T 1 a) :
    (∀ K : Set (G k (m + 1)), IsCompact K → ∃ b : RationalUnipotentCosets k m → ℝ, Summable b ∧ ∀ g ∈ K, ∀ γ, ‖W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)‖ ≤ b γ) ∧
    ∀ x : G k (m + 1), ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin (m + 1)) (EE k), ‖uw a W (jE y * x)‖ ≤ C * nm y ^ r := by
  have hs := fin_sum hb hfam hgw hmaj hP hW ha
  have hΩ : (BoundedEntriesSet₂ 2 : Set (G k (m + 1))) ∈ 𝓝 1 := (hb.om k (m + 1)).nhd
  have eu : uw a W = fun g => ∑' γ : RationalUnipotentCosets k m, W (up m.le_succ (rat γ.out) * g) * a (rat γ.out) := by
    funext g
    simp only [uw, sumOverUnipotentCosets, rs, mul_one]
  refine ⟨fun K hK => cpt_bd _ _ hΩ hs K hK, fun x => ?_⟩
  rw [eu]
  exact grow hb hfam hgw hiw hmaj hP hW ha x

end GeneralLinearForms.Proofs₂.GaugeEstimatesMain
