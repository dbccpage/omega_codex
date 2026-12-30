import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.DoubleCosetVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric

theorem tsum_pi (φ : ℤ → ℝ≥0∞) (n : ℕ) : ∑' l : Fin n → ℤ, ∏ j, φ (l j) = (∑' z, φ z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod']
    simp [Fin.prod_univ_succ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, pow_succ']

theorem geo (s : ℝ) (hs : 0 < s) : ∑' z : ℤ, ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ z.natAbs) ^ s) < ⊤ := by
  have e : ∀ j : ℕ, (2 * (1 / 2 : ℝ) ^ j) ^ s = 2 ^ s * ((1 / 2 : ℝ) ^ s) ^ j := fun j => by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm (by positivity)]
  have h := (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (x := 1 / 2) (by norm_num) (by norm_num) hs)).mul_left (2 ^ s)
  simp only [e]
  exact Summable.tsum_ofReal_lt_top (Summable.of_nat_of_neg (by simpa using h) (by simpa using h))

theorem shell {x : ℝ} {l : ℤ} (h : x ∈ Set.Ico ((2 : ℝ) ^ l) (2 ^ (l + 1))) {u : ℝ} (h1 : u ≤ x) (h2 : u ≤ x⁻¹) : u ≤ 2 * (1 / 2 : ℝ) ^ l.natAbs := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg l
  · have := inv_anti₀ (by positivity) h.1
    simp only [Int.natAbs_natCast, one_div, inv_pow, zpow_natCast] at this ⊢
    have : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
    linarith
  · have := h.2
    rw [zpow_add_one₀ two_ne_zero] at this
    simp only [Int.natAbs_neg, Int.natAbs_natCast, one_div, inv_pow, zpow_natCast, _root_.zpow_neg] at this ⊢
    linarith

section
variable {K : Type} [NormedField K] {n : ℕ}
theorem isCompact_setOf_entryBound [ProperSpace K] (C : ℝ) : IsCompact {x : GL (Fin n) K | HasEntriesBoundedBy C x} := by
  have hK : IsCompact {M : Matrix (Fin n) (Fin n) K | ∀ a b, ‖M a b‖ ≤ C} := by
    have h0 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : K) C) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have h00 : IsCompact {M : Fin n → Fin n → K | ∀ a b, ‖M a b‖ ≤ C} := by
      convert h0 using 1
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, mem_closedBall_zero_iff]
    exact h00
  have h2 := hK.prod (hK.image MulOpposite.continuous_op)
  have h3 := Units.isClosedEmbedding_embedProduct.isCompact_preimage h2
  convert h3 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, Set.mem_image,
    MulOpposite.op_inj, exists_eq_right, HasEntriesBoundedBy]
  exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩

theorem entryBound_diagonal (t : Fin n → Kˣ) {C : ℝ} (h : ∀ j, ‖(t j).val‖ ≤ C ∧ ‖(t j).val‖⁻¹ ≤ C) : HasEntriesBoundedBy C (dg t) := fun a b => by
  have e : (dg t).inv = diagonal fun i => ((t i)⁻¹).val := rfl
  rw [e, ModulusCharacterTriangular.diagonalUnit_val₉]
  by_cases hab : a = b
  · subst hab; simpa using h a
  · simpa [diagonal_apply_ne _ hab] using (norm_nonneg _).trans (h a).1

theorem E_one (t : Fin n → Kˣ) (h : ∏ i, ‖(t i).val‖ = 1) (j : Fin n) : E t ≤ ‖(t j).val‖ ∧ E t ≤ ‖(t j).val‖⁻¹ := by
  have p := BruhatCellMinorBound.npos t
  constructor
  · obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖(t i).val‖ := by
      by_contra hc
      push Not at hc
      have := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ) (fun i _ => p i) (fun i _ => hc i) ⟨j, Finset.mem_univ j⟩
      simp [h] at this
    exact (E_le t j i).trans (div_le_self (p j).le hi)
  · obtain ⟨i, hi⟩ : ∃ i, ‖(t i).val‖ ≤ 1 := by
      by_contra hc
      push Not at hc
      have := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ) (fun i _ => one_pos) (fun i _ => hc i) ⟨j, Finset.mem_univ j⟩
      simp [h] at this
    refine (E_le t i j).trans ?_
    rw [← one_div]
    exact div_le_div_of_nonneg_right hi (p j).le

theorem rat_le {x y : ℝ} {l : ℤ} (hx : x ∈ Set.Ico ((2 : ℝ) ^ l) (2 ^ (l + 1))) (hy : y ∈ Set.Ico ((2 : ℝ) ^ l) (2 ^ (l + 1))) : x ≤ 2 * y := by
  have := hx.2
  rw [zpow_add_one₀ two_ne_zero] at this
  linarith [hy.1]

theorem E_cmp (t a : Fin n → Kˣ) (h : ∀ i, ‖(t i).val‖ ≤ 2 * ‖(a i).val‖ ∧ ‖(a i).val‖ ≤ 2 * ‖(t i).val‖) : E t ≤ (4 ^ n) ^ n * E a := by
  have e : ((4 : ℝ) ^ n) ^ n = ∏ _i : Fin n, ∏ _j : Fin n, 4 := by simp
  rw [e, E, E, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => (Finset.prod_pos fun j _ => mpos t i j).le) fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => (mpos t i j).le) fun j _ => ?_
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine min_le_min (by norm_num) ?_
  have p := BruhatCellMinorBound.npos t
  have p' := BruhatCellMinorBound.npos a
  rw [← mul_div_assoc, div_le_div_iff₀ (p j) (p' j)]
  nlinarith [mul_le_mul (h i).1 (h j).2 (p' j).le (by linarith [p' i])]

theorem sz_cartan_le_div {x x' : GL (Fin n) K} (hx : HasEntriesBoundedBy 1 x) (hx' : HasEntriesBoundedBy 1 x') (t : Fin n → Kˣ) (h : ∏ i, ‖(t i).val‖ = 1) :
    AdaptedFunctions.sz (x * dg t * x') ≤ (1 + 2 * n ^ 4) / E t := by
  have p := E_pos t
  have h1 := sz_le (entryBound_mul₅ (entryBound_mul₅ hx (entryBound_diagonal t (C := (E t)⁻¹) fun j =>
    ⟨(le_inv_comm₀ p (BruhatCellMinorBound.npos t j)).1 (E_one t h j).2, inv_anti₀ p (E_one t h j).1⟩)) hx')
  have h2 : 1 ≤ (E t)⁻¹ := (one_le_inv₀ p).2 (E_le1 t)
  rw [div_eq_mul_inv]
  linarith
end

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
