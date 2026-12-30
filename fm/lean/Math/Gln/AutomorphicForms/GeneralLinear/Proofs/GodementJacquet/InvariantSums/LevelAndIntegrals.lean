import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InvariantSums.Construction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantSumMap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.Proofs₂.PoincareSumExpansion

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lev_th (hw : CongruenceSubgroupWeakApproximation) {T : Finset (Pl k)} {M MW : (Ad k)ˣ} {a : G k m → ℂ} {W : G k (m + 1) → ℂ}
    (hK : ∀ δ, Cong T M (rat δ : G k (m + 1)) → ∀ x, uw a W (rat δ * x) = uw a W x)
    (hM : IsIntegralAdele₂ M.val) (hMW : IsIntegralAdele₂ MW.val) (hLW : Lev Set.univ MW W) : Lev Set.univ (M * MW) (InvariantExtendedSum hw T M a W) := by
  intro y g hy
  have hle : ∀ v, ‖pv v (M * MW).val‖ ≤ ‖pv v M.val‖ ∧ ‖pv v (M * MW).val‖ ≤ ‖pv v MW.val‖ := by
    intro v
    rw [Units.val_mul, map_mul, norm_mul]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (hMW v), mul_le_of_le_one_left (norm_nonneg _) (hM v)⟩
  have hyW : Near Set.univ 0 MW y :=
    ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun i j => ((hy.2.2 v).2 i j).trans (hle v).2⟩⟩
  have hC : Cong T M y := fun v _ => ⟨(hy.2.2 v).1, fun i j => ((hy.2.2 v).2 i j).trans (hle v).1⟩
  have h2 : Cong T M (rat (cg hw T M g) * (g * y)) := by
    rw [← mul_assoc]; exact (((hw k (m + 1) T M).2.2 _).2 (cg_spec hw T M g)).2 _ hC
  unfold InvariantExtendedSum
  rw [th_eq hw T M _ hK (g * y) _ h2, ← mul_assoc, uw_mul_eq_of_lev_of_near hLW _ _ hyW]

theorem nz_th (hb : St_base) (hw : CongruenceSubgroupWeakApproximation) (hz : WhittakerSumNonvanishing) {T : Finset (Pl k)} {M : (Ad k)ˣ} {a : G k m → ℂ}
    {W : G k (m + 1) → ℂ} (hK : ∀ δ, Cong T M (rat δ : G k (m + 1)) → ∀ x, uw a W (rat δ * x) = uw a W x)
    (hF : Fam T 1 W) (ha : IsWhittakerTypeWeight T 1 a) (a1 : a 1 ≠ 0)
    (hs : ∀ g, Summable fun γ : RationalUnipotentCosets k m => W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)) :
    W ≠ 0 → InvariantExtendedSum hw T M a W ≠ 0 := by
  intro hW h0
  apply hW
  have A := hb.cmp k (m + 1)
  have hu : uw a W = 0 := by
    funext x
    obtain ⟨x', h1, h2⟩ := A.ex (glInfiniteComponent x) (fun v => if v ∈ T then 1 else gv v x) (by
      filter_upwards [A.ae x] with v hv
      split_ifs
      · exact one_mem _
      · exact hv)
    have hc : Cong T M x' := congruent_of_localComponent_eq (fun v hv => by rw [map_one, h2 v, if_pos hv]) (hw k (m + 1) T M).2.1
    have e1 : uw a W x' = uw a W x := by
      simp only [uw_eq_tsum₂]
      congr 1; funext γ; congr 1
      apply hF.1
      · simp only [map_mul, h1]
      · intro v hv; simp only [map_mul, h2 v, if_neg hv]
    have e2 : InvariantExtendedSum hw T M a W x' = uw a W x' := by
      unfold InvariantExtendedSum
      rw [th_eq hw T M _ hK x' 1 (by simpa using hc)]
      simp
    rw [← e1, ← e2, h0]; rfl
  funext g
  exact (mul_eq_zero.1 (hz k T m W a hF ha hs hu g)).resolve_right a1

theorem int_th [AdeleTopologyProperties k] (hw : CongruenceSubgroupWeakApproximation) {T : Finset (Pl k)} {M : (Ad k)ˣ} {a : G k m → ℂ} {W : G k (m + 1) → ℂ}
    [Countable (RationalUnipotentCosets k m)]
    (hK : ∀ δ, Cong T M (rat δ : G k (m + 1)) → ∀ x, uw a W (rat δ * x) = uw a W x) (hW : Continuous W)
    (hb : ∀ C : Set (G k (m + 1)), IsCompact C → ∃ b : RationalUnipotentCosets k m → ℝ, Summable b ∧ ∀ g ∈ C, ∀ γ,
      ‖W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)‖ ≤ b γ)
    (X : Type) [MeasurableSpace X] (ν : Measure X) (y : X → G k (m + 1)) (β : X → ℂ) (C : Set (G k (m + 1)))
    (hC : IsCompact C) (hβ : Integrable β ν)
    (hm : ∀ F : G k (m + 1) → ℂ, Continuous F → AEStronglyMeasurable (fun x => F (y x)) ν)
    (hy : ∀ x, y x ∈ C ∧ ∀ v ∈ T, gv v (y x) = 1) :
    InvariantExtendedSum hw T M a (fun g => ∫ x, W (g * y x) * β x ∂ν) = fun g => ∫ x, InvariantExtendedSum hw T M a W (g * y x) * β x ∂ν := by
  funext g
  set z := rat (cg hw T M g) * g with hz
  have e2 : ∀ x, InvariantExtendedSum hw T M a W (g * y x) = uw a W (z * y x) := by
    intro x
    have hc : Cong T M (rat (cg hw T M g) * (g * y x)) :=
      congruent_of_localComponent_eq (fun v hv => by simp only [map_mul, (hy x).2 v hv, mul_one]) (cg_spec hw T M g)
    unfold InvariantExtendedSum
    rw [th_eq hw T M _ hK _ _ hc, hz, mul_assoc]
  simp only [e2]
  unfold InvariantExtendedSum
  rw [← hz]
  simp only [uw_eq_tsum₂]
  simp_rw [← tsum_mul_right]
  obtain ⟨b, hbs, hbb⟩ := hb ((z * ·) '' C) (hC.image (continuous_const.mul continuous_id))
  have hle : ∀ (δ : RationalUnipotentCosets k m) x, ‖W (up m.le_succ (rat δ.out) * (z * y x)) * a (rat δ.out) * β x‖ ≤ b δ * ‖β x‖ := by
    intro δ x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbb _ ⟨y x, (hy x).1, rfl⟩ δ) (norm_nonneg _)
  have hFi : ∀ δ : RationalUnipotentCosets k m, Integrable (fun x => W (up m.le_succ (rat δ.out) * (z * y x)) * a (rat δ.out) * β x) ν :=
    fun δ => Integrable.mono' (hβ.norm.const_mul (b δ))
      ((hm (fun h => W (up m.le_succ (rat δ.out) * (z * h)) * a (rat δ.out))
        ((hW.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)).mul
        hβ.aestronglyMeasurable) (ae_of_all _ (hle δ))
  have hsum : Summable fun δ : RationalUnipotentCosets k m => ∫ x, ‖W (up m.le_succ (rat δ.out) * (z * y x)) * a (rat δ.out) * β x‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun δ => integral_nonneg fun x => norm_nonneg _) (fun δ => ?_)
      (hbs.mul_right (∫ x, ‖β x‖ ∂ν))
    rw [← integral_const_mul]
    exact integral_mono (hFi δ).norm (hβ.norm.const_mul _) (hle δ)
  rw [← integral_tsum_of_summable_integral_norm hFi hsum]
  refine tsum_congr fun δ => ?_
  rw [← integral_mul_const]
  congr 1; funext x
  rw [mul_assoc (up m.le_succ (rat δ.out))]; ring

end GeneralLinearForms.Proofs₂.InvariantSumMap
