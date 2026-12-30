import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.FourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace Point

def cos {Γ : Type} [Group Γ] (H : Subgroup Γ) : Quotient (QuotientGroup.rightRel H) × H ≃ Γ :=
  Equiv.ofBijective (fun x => x.2.1 * x.1.out) ⟨fun x y e => by
    dsimp only at e
    have e1 : x.1 = y.1 := by
      rw [← x.1.out_eq, ← y.1.out_eq]
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      have : y.1.out * x.1.out⁻¹ = y.2.1⁻¹ * x.2.1 := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, e]; simp
      exact this ▸ mul_mem (inv_mem y.2.2) x.2.2
    exact Prod.ext e1 (Subtype.ext (by simpa [e1] using e)), fun γ =>
    ⟨(Quotient.mk _ γ, ⟨γ * (Quotient.mk (QuotientGroup.rightRel H) γ).out⁻¹, QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq _))⟩), by simp⟩⟩
theorem tsum_cos {Γ : Type} [Group Γ] (H : Subgroup Γ) {f : Γ → ℂ} (hf : Summable f) :
    ∑' γ, f γ = ∑' c : Quotient (QuotientGroup.rightRel H), ∑' h : H, f (h.1 * c.out) :=
  ((cos H).tsum_eq f).symm.trans ((cos H).summable_iff.2 hf).tsum_prod
theorem tsum_cos' {Γ : Type} [Group Γ] (H : Subgroup Γ) (f : Γ → ℝ≥0∞) :
    ∑' γ, f γ = ∑' c : Quotient (QuotientGroup.rightRel H), ∑' h : H, f (h.1 * c.out) := by
  rw [← (cos H).tsum_eq, ENNReal.tsum_prod']; rfl
theorem tsum_range {α β : Type} (f : α → ℝ≥0∞) (φ : β → α) (h : ∀ a, f a ≠ 0 → ∃ b, φ b = a) : ∑' a, f a ≤ ∑' b, f (φ b) := by
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range φ) h]
  exact ENNReal.tsum_le_tsum_comp_of_surjective Set.rangeFactorization_surjective fun a : Set.range φ => f a

def ch (n : ℕ) (y : G k m) : ℂ := psi (sup n y)
theorem continuous_unipotentCharacter₄ : Continuous (ch n : G k m → ℂ) := (adelic_analysis_additive_character k).2.2.1.comp <| continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => by
  split_ifs; exacts [(reduction_theory_aux_five k m 0).2.2.2 a b, continuous_const]
theorem norm_unipotentCharacter₂ (y : G k m) : ‖ch n y‖ = 1 := (adelic_analysis_additive_character k).2.1 _
theorem unipotentCharacter_mul₆ {y z : G k m} (hy : Uni y) (hz : Uni z) : ch n (y * z) = ch n y * ch n z := by
  rw [ch, (reductionTheory_matrix_holds _ m).sup n y z hy hz, (adelic_analysis_additive_character k).1]; rfl
theorem unipotentCharacter_rational (γ : GL (Fin m) k) : ch n (rat γ : G k m) = 1 :=
  (congrArg psi ((((reductionTheory_matrix_holds k m).map _ (algebraMap k (Ad k))).2.2.2 γ).2.1 n)).trans ((adelic_analysis_additive_character k).2.2.2.1 _)
theorem partialUnipotent_rational {l} {γ : GL (Fin m) k} (h : IsUnipotentTrivialColumns₂ l γ) : IsUnipotentTrivialColumns₂ l (rat γ : G k m) := (((reductionTheory_matrix_holds k m).map _ _).2.2.2 γ).2.2.2 l h
theorem partialMirabolic_rational {l} {γ : GL (Fin m) k} (h : IsUnipotentFromRow l γ) : IsUnipotentFromRow l (rat γ : G k m) := (((reductionTheory_matrix_holds k m).map _ _).2.2.2 γ).2.2.1 l h

theorem zmS : ColumnMeasureInductionStep :=
  have hA := Proofs₂.UnipotentMeasureStepAverage.main adelic_analysis_basis_statement adelic_analysis_strong_approximation adelicAnalysis_measure_holds adelicAnalysis_average_holds reductionTheory_matrix_holds reduction_theory_aux_two reduction_theory_aux_five
  Proofs₂.UnipotentMeasureInductionStep.main reductionTheory_matrix_holds reduction_theory_quotient_measure reduction_theory_aux_five hA (Proofs₂.UnipotentMeasureConjugation.main adelic_analysis_logarithm_statement adelicAnalysis_average_holds reductionTheory_matrix_holds reduction_theory_aux_two reduction_theory_linear_statement reduction_theory_aux_five)
    (Proofs₂.UnipotentMeasureInvariance.main adelic_analysis_logarithm_statement adelicAnalysis_average_holds reductionTheory_matrix_holds reduction_theory_aux_two reduction_theory_aux_five hA) (Proofs₂.UnipotentUniqueRepresentatives.main adelic_analysis_strong_approximation reductionTheory_matrix_holds)

variable {l : ℕ} {ν : Measure (G k m)} {B : Set (G k m)}
theorem prob (Z : UnipotentHaarMeasureProperties l ν B) : IsProbabilityMeasure (ν.restrict B) := ⟨by simpa using Z.one⟩

theorem int_step (hl : l < m) (Z : UnipotentHaarMeasureProperties (l + 1) ν B) {f : G k m → ℂ} (hf : Arcs.Bc f) :
    ∫ y in columnStepDomain l B, f y ∂columnStepMeasure l ν = avg fun x : Fin l → Ad k => ∫ y in B, f (y * col l x) ∂ν := by
  have := Z.sf
  have := prob Z
  have := (adelicAnalysis_average_holds k (Fin l)).prob
  have := (adelicAnalysis_average_holds k (Fin l)).haar
  have mφ := Proofs₂.UnipotentMeasureStepAverage.meas_phi (k := k) (n := m) (l := l) reduction_theory_aux_five
  have e : (fun p : (Fin l → Ad k) × G k m => p.2 * col l p.1) ⁻¹' columnStepDomain l B =ᵐ[(muP k (Fin l)).prod ν] (Set.univ.pi fun _ => D0 k) ×ˢ B := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae Z.ae] with p hp
    exact propext (Proofs₂.UnipotentMeasureStepAverage.mul_col_mem_setOf_iff (reductionTheory_matrix_holds _ m) hl _ B Z.zB hp p.1)
  obtain ⟨hc, C, hC⟩ := hf
  rw [columnStepMeasure, Measure.restrict_map mφ (zmS k m l ν B hl Z).mB, Measure.restrict_congr_set e, integral_map mφ.aemeasurable hc.aestronglyMeasurable,
    ← Measure.prod_restrict]
  exact integral_prod _ (.of_bound (hc.measurable.comp mφ).aestronglyMeasurable C (.of_forall fun _ => hC _))

theorem boundedContinuous_mul_conj_unipotentCharacter {φ : G k m → ℂ} (hφ : Arcs.Bc φ) (g : G k m) : Arcs.Bc fun y => φ (y * g) * conj (ch n y) :=
  ⟨(hφ.1.comp (continuous_mul_const g)).mul (continuous_conj.comp continuous_unipotentCharacter₄), hφ.2.imp fun C h y => by simpa [norm_unipotentCharacter₂] using h _⟩

theorem exists_co (h : n + 1 < m) : ∃ (ν : Measure (G k m)) (B : Set (G k m)), UnipotentHaarMeasureProperties (n + 1) ν B ∧
    ∀ φ, Arcs.Bc φ → ∀ g, co 1 n φ g = ∫ y in B, φ (y * g) * conj (ch n y) ∂ν := by
  have (j l : ℕ) (e : l + j = m) (hl : n < l) : ∃ (ν : Measure (G k m)) (B : Set (G k m)), UnipotentHaarMeasureProperties l ν B ∧
      ∀ φ, Arcs.Bc φ → ∀ g, coF 1 φ j g = ∫ y in B, φ (y * g) * conj (ch n y) ∂ν := by
    induction j generalizing l with
    | zero =>
      refine ⟨_, _, Proofs₂.UnipotentMeasureTrivialGroup.main reductionTheory_matrix_holds k m l (by omega), fun φ _ g => ?_⟩
      have : ch n (1 : G k m) = 1 := by simpa using unipotentCharacter_rational (n := n) (1 : GL (Fin m) k)
      rw [setIntegral_dirac, ite_eq_left (Set.mem_singleton _), this, map_one, mul_one, one_mul]; rfl
    | succ j ih =>
      obtain ⟨ν, B, Z, H⟩ := ih (l + 1) (by omega) (by omega)
      refine ⟨_, _, zmS k m l ν B (by omega) Z, fun φ hφ g => ?_⟩
      rw [int_step (by omega) Z (boundedContinuous_mul_conj_unipotentCharacter hφ g), coF, show m - 1 - j = l by omega, step]
      congr 1; funext x
      rw [H φ hφ, ← integral_mul_const]
      refine setIntegral_congr_fun Z.mB fun y hy => ?_
      have c := (reductionTheory_matrix_holds (Ad k) m).col l x 0
      simp only [unipotentCharacter_mul₆ (Z.zB y hy).1 c.1.1, map_mul, mul_assoc, map_one, one_mul]
      rw [ch.eq_def n (col l x), c.2.2, ite_eq_left ⟨hl, by omega⟩]
  exact this _ _ (by omega) n.lt_succ_self

variable (k m l) in
def RationalUnfoldingSubgroup : Subgroup (GL (Fin m) k) where
  carrier := {γ | IsUnipotentTrivialColumns₂ l γ}
  one_mem' := ((reductionTheory_matrix_holds k m).zs l).1
  mul_mem' := ((reductionTheory_matrix_holds k m).zs l).2.1 _ _
  inv_mem' := ((reductionTheory_matrix_holds k m).zs l).2.2 _
instance zact : MulAction (RationalUnfoldingSubgroup k m l) (G k m) := MulAction.compHom _ (rat.comp (RationalUnfoldingSubgroup k m l).subtype)
instance : MeasurableConstSMul (RationalUnfoldingSubgroup k m l) (G k m) := ⟨fun _ => measurable_const_mul _⟩
theorem smulInvariantMeasure_unfoldingSubgroup (Z : UnipotentHaarMeasureProperties l ν B) : SMulInvariantMeasure (RationalUnfoldingSubgroup k m l) (G k m) ν := ⟨fun c s hs => by
  rw [← Measure.map_apply (measurable_const_smul c) hs]; exact congrArg (· s) (Z.left _ (partialUnipotent_rational c.2))⟩
theorem dom (Z : UnipotentHaarMeasureProperties l ν B) : IsFundamentalDomain (RationalUnfoldingSubgroup k m l) B ν where
  nullMeasurableSet := Z.mB.nullMeasurableSet
  ae_covers := Z.ae.mono fun y hy => (Z.uq y hy).exists
  aedisjoint a b e := Disjoint.aedisjoint <| Set.disjoint_left.2 fun y ha hb => by
    rw [Set.mem_smul_set_iff_inv_smul_mem] at ha hb
    have z : IsUnipotentTrivialColumns₂ l y := by simpa using ((reductionTheory_matrix_holds _ m).zs l).2.1 _ _ (partialUnipotent_rational a.2) (Z.zB _ ha : IsUnipotentTrivialColumns₂ l (rat a.1⁻¹ * y))
    exact e (inv_injective ((Z.uq y z).unique (y₁ := (a⁻¹ : RationalUnfoldingSubgroup k m l)) (y₂ := (b⁻¹ : RationalUnfoldingSubgroup k m l)) ha hb))
theorem lintegral_unfolding (Z : UnipotentHaarMeasureProperties l ν B) (f : G k m → ℝ≥0∞) : ∫⁻ y, f y ∂ν = ∑' ζ : RationalUnfoldingSubgroup k m l, ∫⁻ y in B, f (rat ζ.1⁻¹ * y) ∂ν :=
  have := smulInvariantMeasure_unfoldingSubgroup Z; (dom Z).lintegral_eq_tsum' f
theorem integral_eq_tsum_setIntegral_unfold (Z : UnipotentHaarMeasureProperties l ν B) {f : G k m → ℂ} (hf : Integrable f ν) : ∫ y, f y ∂ν = ∑' ζ : RationalUnfoldingSubgroup k m l, ∫ y in B, f (rat ζ.1⁻¹ * y) ∂ν :=
  have := smulInvariantMeasure_unfoldingSubgroup Z; (dom Z).integral_eq_tsum' f hf
theorem isFiniteMeasureOnCompacts_of_unfolding (Z : UnipotentHaarMeasureProperties l ν B) : IsFiniteMeasureOnCompacts ν := ⟨fun Ω hΩ => by
  obtain ⟨N, hN⟩ := PoincareSeriesCoefficients.mult hΩ
  have := prob Z
  rw [← lintegral_indicator_one hΩ.measurableSet, lintegral_unfolding Z, ← lintegral_tsum fun ζ =>
    ((measurable_one.indicator hΩ.measurableSet).fun_comp (measurable_const_mul _)).aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun y => (ENNReal.tsum_comp_le_tsum_of_injective (inv_injective.comp Subtype.val_injective)
    fun γ => Ω.indicator 1 (rat γ * y)).trans (hN y)) (by simp)⟩

end Point
end GeneralLinearForms.Steinberg
