import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.SummabilityFromPole

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLocalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetShalikaBound
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem bump (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (hn : 0 < n) :
    ∃ F : (Fin n → EE k) → ℝ, IsBumpVanishingAtZero F ∧ 0 < ∫ x, F x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have bs0 : BorelSpace (EE k) := Prod.borelSpace
  have bs : BorelSpace (Fin n → EE k) := Pi.borelSpace
  have i1 : (volume : Measure (EE k)).IsAddHaarMeasure := inferInstance
  have i2 : MeasurableAdd (EE k) := inferInstance
  have i3 : SigmaFinite (volume : Measure (EE k)) := inferInstance
  have i4 : (volume : Measure (Fin n → EE k)).IsAddHaarMeasure := inferInstance
  have i5 : IsLocallyFiniteMeasure (volume : Measure (Fin n → EE k)) := inferInstance
  let c : Fin n → EE k := fun _ => 1
  have hc : c ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  let b : ContDiffBump c := ⟨‖c‖ / 4, ‖c‖ / 2, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, ?_, fun x => b.nonneg⟩, b.integral_pos⟩
  refine b.zero_of_le_dist ?_
  rw [dist_zero_left]
  show ‖c‖ / 2 ≤ ‖c‖
  linarith

theorem isModulus_one (k : Type) [Field k] [NumberField k] (S : Set (Pl k)) : IsModulus₂ S (1 : (Ad k)ˣ) :=
  ⟨by simp, fun v => by simp, fun v _ => by simp⟩

theorem integral_le_add_split_logNormDet {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (φ : G k n → ℂ) τ M F σ :
    UnfoldedWhittakerSquareIntegral φ τ M F Set.univ σ ≤ UnfoldedWhittakerSquareIntegral φ τ M F {g | lnd g < 0} σ + UnfoldedWhittakerSquareIntegral φ τ M F {g | 0 ≤ lnd g} σ := by
  have e : (Set.univ : Set (G k n)) = {g | lnd g < 0} ∪ {g | 0 ≤ lnd g} := by
    ext g; simp [lt_or_ge]
  unfold UnfoldedWhittakerSquareIntegral
  rw [e]
  exact lintegral_union_le _ _ _

theorem integral_le_integral_univ {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (φ : G k n → ℂ) τ M F σ (E : Set (G k n)) :
    UnfoldedWhittakerSquareIntegral φ τ M F E σ ≤ UnfoldedWhittakerSquareIntegral φ τ M F Set.univ σ :=
  lintegral_mono_set (Set.subset_univ _)

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_dif → RankinSelbergIntegrals.St_herm → UnramifiedSmoothVectorExists → SmallDeterminantPartPole → LargeDeterminantPartBounded → LocalFactorPieriBound → IntegralComparisonCuspForm → SatakeBoundOfPieriSummable → SatakeParameterBoundAllNumberFields := by
  intro hq hadl hdif hherm hprep hneg hpos hloc hcmp hbnd k _ _ f v a hs
  refine ⟨hherm k f v a hs, ?_⟩
  have : AdeleTopologyProperties k := hadl k
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨η, t, M₁, φ, hη, hIn, hSm, hM₁, hLev, hB, ht, hco, ha⟩ := hprep k f v a D hs hD
  obtain ⟨F, hF, hFi⟩ := bump k f.n f.pos
  have hQ : 0 < q v := by linarith [(hq k).1 v]
  obtain ⟨K, P, -, h1⟩ := hneg k f.n η φ 1 F f.pos hη hIn.1 hIn.2.1 (isModulus_one k _) hF
  obtain ⟨B, h2⟩ := hpos k f.n φ M₁ 1 F f.pos hIn.1.1 hSm hM₁.2.1 hLev (isModulus_one k _) hF
  obtain ⟨s, hs1, hs0, C, h3⟩ := hloc k f.n φ v a D t 1 F f.pos hIn.1.1 (hIn.2.2 v (by simp)) ha hD hB ht (by simp) hco hF
  obtain ⟨φ₂, M₂, hCu₂, hz₂, hne₂, hM₂, h4⟩ := hcmp k f.n η φ v a D t 1 f.pos hIn hD hB hco (isModulus_one k _)
  obtain ⟨K₂, P₂, hP₂, h5⟩ := hneg k f.n η φ₂ M₂ F f.pos hη hCu₂ hz₂ hM₂ hF
  refine hbnd f.n a s (q v) f.pos hQ hs1 (by rw [hs0]; exact one_ne_zero) ?_
  refine summable_div_pow_of_ennreal_pole_bound (fun j => ‖s (pad f.n fun _ : Fin 1 => j)‖ ^ 2) (fun j => by positivity) (q v) hQ P₂ K₂ C P K B (hP₂ hne₂ hFi) fun σ hσ1 hσ2 => ?_
  calc _ ≤ (∑' j : ℕ, ENNReal.ofReal (‖s (pad f.n fun _ : Fin 1 => j)‖ ^ 2 / q v ^ (σ * j))) * UnfoldedWhittakerSquareIntegral φ (dg t) 1 F {g | NK v g} σ :=
        mul_le_mul_right (((h5 σ hσ1 hσ2).2.trans (integral_le_integral_univ _ _ _ _ _ _)).trans (h4 F σ)) _
    _ ≤ ENNReal.ofReal C * UnfoldedWhittakerSquareIntegral φ 1 1 F Set.univ σ := h3 σ hσ1.le hσ2
    _ ≤ _ := mul_le_mul_right ((integral_le_add_split_logNormDet _ _ _ _ _).trans (add_le_add (h1 σ hσ1 hσ2).1 (h2 σ hσ2))) _

end GeneralLinearForms.Proofs₂.JacquetShalikaLocalBound
