import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.SectionAtTranslate
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalModelSectionValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.LocalSectionOnCell (sectionMulLastRowEntry_on_cell mem_cell_of_sectionMulLastRowEntry_ne_zero)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (shiftD blockDiag_one₃ blockDiag_mul₄)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

theorem act_sum {H ι : Type} [Group H] (s : Finset ι) (y : ι → H) (w : ι → ℂ) (F : H → ℂ) (g : H) :
    act (∑ i ∈ s, Finsupp.single (y i) (w i)) F g = ∑ i ∈ s, w i * F (g * y i) := by
  unfold act
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)

theorem aJ_sum_single_apply {n : ℕ} {ι : Type} (s : Finset ι) (y : ι → GL (Fin n) (v.adicCompletion k)) (w : ι → ℂ) (Φ : G k n → ℂ) (g : G k n) :
    aJ v (∑ i ∈ s, Finsupp.single (y i) (w i)) Φ g = ∑ i ∈ s, w i * Φ (g * finitePlaceEmbedding v (y i)) := by
  unfold aJ
  rw [Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
  exact act_sum s _ w Φ g

theorem aJ_apply_eq_sum_support {n : ℕ} (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) (g : G k n) :
    aJ v m Φ g = ∑ x ∈ m.support, m x * Φ (g * finitePlaceEmbedding v x) := by
  unfold aJ act
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

theorem sum_section_translate_eq_zero_of_local_relation (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hU : EisensteinSums.BigCellFactorsUnique) (hF : EisensteinSums.BigCellSectionWellDefined) (S : Finset (Pl k)) (hv : v ∈ S) M b (Φ : G k i → ℂ) (θn : (Ad k)ˣ →* ℂ) (z : ℂ)
    (hS : SecD S M b Φ (th1 θn)) (ξn : (v.adicCompletion k)ˣ →* ℂ) (hξ : ∀ t, ξn t = cu θn v t) (F : GL (Fin i) (v.adicCompletion k) → ℂ)
    (hM : ∀ m : GL (Fin i) (v.adicCompletion k) →₀ ℂ, act m F = 0 → aJ v m Φ = 0) (D : BigCellDecomposition₂ k i 1) (h0 : D.IsAdaptedToPlaces S)
    {ι : Type} (T : Finset ι) (c : ι → ℂ) (y : ι → GL (Fin (i + 1)) (v.adicCompletion k))
    (hrel : ∀ g, ∑ j ∈ T, c j * sectionMulLastRowEntry v i F z (pv v M.val) ξn (g * y j) = 0) :
    ∑ j ∈ T, c j * sec S M b Φ (th1 θn) z (D.el * finitePlaceEmbedding v (y j)) = 0 := by
  choose e α h1 h2 using fun y => key hb hc hl hU hF S hv M b Φ θn z hS ξn hξ F D h0 y
  have r1 : act (∑ j ∈ T, Finsupp.single (α (y j)) (c j * e (y j))) F = 0 := funext fun a => by
    rw [act_sum]
    have := hrel (bl a 1 * (wb i 1 * uni (pv v ∘ D.x)))
    simp only [h1] at this
    have e2 : ∑ j ∈ T, c j * (exp (Real.log ‖a.val.det‖ / 2) * e (y j) * F (a * α (y j))) =
        exp (Real.log ‖a.val.det‖ / 2) * ∑ j ∈ T, c j * e (y j) * F (a * α (y j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2] at this
    exact (mul_eq_zero.1 this).resolve_left (exp_ne_zero _)
  have r2 := congrFun (hM _ r1) D.a
  rw [aJ_sum_single_apply] at r2
  simp only [h2]
  have e3 : ∑ j ∈ T, c j * (c0 v S M b θn z D * e (y j) * Φ (D.a * finitePlaceEmbedding v (α (y j)))) =
      c0 v S M b θn z D * ∑ j ∈ T, c j * e (y j) * Φ (D.a * finitePlaceEmbedding v (α (y j))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3, r2]; simp

theorem section_relation_of_act_eq_zero (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hU : EisensteinSums.BigCellFactorsUnique) (hF : EisensteinSums.BigCellSectionWellDefined) (S : Finset (Pl k)) (hv : v ∈ S) M b (Φ : G k i → ℂ) (θn : (Ad k)ˣ →* ℂ) (z : ℂ)
    (hS : SecD S M b Φ (th1 θn)) (ξn : (v.adicCompletion k)ˣ →* ℂ) (hξ : ∀ t, ξn t = cu θn v t) (F : GL (Fin i) (v.adicCompletion k) → ℂ)
    (hM : ∀ m : GL (Fin i) (v.adicCompletion k) →₀ ℂ, act m F = 0 → aJ v m Φ = 0) (m' : GL (Fin (i + 1)) (v.adicCompletion k) →₀ ℂ)
    (hm : act m' (sectionMulLastRowEntry v i F z (pv v M.val) ξn) = 0) (h : G k (i + 1)) :
    ∑ x ∈ m'.support, m' x * sec S M b Φ (th1 θn) z (h * finitePlaceEmbedding v x) = 0 := by
  by_cases hz : ∀ x ∈ m'.support, sec S M b Φ (th1 θn) z (h * finitePlaceEmbedding v x) = 0
  · exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, mul_zero]
  push Not at hz
  obtain ⟨x₀, -, hx₀⟩ := hz
  have hE : ∃ D : BigCellDecomposition₂ k i 1, D.IsAdaptedToPlaces S ∧ D.el = h * finitePlaceEmbedding v x₀ := by
    by_contra hn; apply hx₀; unfold sec; rw [dif_neg hn]
  obtain ⟨D, h0, e⟩ := hE
  have := sum_section_translate_eq_zero_of_local_relation hb hc hl hU hF S hv M b Φ θn z hS ξn hξ F hM D h0 m'.support m' (fun x => x₀⁻¹ * x) fun g => by
    have := congrFun hm (g * x₀⁻¹)
    simp only [← mul_assoc]
    exact this
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this
  rw [e, map_mul, map_inv]; congr 2; group

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → EisensteinSums.BigCellFactorsUnique → EisensteinSums.BigCellSectionWellDefined → EisensteinSums.BigCellSectionInvariance → EisensteinSums.BigCellSectionContinuous → EisensteinSums.BigCellSectionLevel → EisensteinSums.EisensteinSumAutomorphic → LevelIffLocalLevel → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → GeneralLinearForms.RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalSectionMemInduced → LocalSectionHasLevel → EisensteinSeriesIsModel := by
  intro hb hl hU hF _ _ _ _ hlevj hc _ _ _ _ _ _ _ _ _ _ hsvI hsvL k _ _ _ v i S M b Φ R ξ θn β F hv hβ _ hξ hS _ ⟨U, r', hU', hbd⟩ hM
  refine ⟨hsvI k v i R _ ξ β F hβ hM.1, ?_, fun m' hm => ?_⟩
  · obtain ⟨t₁, ht₁, hL⟩ := hM.2.1
    refine hsvL k v i R (pv v M.val) t₁ (ξ i) F (M.isUnit.map (pv v)).ne_zero (hS.lt v hv) ht₁ hL fun κ hκ => ?_
    have lv : Lev {v} M (th1 θn) := fun y g hy => hS.lev.2 y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
    have := (hlevj k v 1 M (th1 θn)).1 lv κ hκ 1
    unfold th1 at this
    rw [one_mul, map_one, map_one] at this
    rw [hξ, cu, ← eq_dia_one_det₂ κ, this]
  · funext h
    rw [aJ_apply_eq_sum_support]
    unfold eis
    have sm : ∀ x : GL (Fin (i + 1)) (v.adicCompletion k), Summable fun γ : RationalParabolicCosets k i 1 => sec S M b Φ (th1 θn) (R : ℂ) (rat γ.out * (h * finitePlaceEmbedding v x)) :=
      fun x => Summable.of_norm_bounded (hU'.mul_right _) fun γ => hbd γ _
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun x _ => (sm x).mul_left _]
    have : ∀ γ : RationalParabolicCosets k i 1, ∑ x ∈ m'.support, m' x * sec S M b Φ (th1 θn) (R : ℂ) (rat γ.out * (h * finitePlaceEmbedding v x)) = 0 := fun γ => by
      simp only [← mul_assoc]
      exact section_relation_of_act_eq_zero hb hc hl hU hF S hv M b Φ θn R hS (ξ i) hξ F hM.2.2 m' hm (rat γ.out * h)
    simp only [this, tsum_zero]; rfl

end GeneralLinearForms.Proofs₂.LocalModelSectionValue
