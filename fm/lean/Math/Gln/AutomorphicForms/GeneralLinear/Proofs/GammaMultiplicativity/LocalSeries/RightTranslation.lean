import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.CommutingElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.Conjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.DeterminantExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.SatakeOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSeriesRightTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.GammaInitialStage GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def mv (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (wt : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : GL (Fin n) (v.adicCompletion k) →₀ ℂ :=
  m.sum fun x a => Finsupp.single (x * g) (a * wt x)

theorem mvSum (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (wt : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (Θ : GL (Fin n) (v.adicCompletion k) → ℂ) :
    ((mv m wt g).sum fun z b => b * Θ z) = m.sum fun x a => a * wt x * Θ (x * g) := by
  unfold mv
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  exact Finsupp.sum_congr fun x _ => by rw [Finsupp.sum_single_index (by simp)]

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → LocalZetaFunction.St_chr → LocalZetaFunction.St_ball → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.LevelIffLocalLevel → TranslatesPreserveLocalWhittaker → SeriesScalarsTransferByRelations := by
  intro _ hbas hcmp _ hchr hball hfsum _ _ k _ _ v μ _ ϖ t n φ F c₀ t' hLab ht' hLφ hrel hGs η
  refine ⟨(hGs η).1, fun g => ?_⟩
  have hkcj := GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation.main hbas hcmp
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨t₁, ht₁, -, hcj⟩ := hkcj k v n t' g⁻¹ ht'
  obtain ⟨t₂, ht₂, h21, h2t⟩ : ∃ t₂ : v.adicCompletion k, t₂ ≠ 0 ∧ ‖t₂‖ ≤ ‖t₁‖ ∧ ‖t₂‖ ≤ ‖t‖ := by
    rcases le_total ‖t₁‖ ‖t‖ with h | h
    · exact ⟨t₁, ht₁, le_rfl, h⟩
    · exact ⟨t, hLab.2.1, h, le_rfl⟩
  have hj : ∀ x : GL (Fin n) (v.adicCompletion k), gv v (finitePlaceEmbedding v x) = x := fun x => ((hcmp k n).jF v x).2.1
  set wt : GL (Fin n) (v.adicCompletion k) → ℂ := fun x => cx v η.1⁻¹ (GeneralLinearGroup.det x) with hwt
  have wmul : ∀ x y, wt (x * y) = wt x * wt y := fun x y => by simp only [hwt, map_mul]
  have wne : ∀ x, wt x ≠ 0 := fun x => by simp only [hwt, cx]; exact Units.ne_zero _
  have wK : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t₂, wt κ = 1 := by
    intro κ hκ
    have hd : ‖(GeneralLinearGroup.det κ).val - 1‖ ≤ ‖t‖ :=
      (GeneralLinearForms.Proofs₂.DeepTwistGaussSums.det_near (hbas k) v t₂ ht₂ (h2t.trans hLab.2.2.le) (of.symm κ.val) fun a b => hκ.2 a b).trans h2t
    have h1 : η.1 (GeneralLinearGroup.det κ) = 1 := η.2.2 _ hd
    simp only [hwt, cx, MonoidHom.comp_apply, MonoidHom.inv_apply, h1]; simp
  have eφ : ∀ y, localDetTwist v η (fun y => φ (y * finitePlaceEmbedding v g)) y = φ (y * finitePlaceEmbedding v g) * wt (gv v y) := fun y => rfl
  have eF : ∀ x, auxiliaryLocalDatum₂ v η F (x * g) = F (x * g) * wt (x * g) := fun x => rfl
  have hLη : HasLevelAlong v (finitePlaceEmbedding v) t₂ (localDetTwist v η fun y => φ (y * finitePlaceEmbedding v g)) := by
    intro κ hκ y
    rw [eφ, eφ, map_mul, hj, wmul, wK κ hκ, mul_one]
    congr 1
    have hκ1 : κ ∈ PrincipalCongruenceSubgroup₉ v n t₁ := ⟨hκ.1, fun a b => (hκ.2 a b).trans h21⟩
    have := hLφ _ (hcj κ hκ1) (y * finitePlaceEmbedding v g)
    rw [← this, inv_inv]
    congr 1
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have rel' : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ g', m.sum (fun x a => a * localDetTwist v η (fun y => φ (y * finitePlaceEmbedding v g)) (g' * finitePlaceEmbedding v x)) = 0) → ∀ g', m.sum (fun x a => a * (fun x => auxiliaryLocalDatum₂ v η F (x * g)) (g' * x)) = 0 := by
    intro m hm g''
    have h1 : aJ v (mv m wt g) φ = 0 := by
      funext g'
      rw [aJE]
      have e1 : ∑ x ∈ (mv m wt g).support, (mv m wt g) x * φ (g' * finitePlaceEmbedding v x) = (mv m wt g).sum fun z b => b * (fun z => φ (g' * finitePlaceEmbedding v z)) z := rfl
      rw [e1, mvSum]
      have h2 := hm g'
      have e2 : (m.sum fun x a => a * localDetTwist v η (fun y => φ (y * finitePlaceEmbedding v g)) (g' * finitePlaceEmbedding v x)) = wt (gv v g') * m.sum fun x a => a * wt x * φ (g' * finitePlaceEmbedding v (x * g)) := by
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun x _ => ?_
        rw [eφ, map_mul (gv v), hj, wmul, map_mul (finitePlaceEmbedding v), mul_assoc g']; ring
      rw [e2] at h2
      exact (mul_eq_zero.1 h2).resolve_left (wne _)
    have h3 := congrFun (hrel _ h1) g''
    have e3 : WhittakerRays.act (mv m wt g) F g'' = (mv m wt g).sum fun z b => b * (fun z => F (g'' * z)) z := rfl
    rw [e3, mvSum] at h3
    have e4 : (m.sum fun x a => a * (fun x => auxiliaryLocalDatum₂ v η F (x * g)) (g'' * x)) = wt g'' * wt g * m.sum fun x a => a * wt x * F (g'' * (x * g)) := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun x _ => ?_
      show m x * auxiliaryLocalDatum₂ v η F (g'' * x * g) = _
      rw [eF, wmul, wmul, mul_assoc g'']; ring
    rw [e4, h3]; simp
  filter_upwards [(hGs η).2 g, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  intro e x
  rw [stage_zero_eq_right_translate]
  have hΨ : TruncatedTraceCharacter₂ v n R ∈ TsF (v.adicCompletion k) n := by
    rw [GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore.ballChar_eq_indicatorChar]
    exact (hball k v n _ ρ 1 R hρ (by simp) hR0).1
  have hh : ∀ g', LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v n R)) (localDetTwist v η fun y => φ (y * finitePlaceEmbedding v g)) g' = c₀ η e * localDetTwist v η (fun y => φ (y * finitePlaceEmbedding v g)) g' := hR e
  exact serL (φ := localDetTwist v η fun y => φ (y * finitePlaceEmbedding v g)) (F := fun x => auxiliaryLocalDatum₂ v η F (x * g)) hfsum μ ht₂ e hΨ rel' hLη (c₀ η e) hh x

end GeneralLinearForms.Proofs₂.LocalSeriesRightTranslation
