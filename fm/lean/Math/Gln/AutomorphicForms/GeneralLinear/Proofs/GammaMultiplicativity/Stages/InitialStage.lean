import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.CommutingElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInitialStage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

theorem main : GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_ball → LocalZetaFunction.St_chr → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → ClassAdmissibility.ClassRightTranslate → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.LevelIffLocalLevel → St_p0 := by
  intro _ hball hchr hbas hcmp _ _ _ hco2 hco4 hclX hcoL hfsum hlevj k _ _ _ _ v μ _ f φ c₀ hCl hGs
  have C := hcmp k f.n
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hmu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main hbas hbox hsa
  have havg := GeneralLinearForms.Proofs₂.AdelicAverages.main hbas hbox hsa hmu
  have hcusp := GeneralLinearForms.Proofs₂.AdelicCuspForms.main hsa hmu havg
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨B, hB⟩ := hcf.bdd
  have hinv : IsInvariantRationalUnipotentFromRow f.n φ := fun γ g _ => hcf.inv γ g
  have hW : co (1 : k) 0 φ ≠ 0 := (hco4 k f.n 1 (BoundedContinuousFunction.ofNormedAddCommGroup φ hcf.cont B hB) one_ne_zero ((hcusp k f.n φ).1 hcf)).2
    (fun h => hcf.ne (by have := congrArg (fun F : AdelicBoundedContinuous k f.n => (F : G k f.n → ℂ)) h; exact this))
  have hty : ∀ y g, IsUnipotentTrivialColumns₂ (0 + 1) y → co (1 : k) 0 φ (y * g) = psi (algebraMap k _ (1 : k) * sup 0 y) * co (1 : k) 0 φ g :=
    (hco2 k f.n 1 (BoundedContinuousFunction.ofNormedAddCommGroup φ hcf.cont B hB) hinv 0).2.1
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hW
  set y₀ : G k f.n := y * finitePlaceEmbedding v (gv v y)⁻¹ with hy₀
  have h0 : gv v y₀ = 1 := by rw [hy₀, map_mul, (C.jF v _).2.1, mul_inv_cancel]
  have rel : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) →
      ∀ g, m.sum (fun x a => a * co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (g * x))) = 0 := by
    intro m hm g
    have ea : ∀ Φ : G k f.n → ℂ, ∀ h, act (m.mapDomain (finitePlaceEmbedding v)) Φ h = m.sum (fun x a => a * Φ (h * finitePlaceEmbedding v x)) := fun Φ h => by
      unfold act
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    have e1 : act (m.mapDomain (finitePlaceEmbedding v)) φ = act 0 φ := by
      funext h; rw [ea, hm h]; simp [act]
    have e2 := hcoL k f.n 1 0 (m.mapDomain (finitePlaceEmbedding v)) φ hcf.cont
    rw [e1, hcoL k f.n 1 0 0 φ hcf.cont] at e2
    have e3 := congrFun e2 (y₀ * finitePlaceEmbedding v g)
    rw [ea] at e3
    simp only [map_mul, ← mul_assoc]
    rw [← e3]; simp [act]
  refine ⟨fun x => co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v x), rfl, by simp, ⟨gv v y, ?_⟩, fun u g hu => ?_, fun t g ht => ?_, rel, fun g => ?_, hGs.1, 1, 0, one_ne_zero, by simp⟩
  · show co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (gv v y)) ≠ 0
    rw [hy₀, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]; exact hy
  · show co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (u * g)) = _ * co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v g)
    rw [map_mul, ← mul_assoc, mul_localEmbedding_comm C h0, mul_assoc, hty _ _ (zs1 (GeneralLinearForms.Proofs₂.LocalEmbeddingUnipotent.unipotent_localEmbedding v u hu)), map_one, one_mul, GeneralLinearForms.Proofs₂.LocalEmbeddingUnipotent.superdiagonal_localEmbedding]
  · have e : t = fun _ => 1 := funext fun j => ht j (Nat.zero_le _)
    have e1 : dg (fun _ : Fin f.n => (1 : (v.adicCompletion k)ˣ)) = 1 := Units.ext (by simp [dg])
    rw [e, e1, one_mul]
    simp [chU]
  · have hCl' := hclX k f φ (finitePlaceEmbedding v g) hCl
    obtain ⟨-, -, M', -, hLev'⟩ := id hCl'
    have hLv : Lev {v} M' (fun h => φ (h * finitePlaceEmbedding v g)) := fun y g hy => hLev' y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
    have hLj := (hlevj k v f.n M' _).1 hLv
    obtain ⟨ρ, hρ⟩ := hchr k v
    filter_upwards [hGs.2 _ hCl', eventually_gt_atTop (0 : ℝ)] with R hR R0 e x
    rw [stage_zero_eq_right_translate]
    have hT := (hball k v f.n _ ρ 1 R hρ (by simp) R0).1
    rw [← GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore.ballChar_eq_indicatorChar] at hT
    have rel' : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ h, m.sum (fun x a => a * (fun h => φ (h * finitePlaceEmbedding v g)) (h * finitePlaceEmbedding v x)) = 0) →
        ∀ g', m.sum (fun x a => a * (fun x => co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (x * g))) (g' * x)) = 0 :=
      fun m hm g' => relation_right_translate (φ := φ) (F := fun x => co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v x)) rel g m hm g'
    exact serL (φ := fun h => φ (h * finitePlaceEmbedding v g)) (F := fun x => co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (x * g))) hfsum μ (M'.isUnit.map (pv v)).ne_zero e hT rel' hLj (c₀ e) (hR e) x

end GeneralLinearForms.Proofs₂.GammaInitialStage
