import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.EisensteinLinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionStepUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem core (hbas : AdelicAnalysis.St_bas) (hht : GodementJacquet.St_ht) (h1 : MirabolicExpansion.St_co1) (heisA : EisensteinSums.EisensteinSumAutomorphic) (hunf : EisensteinSums.BigCellUnfolding₃) (hcoN : GeneralLinearForms.LocalZetaFunction.AveragingKeepsWhittakerCoefficient) (hbigV : GeneralLinearForms.LocalZetaFunction.EisensteinSumOverOpenCell)
    (v : Pl k) (i : ℕ) (c : k) (s sW : G k (i + 1) → ℂ) (hs : Continuous s) (hu : ∀ (u : Blk (i + 1) i → Ad k) h, s (uni u * h) = s h)
    (hPQ : ∀ γ ∈ RationalParabolicSubgroup k i 1, ∀ h, s (rat γ * h) = s h) (hca : ca c s = sW)
    (V : (Blk (i + 1) 1 → k) → ℝ) (r : ℕ) (m : GL (Fin (i + 1)) (v.adicCompletion k) →₀ ℂ) (g : GL (Fin (i + 1)) (v.adicCompletion k)) (y : G k (i + 1)) (hV : Summable V)
    (hVb : ∀ ξ h, ‖s (rat (wb i 1 * uni ξ) * h)‖ ≤ V ξ * hh h ^ r) (U : RationalParabolicCosets k i 1 → ℝ) (r' : ℕ) (hU : Summable U) (hUb : ∀ (γ : RationalParabolicCosets k i 1) h, ‖s (rat γ.out * h)‖ ≤ U γ * hh h ^ r')
    (hNP : NP v c m) (hsup : ∀ h, aJ v m (fun h => s (h * finitePlaceEmbedding v g)) h ≠ 0 → lr (gv v h) 0 ≠ 0) (hy : gv v y = 1) :
    Integrable (fun X => aJ v m (fun h => sW (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + 1))))) (muP k (Blk (i + 1) 1)) ∧
    co c 0 (eis s) (y * finitePlaceEmbedding v g) = ∫ X, aJ v m (fun h => sW (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + 1)))) ∂muP k (Blk (i + 1) 1) := by
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hmu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main hbas hbox hsa
  have hp := GeneralLinearForms.Proofs₂.AdelicAdditiveCharacter₃.main hbas hsa
  have ha := GeneralLinearForms.Proofs₂.AdelicAverages.main hbas hbox hsa hmu
  have hm : ReductionTheory.St_mat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main
  have H := hht k (i + 1)
  obtain ⟨t, ht⟩ : ∃ t : GL (Fin (i + 1)) (v.adicCompletion k) → G k (i + 1), t = fun x => finitePlaceEmbedding v x * finitePlaceEmbedding v g := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : G k (i + 1) → ℂ, f = fun h => ∑ x ∈ m.support, m x * s (h * t x) := ⟨_, rfl⟩
  have haJ : ∀ F : G k (i + 1) → ℂ, aJ v m (fun h => F (h * finitePlaceEmbedding v g)) = fun h => ∑ x ∈ m.support, m x * F (h * t x) := fun F => by
    funext h
    rw [localAction_eq_sum, ht]
    simp only [mul_assoc]
  obtain ⟨cΘ, -, iΘ, -⟩ := heisA k i 1 s U r' hs hPQ hU hUb
  have hsum : ∀ h, Summable fun γ : RationalParabolicCosets k i 1 => s (rat γ.out * h) := fun h => Summable.of_norm_bounded (hU.mul_right _) (fun γ => hUb γ h)
  have A1 : co c 0 (eis s) (y * finitePlaceEmbedding v g) = co c 0 (fun h => eis s (h * finitePlaceEmbedding v g)) y := ((h1 k _ c).rt 0 (eis s) (finitePlaceEmbedding v g) y).symm
  have inv0 : IsInvariantRationalUnipotentFromRow 0 (fun h => eis s (h * finitePlaceEmbedding v g)) := fun γ h _ => by
    show eis s (rat γ * h * _) = _
    rw [mul_assoc]
    exact iΘ γ _ ((hm k (i + 1)).z0 γ).2.2.2.2.1
  have A2 := hcoN k v (i + 1) c (fun h => eis s (h * finitePlaceEmbedding v g)) m (cΘ.comp (continuous_id.mul continuous_const)) inv0 hNP y hy
  have A3 : aJ v m (fun h => eis s (h * finitePlaceEmbedding v g)) = eis f := by
    rw [haJ, hf]
    funext h
    exact (eis_sum m.support m t s hsum h).symm
  have hfPQ : ∀ γ ∈ RationalParabolicSubgroup k i 1, ∀ h, f (rat γ * h) = f h := fun γ hγ h => by
    rw [hf]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hPQ γ hγ]
  have hfu : ∀ (u : Blk (i + 1) i → Ad k) h, f (uni u * h) = f h := fun u h => by
    rw [hf]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hu]
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (hs.comp (continuous_id.mul continuous_const))
  have hfsup : ∀ h, f h ≠ 0 → lr (gv v h) 0 ≠ 0 := by
    rw [haJ, ← hf] at hsup
    exact hsup
  have A4 : co c 0 (eis f) y = co c 0 (fun h => ∑' ξ : Blk (i + 1) 1 → k, f (rat (wb i 1 * uni ξ) * h)) y := by
    refine coY hm h1 c _ _ y fun a hua => hbigV k v i f hfPQ hfsup (a * y) ?_
    rw [map_mul, hy, mul_one]
    intro p q hpq
    show pv v (a.val p q) = _
    rw [hua p q hpq]
    split_ifs <;> simp
  have hVnn : ∀ ξ, 0 ≤ V ξ := fun ξ => by
    have h0 : 0 < hh (1 : G k (i + 1)) ^ r := pow_pos (lt_of_lt_of_le one_pos (H.one 1).1) _
    refine le_of_mul_le_mul_right ?_ h0
    rw [zero_mul]
    exact (norm_nonneg _).trans (hVb ξ 1)
  have hVb' : ∀ ξ h, ‖f (rat (wb i 1 * uni ξ) * h)‖ ≤ (V ξ * ∑ x ∈ m.support, ‖m x‖ * hh (t x) ^ r) * hh h ^ r := fun ξ h => by
    rw [hf]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_assoc (rat _)]
    have h0 : 0 ≤ hh (h * t x) := le_trans zero_le_one (H.one _).1
    calc ‖m x‖ * ‖s (rat (wb i 1 * uni ξ) * (h * t x))‖ ≤ ‖m x‖ * (V ξ * (hh h * hh (t x)) ^ r) :=
          mul_le_mul_of_nonneg_left ((hVb ξ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 ((H.one h).2.2.2 (t x)) r) (hVnn ξ))) (norm_nonneg _)
      _ = V ξ * (‖m x‖ * hh (t x) ^ r) * hh h ^ r := by rw [mul_pow]; ring
  obtain ⟨A5, A5'⟩ := hunf k i 1 c f _ r y hfc hfu hfPQ (hV.mul_right _) hVb'
  have A6 : cd c (ca c f) = aJ v m (fun h => sW (h * finitePlaceEmbedding v g)) := by
    rw [cd1 h1, haJ, hf, ← hca]
    funext h
    exact coefficient_sum_translates hp ha c m.support m t s hs h
  rw [A6] at A5 A5'
  have hcont : Continuous fun X : Blk (i + 1) 1 → Ad k => conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + 1)))) := by
    refine continuous_conj.comp ((hp k).2.2.1.comp (continuous_const.mul ?_))
    unfold SymmetricFunctions.sup
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact (Units.continuous_val.comp GeneralLinearForms.Proofs₂.UnfoldingColumnMean.cont_uni).matrix_elem a b
    · exact continuous_const
  refine ⟨A5.mul_bdd (c := 1) hcont.aestronglyMeasurable (Eventually.of_forall fun X => by simp [(hp k).2.1]), ?_⟩
  rw [A1, ← A2, A3, A4, A5']

end GeneralLinearForms.Proofs₂.InductionStepUnfolding
