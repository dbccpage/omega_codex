import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.HeckeRelationIntegrated

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem rel (hsat : St_sat) (hB : AllBlockMatrixIdentities) (hcos : St_cos) (hL : IdeleLogNormProperties k) (hC : AdelicGLComponentProperties k l) (hb : AdeleComponentProperties k)
    {w y : ℝ} {e : G k i → ℂ} {Θ : G k (i + l) → ℂ}
    {v : Pl k} {α β : Multiset ℂ} (hPP1 : ∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g) (hSat : Sat v Θ α)
    (hI : ∀ (X : G k (i + l)) d', Integrable (dnI y e (fun g => Θ (g * X)) d') (mb k i w))
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    (hT : ∀ p ≤ i, ∀ d', ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p ϖ : GL (Fin i) (v.adicCompletion k)) : _ ⧸ KO v i),
      dn w y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) d' =
        ((q v ^ (-(y + l / 2) * p) : ℝ) : ℂ) * (√(q v) : ℂ) ^ (p * (i - p)) * β.esymm p * dn w y e Θ d')
    (d : G k l) {j : ℕ} (hj : j ≤ i + l) :
    (√(q v) : ℂ) ^ (j * (i + l - j)) * α.esymm j * dn w y e Θ d =
      ∑ p ∈ ad i l j, (q v : ℂ) ^ (p.1 * (l - p.2)) * (((q v ^ (-(y + l / 2) * p.1) : ℝ) : ℂ) *
        (√(q v) : ℂ) ^ (p.1 * (i - p.1)) * β.esymm p.1 *
          (exp ((i : ℂ) / 2 * ((p.2 * Real.log (q v) : ℝ) : ℂ)) * hecke v (blockScalarDiagonal p.2 ϖ) (dn w y e Θ) d)) := by
  rw [show dn w y e Θ d = (∫ a, dnI y e Θ d a ∂mb k i w) * exp ((i : ℂ) / 2 * ((lnd d : ℝ) : ℂ)) from rfl,
    ← mul_assoc, intg hsat hB hcos hPP1 hSat hI hϖ d hj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2, -⟩ := mem_ad hp
  have hO1 := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite (k := k) hcos hp1 hϖ
  have hO2 := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite (k := k) hcos hp2 hϖ
  rw [mul_assoc]
  congr 1
  rw [finsum_mem_comm_of_finite _ _ hO1 hO2, finsum_mem_mul_const _ hO2]
  have hk : ∀ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
      (∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
        ∫ a, dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a ∂mb k i w) *
          exp ((i : ℂ) / 2 * ((lnd d : ℝ) : ℂ)) =
      ((q v ^ (-(y + l / 2) * p.1) : ℝ) : ℂ) * (√(q v) : ℂ) ^ (p.1 * (i - p.1)) * β.esymm p.1 *
        (exp ((i : ℂ) / 2 * ((p.2 * Real.log (q v) : ℝ) : ℂ)) * dn w y e Θ (d * finitePlaceEmbedding v h'.out)) := by
    intro h' hh'
    have hl : lnd (d * finitePlaceEmbedding v h'.out) = lnd d - p.2 * Real.log (q v) := by
      rw [lnd_mul_eq_add hL, logNormDet_heckeCoset_out hC hL hb hp2 hϖ h' hh']; ring
    have hE : exp ((i : ℂ) / 2 * ((lnd d : ℝ) : ℂ)) = exp ((i : ℂ) / 2 * ((lnd (d * finitePlaceEmbedding v h'.out) : ℝ) : ℂ)) *
        exp ((i : ℂ) / 2 * ((p.2 * Real.log (q v) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, hl]; congr 1; push_cast; ring
    rw [hE, ← mul_assoc, finsum_mem_mul_const _ hO1]
    have h2 := hT p.1 hp1 (d * finitePlaceEmbedding v h'.out)
    rw [show (∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
        (∫ a, dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a ∂mb k i w) *
          exp ((i : ℂ) / 2 * ((lnd (d * finitePlaceEmbedding v h'.out) : ℝ) : ℂ))) =
        ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
          dn w y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) from rfl, h2]
    ring
  rw [finsum_congr fun h' => finsum_congr fun hh' => hk h' hh']
  unfold hecke
  simp only [finsum_mem_eq_finite_toFinset_sum _ hO2, Finset.mul_sum]

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
