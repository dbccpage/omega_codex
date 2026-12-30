import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.FiniteSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem apply_bl_mul_bl_eq_shift (hB : AllBlockMatrixIdentities) (Φ : G k (i + l) → ℂ) (a x : G k i) (d h' : G k l) :
    Φ (bl a d * bl x h') = Φ (bl a (d * h') * bl x 1) := apply_blockDiagonal_mul_eq hB Φ a x d h'

theorem heckeRelation_pairingIntegrand_pointwise (hsat : St_sat) (hB : AllBlockMatrixIdentities) (hcos : St_cos) {y : ℝ} {e : G k i → ℂ} {Θ : G k (i + l) → ℂ}
    {v : Pl k} {α : Multiset ℂ} (hPP1 : ∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g) (hSat : Sat v Θ α)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (d : G k l) {j : ℕ} (hj : j ≤ i + l) (a : G k i) :
    (√(q v) : ℂ) ^ (j * (i + l - j)) * α.esymm j * dnI y e Θ d a =
      ∑ p ∈ ad i l j, (q v : ℂ) ^ (p.1 * (l - p.2)) *
        ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
          ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
            dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a := by
  have h1 := hSat.2.2 ϖ hϖ j hj (bl a d)
  rw [sat_blk hsat hB hϖ Θ hPP1 hSat.2.1 a d hj] at h1
  unfold dnI
  calc (√(q v) : ℂ) ^ (j * (i + l - j)) * α.esymm j * (Θ (bl a d) * exp (-(y + l / 2) * lnd a) * e (transposeInverse₃ a))
      = ((√(q v) : ℂ) ^ (j * (i + l - j)) * α.esymm j * Θ (bl a d)) * (exp (-(y + l / 2) * lnd a) * e (transposeInverse₃ a)) := by ring
    _ = _ := by
      rw [← h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_filter.1 hp
      have hp1 : p.1 ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp'.1).1)
      have hp2 : p.2 ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp'.1).2)
      have hO1 := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite (k := k) hcos hp1 hϖ
      have hO2 := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite (k := k) hcos hp2 hϖ
      rw [mul_assoc, finsum_mem_mul_const _ hO1]
      congr 1
      refine finsum_congr fun h => finsum_congr fun hh => ?_
      rw [finsum_mem_mul_const _ hO2]
      refine finsum_congr fun h' => finsum_congr fun hh' => ?_
      rw [apply_bl_mul_bl_eq_shift hB Θ]
      ring

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
