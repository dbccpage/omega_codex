import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.HeckeRelationPointwise

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem lnd_mul_eq_add (hL : IdeleLogNormProperties k) {n : ℕ} (g h : G k n) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, hL.mul]

theorem mem_ad {i l j : ℕ} {p : ℕ × ℕ} (hp : p ∈ ad i l j) : p.1 ≤ i ∧ p.2 ≤ l ∧ p.1 + p.2 = j := by
  have hp' := Finset.mem_filter.1 hp
  exact ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp'.1).1),
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp'.1).2), hp'.2⟩

theorem intg (hsat : St_sat) (hB : AllBlockMatrixIdentities) (hcos : St_cos) {w y : ℝ} {e : G k i → ℂ} {Θ : G k (i + l) → ℂ}
    {v : Pl k} {α : Multiset ℂ} (hPP1 : ∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g) (hSat : Sat v Θ α)
    (hI : ∀ (X : G k (i + l)) d', Integrable (dnI y e (fun g => Θ (g * X)) d') (mb k i w))
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (d : G k l) {j : ℕ} (hj : j ≤ i + l) :
    (√(q v) : ℂ) ^ (j * (i + l - j)) * α.esymm j * ∫ a, dnI y e Θ d a ∂mb k i w =
      ∑ p ∈ ad i l j, (q v : ℂ) ^ (p.1 * (l - p.2)) *
        ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
          ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
            ∫ a, dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a ∂mb k i w := by
  rw [← integral_const_mul]
  simp_rw [heckeRelation_pairingIntegrand_pointwise hsat hB hcos hPP1 hSat hϖ d hj]
  have hterm : ∀ p ∈ ad i l j,
      Integrable (fun a => ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
          ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
            dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a) (mb k i w) ∧
      ∫ a, (∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
          ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
            dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a) ∂mb k i w =
        ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
          ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
            ∫ a, dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a ∂mb k i w := by
    intro p hp
    obtain ⟨hp1, hp2, -⟩ := mem_ad hp
    have hO1 := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite (k := k) hcos hp1 hϖ
    have hO2 := GeneralLinearForms.Proofs₂.KernelConvolutionRules.orbit_finite (k := k) hcos hp2 hϖ
    have hin : ∀ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
        Integrable (fun a => ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
          dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a) (mb k i w) ∧
        ∫ a, (∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
          dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a) ∂mb k i w =
        ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
          ∫ a, dnI y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) (d * finitePlaceEmbedding v h'.out) a ∂mb k i w :=
      fun h _ => integrable_and_integral_finsum_mem _ hO2 _ fun h' _ => hI _ _
    have := integrable_and_integral_finsum_mem _ hO1 _ fun h hh => (hin h hh).1
    exact ⟨this.1, this.2.trans (finsum_congr fun h => finsum_congr fun hh => (hin h hh).2)⟩
  rw [integral_finsetSum _ fun p hp => (hterm p hp).1.const_mul _]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_const_mul, (hterm p hp).2]

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
