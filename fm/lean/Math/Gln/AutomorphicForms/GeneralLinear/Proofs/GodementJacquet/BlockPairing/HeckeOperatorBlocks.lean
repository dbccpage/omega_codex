import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.HeckeCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem finitePlaceEmbedding_blockDiag (hB : AllBlockMatrixIdentities) (v : Pl k) (h : GL (Fin i) (v.adicCompletion k)) (h' : GL (Fin l) (v.adicCompletion k)) :
    (finitePlaceEmbedding v (bl h h') : G k (i + l)) = bl (finitePlaceEmbedding v h) (finitePlaceEmbedding v h') :=
  (((hB (v.adicCompletion k) i l).map (Ad k) h h').2 _).1

theorem jFin_uni (hB : AllBlockMatrixIdentities) (v : Pl k) (x : Blk (i + l) i → v.adicCompletion k) :
    ∃ x' : Blk (i + l) i → Ad k, (finitePlaceEmbedding v (uni x) : G k (i + l)) = uni x' :=
  ⟨_, (((hB (v.adicCompletion k) i l).map (Ad k) 1 1).2 _).2.2 x⟩

theorem map_id' {R : Type} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : GeneralLinearGroup.map (RingHom.id R) g = g := by
  ext; simp

theorem exists_blockDiag_mul_unipotent_eq₂ (hB : AllBlockMatrixIdentities) (a : G k i) (d : G k l) (x : Blk (i + l) i → Ad k) :
    ∃ x' : Blk (i + l) i → Ad k, bl a d * uni x = uni x' * bl a d := by
  obtain ⟨γ, hγ⟩ := ((hB (Ad k) i l).val a d).2.2.2
  have := hγ (Ad k) (RingHom.id _) x
  rw [map_id'] at this
  exact ⟨_, this⟩

theorem blockDiag_mem_maximalCompact₂ (hB : AllBlockMatrixIdentities) (v : Pl k) {κ : GL (Fin i) (v.adicCompletion k)} {κ' : GL (Fin l) (v.adicCompletion k)}
    (hκ : κ ∈ KO v i) (hκ' : κ' ∈ KO v l) : bl κ κ' ∈ KO v (i + l) := by
  obtain ⟨a, rfl⟩ := hκ
  obtain ⟨b, rfl⟩ := hκ'
  exact ⟨bl a b, (((hB (v.adicCompletionIntegers k) i l).map (v.adicCompletion k) a b).1 _)⟩

theorem sat_blk (hsat : St_sat) (hB : AllBlockMatrixIdentities) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (Θ : G k (i + l) → ℂ)
    (hΘu : ∀ (x : Blk (i + l) i → Ad k) g, Θ (uni x * g) = Θ g)
    (hΘK : ∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g) (a : G k i) (d : G k l) {j : ℕ} (hj : j ≤ i + l) :
    hecke v (blockScalarDiagonal j ϖ) Θ (bl a d) = ∑ p ∈ ad i l j, (q v : ℂ) ^ (p.1 * (l - p.2)) *
      ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p.1 ϖ : GL (Fin i) _) : _ ⧸ KO v i),
        ∑ᶠ h' ∈ MulAction.orbit (KO v l) ((blockScalarDiagonal p.2 ϖ : GL (Fin l) _) : _ ⧸ KO v l),
          Θ (bl a d * bl (finitePlaceEmbedding v h.out) (finitePlaceEmbedding v h'.out)) := by
  have hU : ∀ (x : Blk (i + l) i → v.adicCompletion k) g,
      (fun y => Θ (bl a d * finitePlaceEmbedding v y)) (uni x * g) = (fun y => Θ (bl a d * finitePlaceEmbedding v y)) g := by
    intro x g
    obtain ⟨x', hx'⟩ := jFin_uni hB v x
    obtain ⟨x'', hx''⟩ := exists_blockDiag_mul_unipotent_eq₂ hB a d x'
    simp only
    rw [map_mul, hx', ← mul_assoc, hx'', mul_assoc, hΘu]
  have hK : ∀ x ∈ KO v (i + l), ∀ g, (fun y => Θ (bl a d * finitePlaceEmbedding v y)) (g * x) = (fun y => Θ (bl a d * finitePlaceEmbedding v y)) g := by
    intro x hx g
    simp only
    rw [map_mul, ← mul_assoc, hΘK x hx]
  have := hsat k v i l ϖ (fun y => Θ (bl a d * finitePlaceEmbedding v y)) hϖ hU hK j hj
  unfold hecke
  simp only [finitePlaceEmbedding_blockDiag hB] at this
  exact this

theorem apply_blockDiagonal_mul_eq (hB : AllBlockMatrixIdentities) (Φ : G k (i + l) → ℂ) (a x : G k i) (d h' : G k l) :
    Φ (bl a d * bl x h') = (fun g => Φ (g * bl x 1)) (bl a (d * h')) := by
  simp only
  rw [← ((hB (Ad k) i l).mul).2, ← ((hB (Ad k) i l).mul).2, mul_one]

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
