import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.LevelDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.CompactAveragingTheorem (norm_sum_le_of_forall_norm_le₆ un1)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin comm1 mul_localEmbed_mem_centreMirabolicSet adelicBlockEmbed_localEmbed co_cen uni_col centreMirabolic_of_unipotent centreMirabolic_blockEmbed_succ norm_pi_le)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (scalarMatrix_commute_left)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem norm_vecMul_le_one (B : AdeleComponentProperties k) {v : Pl k} {n : ℕ} {x : Fin n → v.adicCompletion k}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (hx : ∀ i, ‖x i‖ ≤ 1) (hA : ∀ i j, ‖A i j‖ ≤ 1) (j : Fin n) :
    ‖(x ᵥ* A) j‖ ≤ 1 :=
  norm_sum_le_of_forall_norm_le₆ B _ _ zero_le_one fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hx i) (norm_nonneg _) (hA i j)

theorem dp_le (B : AdeleComponentProperties k) {v : Pl k} {n : ℕ} {x y : Fin n → v.adicCompletion k} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hy : ∀ i, ‖y i‖ ≤ 1) : ‖x ⬝ᵥ y‖ ≤ 1 :=
  norm_sum_le_of_forall_norm_le₆ B _ _ zero_le_one fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hx i) (norm_nonneg _) (hy i)

theorem norm_lastRow_one_le_one (B : AdeleComponentProperties k) {v : Pl k} {n : ℕ} (i : Fin n) :
    ‖lastRow₄ (1 : GL (Fin n) (v.adicCompletion k)) i‖ ≤ 1 := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_apply]
  refine norm_sum_le_of_forall_norm_le₆ B _ _ zero_le_one fun a _ => ?_
  split_ifs
  · show ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a i‖ ≤ 1
    rw [Matrix.one_apply]; split_ifs <;> simp
  · simp

theorem last_le (K : AdelicBasicFactsHold) (hm : 0 < m) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {n κ : GL (Fin m) (v.adicCompletion k)} {l : Fin m → ℤ} (hn : Uni n) (hκ : κ ∈ KO v m) (hl : 0 ≤ l)
    {β : Fin m → v.adicCompletion k} (hβ : ∀ i, ‖β i‖ ≤ 1) :
    ‖lastEntry ((n * dg (fun i => ϖ ^ l i) * κ).val *ᵥ β)‖ ≤ 1 := by
  have B := K.bas k
  have A := K.mat (v.adicCompletion k) m
  rw [(A.cj m le_rfl _ β).2, A.lrow, A.lrow,
    ((A.z0 n).2.2.2.2.2.1 hm).1 (GeneralLinearForms.Proofs₂.MirabolicTowerExpansion.mirabolic_zs A ((A.z0 n).2.1.1 hn))]
  refine dp_le B (norm_vecMul_le_one B (norm_vecMul_le_one B (norm_lastRow_one_le_one B) fun i j => ?_) fun i j => (((K.cmp k m).ko v κ).1 hκ i j).1) hβ
  show ‖(diagonal fun i => ((ϖ ^ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) i j‖ ≤ 1
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact norm_pi_le K.bas K.q1 hϖ (hl i)
  · simp

theorem whittakerCoefficient_mul_integral_column_eq [IsTotallyReal k] [AdeleTopologyProperties k] (K : AdelicBasicFactsHold) (hC : EisensteinSums.MirabolicCoefficientProperties) (hw : LocalIwasawaMirabolicDecomposition) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hm0 : 0 < m)
    {S : Finset (Pl k)} {v : Pl k} {ϖ} {c : k} {F : G k (m + 1) → ℂ} (hϖ : Unif v ϖ) (hv : v ∈ S) (hF : Continuous F)
    (hI : IsInvariantRationalUnipotentFromRow (m + 1) F) (hK : ∀ κ ∈ KO v m, ∀ g, F (g * finitePlaceEmbedding v (up m.le_succ κ)) = F g)
    (descentField1 : ∀ z : (v.adicCompletion k)ˣ, ∃ w : ℂ, ∀ g ∈ CentreMirabolicLocus S, F (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w * F g)
    (hU : IsUnramifiedCharacterOff c {v}ᶜ) (h0 : ∀ y ∈ CentreMirabolicLocus S, gv v y = 1 → ∀ l, ¬ (0 ≤ l) → co c 0 F (y * pw v ϖ l) = 0)
    {β : Fin m → v.adicCompletion k} (hβ : ∀ i, ‖β i‖ ≤ 1) :
    ∀ g ∈ CentreMirabolicLocus S, co c 0 F (g * finitePlaceEmbedding v (col m β)) = co c 0 F g := by
  intro g hg
  obtain ⟨y, hy, hy1, z, b, n, κ, l, hn, hκ, rfl⟩ := hw k m S v ϖ hϖ hv g hg
  obtain ⟨w, hw'⟩ := descentField1 z
  have hm := K.mat
  have A := hm (v.adicCompletion k) (m + 1)
  have law := (hC k (m + 1) c F (m + 1) hF hI 0 (Nat.zero_le _)).2.2.1
  have z1 := fun g => (((hm (Ad k) (m + 1)).z0 g).2.2.1).1
  have e0 : y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ)) * finitePlaceEmbedding v (col m β) =
      finitePlaceEmbedding v (col m ((n * dg (fun i => ϖ ^ l i) * κ).val *ᵥ β)) *
        (y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ))) := by
    have e : blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ) * col m β =
        col m ((n * dg (fun i => ϖ ^ l i) * κ).val *ᵥ β) *
          (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ)) := by
      rw [mul_assoc _ (up m.le_succ _), (A.cj m m.le_succ _ β).1, ← mul_assoc, mul_assoc (blockScalarDiagonal _ _),
        ← (A.col m _ _).2.1, add_comm b, (A.col m _ _).2.1, ← mul_assoc (blockScalarDiagonal _ _), scalarMatrix_commute_left]
      simp only [mul_assoc]
    rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, comm1 K.cmp hy1, mul_assoc]
  rw [e0, law _ _ (z1 _ (uni_jFin K.bas K.cmp v (uni_col hm _ _))), sup_jFin K.bas K.cmp hm, (A.col m _ 0).2.2 0,
    if_pos ⟨hm0, Nat.lt_succ_self m⟩]
  by_cases hl : 0 ≤ l
  · rw [un1 K hU (by simp) (last_le K hm0 hϖ hn hκ hl hβ), one_mul]
  · have e1 : y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ)) =
        (finitePlaceEmbedding v (col m b * up m.le_succ n) * (y * pw v ϖ l)) * finitePlaceEmbedding v (up m.le_succ κ) * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z) := by
      rw [← mul_assoc (finitePlaceEmbedding v _), ← comm1 K.cmp hy1, pw, adelicBlockEmbed_localEmbed K.cmp, mul_assoc (blockScalarDiagonal _ _), scalarMatrix_commute_left]
      simp only [map_mul, mul_assoc]
    have hU' : Uni (col m b * up m.le_succ n : GL (Fin (m + 1)) (v.adicCompletion k)) := by
      have z0 := fun g => ((hm (v.adicCompletion k) (m + 1)).z0 g).2.1
      rw [z0]
      exact ((hm _ _).zs 0).2.1 _ _ ((z0 _).1 (uni_col hm _ _))
        (((hm _ (m + 1)).up m m.le_succ n).2.2.1 0 ((((hm _ m).z0 n).2.1).1 hn))
    have hmem : (finitePlaceEmbedding v (col m b * up m.le_succ n) * (y * pw v ϖ l)) * finitePlaceEmbedding v (up m.le_succ κ) ∈ CentreMirabolicLocus S := by
      rw [← mul_assoc (finitePlaceEmbedding v _), ← comm1 K.cmp hy1, pw, adelicBlockEmbed_localEmbed K.cmp]
      exact mul_localEmbed_mem_centreMirabolicSet K.cmp (mul_localEmbed_mem_centreMirabolicSet K.cmp (mul_localEmbed_mem_centreMirabolicSet K.cmp hy (centreMirabolic_of_unipotent hU')) (centreMirabolic_blockEmbed_succ hm _)) (centreMirabolic_blockEmbed_succ hm _)
    have e2 : (fun x => F (x * finitePlaceEmbedding v (up m.le_succ κ))) = F := funext fun x => hK κ hκ x
    have : co c 0 F (y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ))) = 0 := by
      rw [e1, co_cen hm K.co1 hL c 0 hF _ w hw' _ hmem, ← (K.co1 k (m + 1) c).rt 0 F, e2,
        law _ _ (z1 _ (uni_jFin K.bas K.cmp v hU')), h0 y hy hy1 l hl, mul_zero, mul_zero]
    rw [this, mul_zero]

end GeneralLinearForms.Proofs₂.LevelInvariance
