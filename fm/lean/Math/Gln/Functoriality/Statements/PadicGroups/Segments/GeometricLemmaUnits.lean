import Gln.Functoriality.Statements.PadicGroups.Segments.GeometricLemmaExponents
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace JointExponentGeometricLemma
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (mu lv nT tensorBlockRep BlockJacquetDatum smooth_ten irred_ten ind_eq emb_eq DB_phi_eq_levi lev_single lev_val)
open LocalHarmonicAnalysis.Jac (glD tG smooth_nS SS' leviInducedRepresentation smooth_leviInducedRepresentation dl_inv_eq_one_of_mem_G0 tw_apply)
open LocalHarmonicAnalysis.SquareIntegrableExponents (HasInvariantEigenfunctional Ex S lt)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent exponent_tensor_split sum_S)
open scoped TensorProduct
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
theorem split_num (g : ∀ i, (σ i).Good) {μ : Fin n → ℤ} {z z1 : ℂ} {s : Equiv.Perm (Fin n)}
    (x1 : Ex (nT σ) ((BlockJacquetDatum v β).U (μ ∘ s.symm)) ((BlockJacquetDatum v β).t (μ ∘ s.symm)) z1)
    (n1 : ‖z‖ = qv v ^ (-(SS' 0 μ 0 μ - SS' 0 μ (mu β ∘ s) μ : ℝ)) * ‖z1‖) : ∃ x : Fin β.r → ℝ,
    (∀ i, IsRealExponent (σ i) (fun a => μ (s.symm a.1)) (x i)) ∧ ‖z‖ = qv v ^ (-(S μ μ / 2 + ∑ i, x i)) := by
  have sm := smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten g)
  obtain ⟨ζ, a, n2⟩ := exponent_tensor_split g (x1.qe _ sm (LocalHarmonicAnalysis.Jac.irr_tw (irred_ten g)) trivial trivial fun a b r => r.2)
  have q := residueCard_pos₃ v
  have nz : ∀ i, 0 < ‖ζ i‖ := fun i => norm_pos_iff.2 fun e => let ⟨l, l0, _, b⟩ := a i
    l0 (LinearMap.ext fun y => by rw [← LocalHarmonicAnalysis.Jac.pi_inv' (π := (σ i).π) _ y, b, e, zero_mul]; rfl)
  let κ := μ ∘ s.symm
  refine ⟨fun i => -Real.logb (qv v) ‖ζ i‖ - S (fun a : β.B i => κ a.1) (fun a => κ a.1) / 2,
    fun i => ⟨_, a i, by
      show _ = qv v ^ (-((S (fun a : β.B i => κ a.1) (fun a => κ a.1) : ℝ) / 2 + (_ - _)))
      rw [add_sub_cancel, neg_neg, Real.rpow_logb q (one_lt_residueCard₇ v).ne' (nz i)]⟩, ?_⟩
  have e1 : SS' 0 μ (mu β ∘ s) μ = SS' 0 κ (mu β) κ :=
    Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => by simp [κ]
  have e2 := congrArg (Int.cast (R := ℝ)) (sum_S (β := β) κ)
  rw [n1, n2, LocalHarmonicAnalysis.SquareIntegrableExponents.leviRootSum_zero_eq_rootSum, e1, ← LocalHarmonicAnalysis.SquareIntegrableExponents.S_perm s.symm μ μ, Finset.prod_congr rfl fun i _ =>
    (Real.rpow_logb q (one_lt_residueCard₇ v).ne' (nz i)).symm, ← Real.rpow_sum_of_pos q, ← Real.rpow_add q, ← Real.rpow_add q]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
  push_cast at e2; linarith
theorem geo_gl (g : ∀ i, (σ i).Good) {μ : Fin n → ℤ} {z : ℂ} {I : Type} (u : I → GLv (Fin n) v) (cu : I → Fin n → Fv F v)
    (du : ∀ k, (u k).val = diagonal (cu k)) (uK : ∀ k, u k ∈ IntegralGLSubgroup v (Fin n)) (hu : ∀ k a b, μ a = μ b → cu k a = cu k b)
    (H : IsJointExponent (leviInducedRepresentation β.levi ((glD v _).U (mu β)) (nT σ)) ((glD v _).U μ)
      fun g c => (g = (glD v (Fin n)).t μ ∧ c = z) ∨ ((∃ k, g = u k) ∧ c = 1)) :
    ∃ (s : Equiv.Perm (Fin n)) (x : Fin β.r → ℝ), (∀ i, IsRealExponent (σ i) (fun a => μ (s a.1)) (x i)) ∧
      ‖z‖ = qv v ^ (-(S μ μ / 2 + ∑ i, x i)) ∧
      ∀ k m, (β.levi m).val = diagonal (cu k ∘ s) → Ex (nT σ) ((BlockJacquetDatum v β).U (μ ∘ s)) m 1 := by
  obtain ⟨s, -, ⟨z1, x1, n1⟩, hu⟩ := geometric_lemma_joint_exponents (lv β) (smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten g))
    (κ := μ) (x := μ) (z := z) (fun a b _ => id) u cu du uK (fun k a b _ => hu k a b) H
  obtain ⟨w, p, e⟩ := split_num g x1 n1
  exact ⟨s.symm, w, p, e, hu⟩
theorem tprod_mem_coinvariantKernel {κ : Fin n → ℤ} (x : ∀ i, (σ i).Y) (i) {y} (hy : y ∈ cv (σ i).π (unipotentRadicalGL (fun a : β.B i => κ a.1) (Fv F v))) :
    (PiTensorProduct.tprod ℂ).toLinearMap x i y ∈ cv (nT σ) ((BlockJacquetDatum v β).U κ) := by
  classical
  refine coinvariantsKer_le₂ (S := (cv (nT σ) ((BlockJacquetDatum v β).U κ)).comap ((PiTensorProduct.tprod ℂ).toLinearMap x i)) (fun u hu w => ?_) hy
  have m : Pi.mulSingle i u ∈ (BlockJacquetDatum v β).U κ := mem_unipotentRadicalGL.2 fun a b k => by
    rw [DB_phi_eq_levi, lev_single]; split_ifs with c
    · rw [mem_unipotentRadicalGL.1 hu ⟨a, c.1⟩ ⟨b, c.2⟩ k]; simp [one_apply]
    · rfl
  have := action_sub_mem_coinvariantsKer (π := nT σ) m ((PiTensorProduct.tprod ℂ).toLinearMap x i w)
  rw [tw_apply, dl_inv_eq_one_of_mem_G0 ((BlockJacquetDatum v β).U_le_G0 trivial m), Units.val_one, one_smul] at this
  rw [Submodule.mem_comap, map_sub, emb_eq σ x i u w trivial]
  exact this
theorem generalisedEigenvalueModulo_tensor {κ : Fin n → ℤ} {d : ∀ i, GLv (β.B i) v} {ζ : Fin β.r → ℂ}
    (h : ∀ i, GeneralisedEigenvalueModulo (cv (σ i).π (unipotentRadicalGL (fun a : β.B i => κ a.1) (Fv F v))) ((σ i).π (d i)) (ζ i)) :
    GeneralisedEigenvalueModulo (cv (nT σ) ((BlockJacquetDatum v β).U κ)) (tensorBlockRep σ d) (∏ i, ζ i) := by
  classical
  have one : ∀ i, GeneralisedEigenvalueModulo (cv (nT σ) ((BlockJacquetDatum v β).U κ)) (tensorBlockRep σ (Pi.mulSingle i (d i))) (ζ i) := fun i => by
    obtain ⟨N, a⟩ := h i
    refine ⟨N, fun y => ?_⟩
    induction y using PiTensorProduct.induction_on with
    | add x y p q => rw [map_add]; exact add_mem p q
    | smul_tprod r x =>
      rw [map_smul, ← AutomorphicRepresentationsGL.Red.emb_self σ x i]
      refine Submodule.smul_mem _ _ ?_
      have := LocalHarmonicAnalysis.MirabolicRankinSelberg.map_aeval_of_intertwining _ (b := tensorBlockRep σ (Pi.mulSingle i (d i))) (fun y => emb_eq σ x i (d i) y trivial) ((X - C (ζ i)) ^ N) (x i)
      simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at this
      rw [← this]; exact tprod_mem_coinvariantKernel x i (a _)
  have : ∀ s : Finset (Fin β.r), GeneralisedEigenvalueModulo (cv (nT σ) ((BlockJacquetDatum v β).U κ)) (tensorBlockRep σ fun i => if i ∈ s then d i else 1) (∏ i ∈ s, ζ i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun y => by simp [show (fun _ => 1 : ∀ i, GLv (β.B i) v) = 1 from rfl]⟩
    | insert i s hi ih =>
      have cm : Commute (Pi.mulSingle i (d i) : ∀ i, GLv (β.B i) v) fun i => if i ∈ s then d i else 1 := funext fun j => by
        by_cases k : j = i
        · subst k; simp [hi]
        · simp [k]
      have := (one i).mul (cm.map (tensorBlockRep σ)) ih
      rw [← map_mul] at this
      rw [Finset.prod_insert hi]
      convert this using 2
      funext j
      by_cases k : j = i
      · subst k; simp [hi]
      · simp [k]
  simpa using this Finset.univ
end
end JointExponentGeometricLemma
end AdmissibleField
