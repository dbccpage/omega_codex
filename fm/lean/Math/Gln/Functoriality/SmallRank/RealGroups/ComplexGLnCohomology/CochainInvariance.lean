import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
open Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UCs
open UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem hasDerivAt_adp_one_parameter (Z : S.g) (y : κ → ℝ) (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hK : ∀ t, S.ex Z t ∈ S.K) (i j) :
    HasDerivAt (fun t => S.adp (S.ex Z t) i j) ((∑ a, y a • S.c a) i j) 0 := by
  obtain ⟨l, hl⟩ := ex_lam S
  have e0 : ∀ (y : ι → ℝ) i, l (∑ i, y i • (S.Y i).1) i = y i := fun y i => by simp [hl, Pi.single_apply]
  have e : ∀ k ∈ S.K, ∀ i j, S.adp k i j = l (adL S k⁻¹ (S.Y j)) i := fun k hk i j => by
    rw [adY S (inv_mem hk), inv_inv, e0]
  simp only [e _ (hK _), ← S.toLG.ex_neg]
  have := hasDerivAt_pi.1 (l.hasFDerivAt.comp_hasDerivAt 0 (ad_d S (-Z) (S.Y j) 0)) i
  refine this.congr_deriv ?_
  have br : Z.1 * (S.Y j).1 - (S.Y j).1 * Z.1 = ∑ i', (∑ a, y a • S.c a) i' j • (S.Y i').1 := by
    simp only [hZ, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, S.brXY]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [← e0 (fun i => (∑ a, y a • S.c a) i j) i, ← br]
  simp only [adL_apply, S.toLG.ex_zero, inv_one, map_one, one_mul, mul_one, Submodule.coe_neg]
  noncomm_ring
theorem dLam_lin (y : κ → ℝ) : dLam ((∑ a, y a • S.c a).map Complex.ofReal) =
    ∑ a, (y a : ℂ) • dLam ((S.c a).map Complex.ofReal) := by
  simp only [dLam, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Matrix.sum_apply, Finset.sum_smul]
theorem D_lin (Z : S.g) (y : κ → ℝ) (hZ : Z.1 = ∑ a, y a • (S.X a).1) :
    D S π Z = ∑ a, (y a : ℂ) • D S π (S.X a) := LinearMap.ext fun v => Subtype.ext (by
  obtain ⟨D', B, -, h2, -⟩ := jet v.2
  simp [D_coe, h2, hZ])
theorem aa_eq_sum_smul (Z : S.g) (y : κ → ℝ) (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hW : w.dW Z = ∑ a, (y a : ℂ) • w.dW (S.X a)) :
    aa π w Z = ∑ a, (y a : ℂ) • aa π w (S.X a) := by
  simp only [aa, D_lin Z y hZ, hW, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
theorem RV_map_mul₂ {k k'} (hk : k ∈ S.K) (hk' : k' ∈ S.K) : SmoothCochainAction π w (k * k') = SmoothCochainAction π w k * SmoothCochainAction π w k' := by
  have : smoothVectorAction S π (k * k') = smoothVectorAction S π k * smoothVectorAction S π k' := LinearMap.ext fun v => Subtype.ext (π.mul k k' v)
  rw [SmoothCochainAction, SmoothCochainAction, SmoothCochainAction, matrixTensorOperator_mul₂, ← mul_kronecker_mul, LC_mul hk hk', map_mul, this]
theorem RV_map_one : SmoothCochainAction π w 1 = 1 := by
  have : smoothVectorAction S π 1 = 1 := LinearMap.ext fun v => Subtype.ext (π.one v)
  rw [SmoothCochainAction, LC_one, map_one, one_kronecker_one, this, matrixTensorOperator_one₂]
theorem RV_apply_val (k) (x : Finset ι × δ → SmoothVectors₄ S π) (p) :
    (SmoothCochainAction π w k x p).1 = ∑ q, (LC S k p.1 q.1 * w.W k p.2 q.2) • π.ρ k (x q) := by
  simp [SmoothCochainAction, matrixTensorOperator_apply, coe_rV]
end UnitaryBaseChange.UCs
