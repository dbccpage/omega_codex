import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DegreeFamilies
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.LatticesHadamardBound
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Tail
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Dimensions
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Lengths

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped NNReal

noncomputable section

namespace ExactProducts

namespace IsThinDegree

variable {K : Type} [Field K] {J : LabelledMatrixFun K ProfileWithHeight} (hJ : IsThinDegree J)

def preModel : PreModel K where
  M := hJ.place.genericFibre
  action := hJ.action.genericFibre
  filtration := hJ.filtration
  filtration_smul g x := RealFiltration.ext fun b => hJ.step_smul g (x, -b)
  filtration_nnreal_smul a x := hJ.filtration_smul x a
  filtration_ofCoeffs_add := hJ.filtration_ofCoeffs_add
  exists_tail_le x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    exact ⟨_, hJ.tail_le g ξ⟩

theorem hasTails (law : ∀ p, RayLaw hJ.toIsConvexDegree (hJ.step p)) : hJ.HasTails := by
  have indep : hJ.preModel.Independent := fun x y a b => by
    have product := (law (x, -a)).dim_meet (hJ.step (y, -b))
    rw [dim_meet_unit, ← hJ.step_smul, ← hJ.step_smul] at product
    exact product
  intro x r
  refine (indep.tail_le x r).trans (Real.exp_le_exp.2 ?_)
  have same : ‖hJ.preModel.filtration x‖ = ‖hJ.filtration x‖ := rfl
  rw [same]
  nlinarith [sq_nonneg ‖hJ.filtration x‖]

theorem norm_block_pos (pos : 0 < nu J) : 0 < ‖hJ.filtration (block 1 {(2, 0)})‖ ^ 2 := by
  refine (sq_nonneg _).lt_of_ne' fun zero => pos.not_ge ?_
  rw [sq_eq_zero_iff, EuclideanCone.norm_eq_zero] at zero
  let c : ℝ≥0 := ⟨√(4 / Real.log 2), Real.sqrt_nonneg _⟩
  have scaled : ofCoeffs coin = c • block 1 {(2, 0)} := by
    show _ = c • ofCoeffs (Finsupp.indicator {(2, 0)} fun _ _ => 1)
    rw [← ofCoeffs_smul]
    congr 1
    rw [Finsupp.indicator_singleton, Finsupp.smul_single, NNReal.smul_def, smul_eq_mul, mul_one]
    rfl
  have vanishes : hJ.filtration (ofCoeffs coin) = 0 := by
    rw [← EuclideanCone.norm_eq_zero, scaled, hJ.filtration_smul, EuclideanCone.norm_smul, zero]
    simp
  have whole : hJ.step (ofCoeffs coin, 1) = ⊤ := by
    have := congrArg (·.step (-1)) vanishes
    simpa [filtration, RealFiltration.step_zero] using this
  have le := hJ.pairDegree_sub_le (ofCoeffs coin, 1) 7
  have raised := hJ.raise (1 : Matrix Unit Unit K).bordered_mulVec_surjective
    (Sum.elim (fun _ => (ofCoeffs coin, 1)) fun _ => (0, -7)) 7
  have eight : pairDegree J (ofCoeffs coin, 8) 0 = pairDegree J (ofCoeffs coin, 1) (0, -7) + 7 := by
    refine .trans (congrArg (J _) ?_) (raised.trans (by simp [pairDegree]))
    funext i
    rcases i with i | i <;> simp [Prod.ext_iff]
    norm_num
  rw [whole, dim_top] at le
  simp only [nu, frame, one_smul, Prod.zero_eq_mk] at le ⊢
  simp at le
  simp [Prod.zero_eq_mk] at eight
  linarith

theorem exists_isVarianceNormalized [Fact hJ.HasTails] (nu_pos : 0 < nu J) :
    ∃ c : ℝ≥0, NeZero c ∧ (hJ.model.dilate c).IsVarianceNormalized := by
  let x := block 1 {(2, 0)}
  have pos : 0 < ‖hJ.model.filtration x‖ ^ 2 := by
    rw [← hJ.toRays.norm_mapFiltration, hJ.toRays_filtration]
    exact hJ.norm_block_pos nu_pos
  have ratio : 0 < Real.log 2 / ‖hJ.model.filtration x‖ ^ 2 := by positivity
  refine ⟨.mk _ (Real.sqrt_nonneg _), ⟨NNReal.coe_ne_zero.1 (Real.sqrt_pos.2 ratio).ne'⟩, ⟨?_⟩⟩
  show ‖hJ.model.filtration (_ • x)‖ ^ 2 = _
  rw [hJ.model.filtration_nnreal_smul, EuclideanCone.norm_smul, mul_pow, NNReal.coe_mk,
    Real.sq_sqrt ratio.le, div_mul_cancel₀ _ pos.ne']

end IsThinDegree

variable {K : Type} [Field K] [NumberField K]

theorem Family.IsProduct.hasProductModel {X : Family K} (h : X.IsProduct) : HasProductModel K := by
  have t := h.good.isThinFamily
  have : Fact t.HasTails := ⟨t.hasTails fun p => by
    simpa [Family.ray, PositivePrimitiveFormula.eval_box] using h.law (.box fun _ : Unit => p)⟩
  obtain ⟨c, _, _⟩ := t.exists_isVarianceNormalized h.nu_pos
  let G := t.model.dilate c
  let L : GlobalLattices G.action := t.localLattices
  have hadamard : L.HadamardBound (Set.range G.step) :=
    t.model.range_step_dilate c ▸ t.hadamardBound
  obtain ⟨degree, invariant⟩ := hadamard.exists_invariant_subspaceHeight
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (t.isConvexDegree 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [GaussianModel.step, Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (t.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  have between (n : ℕ) (𝔭 ξ η a b) :
      letI V ζ c := (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step c) n
      V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b) := by
    simp only [steps, smul_add, neg_add]
    exact (t.isConvexDegree 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • η, -b) n
  have dimensions : DimensionsMultiply t.model.action :=
    dimensionsMultiply_of_hom t.model t.action.genericFibre t.toRays t.step t.toRays_step
      t.step_smul fun w T => (h.law w).dim_meet T
  have lengths (𝔭) : LengthsMultiply (t.localLattices 𝔭) :=
    lengthsMultiply_of_eval t.model _ fun w n Y mem => by
      have eval : (t.localLattices 𝔭).app (w.eval (algebraMap _ K) t.model.step) = X.rayAt 𝔭 w :=
        reduction_app_eval _ (t.localLattices_step 𝔭) (t.dim_span_step_eq 𝔭) w
      have law := (h.lawAt 𝔭 w).length n Y mem
      rw [← eval] at law
      exact law.trans (congrArg (· * _) ((t.localLattices 𝔭).dim_app _))
  obtain ⟨η, ⟨⟨zero, price⟩, additive⟩, fixed⟩ := hadamard.exists_invariant
  exact ⟨{
    toGaussianModel := G
    lattices := L
    lattice_step_mem_uIcc := between 1
    degree
    deg_action := invariant }, dimensions, lengths, between, η, zero, additive, fixed, price⟩

end ExactProducts
