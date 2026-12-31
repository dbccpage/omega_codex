import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main
later_mathlib

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology MeasureTheory Discrete
  Gaussian NumberField IsDedekindDomain
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

structure IsThinDegree {O : Type} [CommRing O] (J : LabelledMatrixFun O (PartitionProfile × ℝ)) :
    Prop extends IsConvexDegree J where
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, J v (c • p) = c * J v p
  pairDegree_zero_le : ∀ g a, pairDegree J (frame g a) 0 ≤ laplace a

structure IsThinFamily {K : Type} [Field K] [NumberField K]
    (J : LabelledMatrixFun K (PartitionProfile × ℝ))
    (Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K))
      (PartitionProfile × ℝ)) : Prop extends IsThinDegree J where
  isConvexDegree : ∀ 𝔭, IsConvexDegree (Δ 𝔭)
  hasOrderGE : ∀ 𝔭 (a : 𝓞 K), HasOrderGE (Δ 𝔭) (algebraMap _ _ a) (𝔭.ord (a : K))
  le : ∀ 𝔭 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)}, v.mulVec.Surjective → ∀ p,
    Δ 𝔭 (v.mapAlgebraMap _) p ≤ J (v.mapAlgebraMap K) p
  sum_defect_le : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
    (u : Matrix ρ κ (𝓞 K)) p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (J (u.mapAlgebraMap K).bordered p - Δ 𝔭 (u.mapAlgebraMap _).bordered p) ≤ u.hadamardSize

namespace IsThinDegree

section Ring

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {J : LabelledMatrixFun O (PartitionProfile × ℝ)} {n : ℕ}
  (v : Matrix ρ κ O) (p : κ → PartitionProfile × ℝ)

theorem residueLength_eq_mul (hJ : IsThinDegree J)
    (ne : n ≠ 0) :
    residueLength (.box (hJ.step <| p ·)) v n = n * dim (Sub.span v fun i => hJ.step (p i)) := by
  classical
  let length (n) := residueLength (.box (hJ.step <| p ·)) v n
  let degree (n : ℕ) (u : Matrix ρ κ O) (ξ : ℝ≥0) :=
    borderedDegree J (.fromRows 1 u) (Sum.elim (ξ • p) fun _ => (0, -n))
  have limit (n) : Tendsto (degree n v - degree n 0) atTop (𝓝 (length n)) :=
    hJ.tendsto_residueLength v p fun _ => le_refl n
  have homogeneous (n : ℕ) (ne : n ≠ 0) (u ξ) : degree n u (n * ξ) = n * degree 1 u ξ :=
    .trans (congrArg (J _) (by simp [funext_iff, mul_smul, NNReal.smul_def]))
      (hJ.homogeneous (Matrix.bordered_mulVec_surjective _) n (by positivity) _)
  have linear (n : ℕ) (ne : n ≠ 0) : length n = n * length 1 := by
    have kroneckerWithIdentity : Tendsto (fun ξ => (degree n v - degree n 0) (n * ξ)) atTop (𝓝 (length n)) :=
      (limit n).comp (tendsto_id.const_mul_atTop (by positivity))
    exact tendsto_nhds_unique (kroneckerWithIdentity.congr (by simp [homogeneous n ne, mul_sub]))
      ((limit 1).const_mul _)
  have rate : Tendsto (fun m => length m / m) atTop (𝓝 (length 1)) :=
    tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun m ne => by
      simp [linear m ne, ne])
  exact (linear n ne).trans (congrArg _ (tendsto_nhds_unique rate (tendsto_residueLength_div ..)))

end Ring

open RealFiltration

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  {J : LabelledMatrixFun K (PartitionProfile × ℝ)} (hJ : IsThinDegree J) (x : PartitionProfile)
  (g : LocalPerm) (ξ : Site →₀ ℝ)

local notation "U" => IsConvexDegree.lattice (toIsConvexDegree hJ)
local notation "B" => PlaceModule.ball (IsConvexDegree.place (toIsConvexDegree hJ))

theorem dim_step_le (β : ℝ) : dim (hJ.step (frame g (ξ, β))) ≤ laplace (ξ, β + 1) := by
  let p := frame g (ξ, β)
  let q := frame g (ξ, β + 1)
  have below : hJ.stepLattice p 1 ≤ U p ⊔ B 1 Unit := by
    simpa using (hJ.stepLattice_le p 1 1).trans (sup_le_sup_right inf_le_right _)
  have shift : twist (-1) (U p ⊔ B 1 Unit) = U q ⊔ U 0 := by
    simp [p, q, frame, twist_sup, ← hJ.lattice_zero_neg, hJ.twist_lattice, Prod.zero_eq_mk]
  calc dim (hJ.step p)
    _ = val (hJ.stepLattice p 1) + Fintype.card Unit := rfl
    _ ≤ val (twist (-1) (U p ⊔ B 1 Unit)) := by simpa [val_twist] using val_mono below
    _ = pairDegree J q 0 := by rw [shift, hJ.val_lattice_sup_lattice]
    _ ≤ laplace (ξ, β + 1) := hJ.pairDegree_zero_le ..

theorem tail_le (b : ℝ) : |layerCakeIntegrand val (hJ.step ⟨g • .ofCoeffs ξ, -·⟩) b| ≤
    Real.exp (siteVariance ξ / 2 + 1 - |b|) := by
  rw [abs_layerCakeIntegrand_val]
  split_ifs with nonpos
  ·
    let S := hJ.step (frame g (ξ, -b))
    let S' := hJ.step (frame g (-ξ, b))
    have spans : ⊤ ≤ S ⊔ S' := hJ.top_le_step_zero.trans (by
      simpa [Prod.zero_eq_mk] using (hJ.step_add_mem_uIcc g (ξ, -b) (-ξ, b)).2)
    calc relVal ⊤ S ≤ relVal (S ⊔ S') S := relVal_mono spans le_rfl
      _ ≤ dim S' := by
          grw [relVal_of_ge le_sup_left, CompleteMetricLattice.val_sup_le, add_sub_cancel_left,
            val_eq_dim]
      _ ≤ _ := (hJ.dim_step_le ..).trans_eq (by simp [laplace, abs_of_nonpos nonpos]; ring)
  · calc _ = dim (hJ.step (frame g (ξ, -b))) := by simp [frame, relVal, val_eq_dim, dim_bot]
      _ ≤ _ := (hJ.dim_step_le ..).trans_eq (by simp [laplace, abs_of_pos (not_le.1 nonpos)]; ring)

def filtration : hJ.place.genericFibre.Filtration :=
  have antitone : Antitone (hJ.step ⟨x, -·⟩) := fun a b le =>
    ray_le_iff.2 fun _ => hJ.monotone_stepLattice x (neg_le_neg le)
  { step := (hJ.step ⟨x, -·⟩)
    antitone_step := antitone
    iInf_le_step a := ray_le_iff.2 fun n => hJ.le_stepLattice <| neg_surjective.forall.2 fun b lt =>
      ray_le_iff.1 (biInf_le (hJ.step ⟨x, -·⟩) (Set.mem_Iio.2 (neg_lt_neg_iff.1 lt))) n
    integrable_mul := by
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      exact antitone.integrable_mul_of_tails_le_exp (hJ.tail_le g ξ) }

theorem filtration_smul (a : ℝ≥0) : hJ.filtration (a • x) = a • hJ.filtration x := by
  have of_ne {a : ℝ≥0} (ha : a ≠ 0) (x) : hJ.filtration (a • x) = a • hJ.filtration x :=
    RealFiltration.ext fun b => by
      simpa [step_smul ha, NNReal.smul_def a, mul_div_cancel₀, ha] using!
        hJ.step_nnreal_smul ha (x, -(b / a))
  obtain rfl | ha := eq_or_ne a 0
  ·
    simpa [RealFiltration.zero_smul, EuclideanCone.norm_smul, two_mul, EuclideanCone.norm_eq_zero]
      using congrArg norm (of_ne two_ne_zero 0)
  · exact of_ne ha x

theorem filtration_ofCoeffs_add (ξ η) :
    hJ.filtration (.ofCoeffs (ξ + η)) = hJ.filtration (.ofCoeffs ξ) ∔ hJ.filtration (.ofCoeffs η) :=
  eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [frame, one_smul, Prod.mk_add_mk, ← neg_add] using!
      hJ.step_add_mem_uIcc 1 (ξ, -a) (η, -b)

def HasTails : Prop := ∀ x r, |layerCakeIntegrand val (hJ.filtration x).step r| ≤
  Real.exp (2 ^ 17 * ‖hJ.filtration x‖ ^ 2 + 2 - |r|)

variable [tails : Fact hJ.HasTails]

def rayModel : GaussianModel K where
  M := hJ.place.genericFibre
  action := hJ.action.genericFibre
  filtration := hJ.filtration
  filtration_smul g x := RealFiltration.ext fun b => hJ.step_smul g (x, -b)
  filtration_nnreal_smul a x := hJ.filtration_smul x a
  filtration_ofCoeffs_add := hJ.filtration_ofCoeffs_add
  tail_le := tails.out

def model : GaussianModel K := hJ.rayModel.exists_isGenerated.choose

instance : hJ.model.IsGenerated := hJ.rayModel.exists_isGenerated.choose_spec.choose_spec.1

def toRays : hJ.model.M.Hom hJ.place.genericFibre :=
  hJ.rayModel.exists_isGenerated.choose_spec.choose

theorem toRays_filtration : hJ.toRays.mapFiltration (hJ.model.filtration x) = hJ.filtration x :=
  hJ.rayModel.exists_isGenerated.choose_spec.choose_spec.2 x

theorem toRays_step (p) : hJ.toRays.app (hJ.model.step p) = hJ.step p :=
  congr(($(hJ.toRays_filtration p.1)).step (-p.2)).trans (congrArg (hJ.step ⟨_, ·⟩) (neg_neg _))

theorem dim_span_step (v : Matrix ρ κ K) (p : κ → PartitionProfile × ℝ) :
    dim (Sub.span v fun i => hJ.model.step (p i)) = dim (Sub.span v fun i => hJ.step (p i)) := by
  simp only [← hJ.toRays.dim_app, Hom.app_span, toRays_step]

end IsThinDegree

end ExactProducts
