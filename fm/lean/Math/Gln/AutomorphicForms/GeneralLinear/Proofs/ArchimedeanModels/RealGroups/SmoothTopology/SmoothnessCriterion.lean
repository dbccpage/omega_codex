import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.OnePlaceExpansions

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Asymptotics
open scoped Classical ComplexConjugate ENNReal Topology ContDiff BoundedContinuousFunction Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothnessCriterion₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {n : ℕ}

theorem ofReal_smul_boundedContinuous (r : ℝ) (w : AdelicBoundedContinuous k n) : (r : ℂ) • w = r • w := by ext g; simp

theorem rightTranslate_mul_eq₂ (a b : G k n) (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ (a * b) w = RightTranslationOperator₂ a (RightTranslationOperator₂ b w) := by
  show RtH (a * b) w = _
  rw [map_mul]; rfl

theorem orb_unit (w : AdelicBoundedContinuous k n) (u : GL (Fin n) (EE k)) : orb w u.val = RightTranslationOperator₂ (jE u) w := by
  unfold orb
  rw [dif_pos u.isUnit, IsUnit.unit_of_val_units]

theorem orb_mul (w : AdelicBoundedContinuous k n) (u : GL (Fin n) (EE k)) (z : Matrix (Fin n) (Fin n) (EE k)) : orb w (u.val * z) = RightTranslationOperator₂ (jE u) (orb w z) := by
  by_cases h : IsUnit z
  · obtain ⟨x, rfl⟩ := h
    rw [← Units.val_mul, orb_unit, orb_unit, map_mul, rightTranslate_mul_eq₂]
  · have h' : ¬ IsUnit (u.val * z) := fun e => h ((Units.isUnit_units_mul u z).1 e)
    unfold orb
    rw [dif_neg h, dif_neg h', map_zero]

variable {J : Type} (F : J → AdelicBoundedContinuous k n) (d : J → ι → Fin n × Fin n × Bool → J)
variable (hyp : ∀ j i, ∃ C δ : ℝ, 0 < δ ∧ ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) →
    ‖RepresentationAtInfinitePlace A i y (F j) - F j - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℂ) • F (d j i (a, b, false)) + (RCLike.im ((y.val - 1) a b) : ℂ) • F (d j i (a, b, true)))‖ ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2)

include hyp in
theorem taylor (hp : ElementAtInfinityEqProductOfParts) (j : J) : (fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) (F j) - F j -
    ∑ q : ι × Fin n × Fin n × Bool, ((RealCoordinateAtPlace A q (x.val - 1) : ℝ) : ℂ) • F (d j q.1 q.2)) =O[𝓝 1] fun x => ‖x.val - 1‖ ^ 2 := by
  have := isBigO_list_prod_sub_sub_sum (𝓝 1) (fun i (x : GL (Fin n) (EE k)) => RepresentationAtInfinitePlace A i (A.gI i x)) (fun i x w => norm_rightTranslate_le_norm _ w) (F j) (ee A F d j) _
    (H1 A F d hyp j) (H3 A F d hyp j) Finset.univ.toList
  refine this.congr_left fun x => ?_
  have e1 : (Finset.univ.toList.map fun i => RepresentationAtInfinitePlace A i (A.gI i x)).prod = RightTranslationOperator₂ (jE x) := by
    rw [hp k 𝕜 ι A n x, pj]
    show _ = RtH _
    rw [map_list_prod, List.map_map]; rfl
  have e2 : (Finset.univ.toList.map fun i => ee A F d j i x).sum =
      ∑ q : ι × Fin n × Fin n × Bool, ((RealCoordinateAtPlace A q (x.val - 1) : ℝ) : ℂ) • F (d j q.1 q.2) := by
    rw [Finset.sum_map_toList]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ee]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [add_comm]; rfl
  rw [e1, e2]

include hyp in
theorem hfd (hp : ElementAtInfinityEqProductOfParts) (j : J) (u : GL (Fin n) (EE k)) : HasFDerivAt (orb (F j))
    (∑ q : ι × Fin n × Fin n × Bool, ((RealCoordinateAtPlace A q).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) (EE k)) (Ring.inverse u.val))).smulRight
      (orb (F (d j q.1 q.2)) u.val)) u.val := by
  obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin n) (Fin n) (EE k) → AdelicBoundedContinuous k n, g = fun z => orb (F j) z - F j -
    ∑ q : ι × Fin n × Fin n × Bool, ((RealCoordinateAtPlace A q (z - 1) : ℝ) : ℂ) • F (d j q.1 q.2) := ⟨_, rfl⟩
  have gO : g =O[𝓝 1] fun z => ‖z - 1‖ ^ 2 := by
    have e : 𝓝 (1 : Matrix (Fin n) (Fin n) (EE k)) = map Units.val (𝓝 (1 : GL (Fin n) (EE k))) :=
      (Units.isOpenEmbedding_val.map_nhds_eq 1).symm
    rw [e, isBigO_map]
    refine (taylor A F d hyp hp j).congr_left fun x => ?_
    simp only [hg, Function.comp, orb_unit]
  have ht : Tendsto (fun Y : Matrix (Fin n) (Fin n) (EE k) => 1 + u⁻¹.val * Y) (𝓝 0) (𝓝 1) := by
    have : Continuous fun Y : Matrix (Fin n) (Fin n) (EE k) => 1 + u⁻¹.val * Y := continuous_const.add (continuous_const.mul continuous_id)
    simpa using this.tendsto 0
  have o1 := gO.comp_tendsto ht
  have o2 : (fun Y : Matrix (Fin n) (Fin n) (EE k) => ‖1 + u⁻¹.val * Y - 1‖ ^ 2) =O[𝓝 0] fun Y => ‖Y‖ ^ 2 := by
    have := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) (EE k)) u⁻¹.val).isBigO_id (𝓝 0)).norm_norm.pow 2
    refine this.congr_left fun Y => ?_
    simp
  have o3 : (fun Y : Matrix (Fin n) (Fin n) (EE k) => ‖Y‖ ^ 2) =o[𝓝 0] fun Y => Y := isLittleO_norm_pow_id one_lt_two
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.trans (isBigO_of_le _ fun Y => ?_) (o1.trans o2)).trans_isLittleO o3
  have e : orb (F j) (u.val + Y) - orb (F j) u.val - (∑ q : ι × Fin n × Fin n × Bool, ((RealCoordinateAtPlace A q).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) (EE k))
      (Ring.inverse u.val))).smulRight (orb (F (d j q.1 q.2)) u.val)) Y = RightTranslationOperator₂ (jE u) (g (1 + u⁻¹.val * Y)) := by
    have e0 : u.val + Y = u.val * (1 + u⁻¹.val * Y) := by rw [mul_add, mul_one, Units.mul_inv_cancel_left]
    rw [e0, orb_mul, hg]
    simp only [map_sub, map_sum, map_smul, orb_unit, add_sub_cancel_left, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.mul_apply', Ring.inverse_unit]
    simp only [ofReal_smul_boundedContinuous]
    rfl
  rw [e]
  exact norm_rightTranslate_le_norm _ _

theorem hc_abs {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (L : R →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (fun y => L.comp (ContinuousLinearMap.mul ℝ R (Ring.inverse y))) {y | IsUnit y} := by
  intro y hy
  obtain ⟨u, rfl⟩ := hy
  have h1 : ContDiff ℝ ∞ (fun T : R →L[ℝ] R => L.comp T) := (ContinuousLinearMap.compL ℝ R R ℝ L).contDiff
  have h2 : ContDiff ℝ ∞ (fun z : R => ContinuousLinearMap.mul ℝ R z) := (ContinuousLinearMap.mul ℝ R).contDiff
  exact ((h1.comp h2).contDiffAt.comp u.val (contDiffAt_ringInverse ℝ u)).contDiffWithinAt

theorem main : ElementAtInfinityEqProductOfParts → SmoothOfFirstOrderTaylorExpansion := by
  intro hp k _ _ 𝕜 _ ι _ A n J F d _ hyp j
  refine abs_smooth {y : Matrix (Fin n) (Fin n) (EE k) | IsUnit y} Units.isOpen (fun j => orb (F j)) (fun j q => d j q.1 q.2)
    (fun q y => (RealCoordinateAtPlace A q).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) (EE k)) (Ring.inverse y))) (fun q y hy => ?_)
    (fun j y hy => ?_) j
  · exact hc_abs (RealCoordinateAtPlace A q) y hy
  · obtain ⟨u, rfl⟩ := hy
    exact hfd A F d hyp hp j u

end GeneralLinearForms.Proofs₂.SmoothnessCriterion₂
