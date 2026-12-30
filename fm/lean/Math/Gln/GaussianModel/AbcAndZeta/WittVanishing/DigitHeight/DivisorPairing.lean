import Gln.GaussianModel.AbcAndZeta.Lift.Height.Lipschitz

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter FastGrowingBounds
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ Λ' G : ℝ≥0}
    {x y y' z w η : A}

local notation "ν" v:max => meanLogAbs ((v : 𝓞 F) : F)

variable (A) in
def divisorPairing (u : 𝓞 F) :
    BusemannPairing (A) (meanLogAbs (u : F)) :=
  .sum (primeSupport u) (fun 𝔭 => (limitLatticePairing 𝔭).scale (𝔭.nnord u)
    𝔭.normalizedLogNorm_pos.le (mul_one _).symm) (meanLogAbs_eq_sum u)

theorem tendsto_divisorPairing (u : 𝓞 F) {v w} (hv : Represents v y) (hw : Represents w x) :
    Tendsto (fun k => (dyadicScale k : ℝ)⁻¹ * (A.pairing u).pair (v k) (dyadicScale k • w k))
      (hyperfilter ℕ) (𝓝 ((A.divisorPairing u).pair y x)) := by
  simpa only [← mul_div_assoc, ← sum_div, smul_comm (dyadicScale _), inv_mul_eq_div] using!
    tendsto_finsetSum (primeSupport u) fun 𝔭 _ => (BusemannPairing.tendsto_atScales _ dyadicScale_pos hv
      (hw.smul (𝔭.nnord u))).const_mul 𝔭.normalizedLogNorm

theorem divisorPairing_localPerm_smul (v : 𝓞 F) {g : LocalPerm} (fixed : g • x = x) (y) :
    (A.divisorPairing v).pair (g • y) x = (A.divisorPairing v).pair y x := by
  simp only [divisorPairing, BusemannPairing.sum, BusemannPairing.scale,
    ← limitLatticePairing_localPerm_smul _ g y, smul_comm g, fixed]

theorem excess_translate_left (v : 𝓞 F) (c : ℝ) :
    (A.divisorPairing v).excess (y.translate c) η = (A.divisorPairing v).excess y η := by
  have hy := y.represents_out
  have hη := η.represents_out
  have shift : (A.divisorPairing v).pair (y.translate c) η =
      (A.divisorPairing v).pair y η + c * (ν v * η.mean) := by
    have right :=
      (tendsto_divisorPairing v hy hη).add ((hη.tendsto_mean.const_mul (ν v)).const_mul c)
    refine tendsto_nhds_unique (tendsto_divisorPairing v (hy.translate c) hη)
      (right.congr fun k => ?_)
    rw [(A.pairing v).translate_left, (A.pairing v).degreeChange_top, RealFiltration.mean_smul]
    field_simp [NeZero.ne]
  simp only [BusemannPairing.excess, shift, inner_comm _ η, inner_translate]
  ring

theorem mul_relMean_le_submodularGap (v : 𝓞 F) {c c' : ℝ} {z'} (le : y ≤ z'.translate c)
    (sup_le : y ⊔ y' ≤ w) (inf_le : w ⊓ z.translate c' ≤ y') :
    (c' - c) * ν v * y.relMean y' ≤ submodularGap ((A.divisorPairing v).pair · z) y y' +
      (A.divisorPairing v).excess w z +
      dist y (y ⊓ y') * √(ν v * (2 * (A.divisorPairing v).defect z' z)) := by
  let P (k) : FiltrationPairing _ (ν v) :=
    (A.pairing v).scale (dyadicScale k) (inv_nonneg.2 (dyadicScale k).2) (by simp [NeZero.ne])
  set b := A.divisorPairing v
  have limit {Y Z} {y z : A} (hY : Represents Y y) (hZ : Represents Z z) :
      Tendsto (fun k => (P k).pair (Y k) (Z k)) (hyperfilter ℕ) (𝓝 (b.pair y z)) :=
    tendsto_divisorPairing v hY hZ
  have mono {z z' y y' : A} (z_le : z ≤ z') (y_le : y ≤ y') :
      b.pair y z' - b.pair y z ≤ b.pair y' z' - b.pair y' z := by
    obtain ⟨Z, Z', hZ, hZ', Z_le⟩ := exists_represents_le z_le
    obtain ⟨Y, Y', hY, hY', Y_le⟩ := exists_represents_le y_le
    have terms (k) : (P k).pair (Y k) (Z' k) - (P k).pair (Y k) (Z k) ≤
        (P k).pair (Y' k) (Z' k) - (P k).pair (Y' k) (Z k) := (P k).monotone_sub (Z_le k) (Y_le k)
    exact le_of_tendsto_of_tendsto' ((limit hY hZ').sub (limit hY hZ))
      ((limit hY' hZ').sub (limit hY' hZ)) terms
  have shift (y z : A) (a : ℝ) : b.pair y (z.translate a) = b.pair y z + a * (ν v * y.mean) := by
    obtain ⟨Y, hY⟩ : ∃ Y, Represents Y y := ⟨_, y.represents_out⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Represents Z z := ⟨_, z.represents_out⟩
    have right : Tendsto (fun k => (P k).pair (Y k) (Z k) + a * (ν v * (Y k).mean)) (hyperfilter ℕ)
        (𝓝 (b.pair y z + a * (ν v * y.mean))) :=
      (limit hY hZ).add ((hY.tendsto_mean.const_mul _).const_mul a)
    exact tendsto_nhds_unique (limit hY (hZ.translate a))
      (right.congr fun k => ((P k).translate_right ..).symm)
  exact b.mul_relMean_le_submodularGap (fun z_le _ _ => mono z_le) shift le sup_le inf_le

theorem mul_relMean_le_submodularGap_inner {c c' : ℝ} (le : y ≤ z.translate c)
    (inf_le : (y ⊔ y') ⊓ z.translate c' ≤ y') :
    (c' - c) * y.relMean y' ≤ submodularGap (⟪·, z⟫) y y' := by
  simpa [BusemannPairing.ofPoint, BusemannPairing.excess, BusemannPairing.defect, inner_self] using
    (BusemannPairing.ofPoint 0).mul_relMean_le_submodularGap
      (fun le => by simpa [BusemannPairing.ofPoint] using monotone_inner_sub le)
      (by simp [BusemannPairing.ofPoint, inner_translate]) le le_rfl inf_le

theorem isLocalSum_divisorPairing {v : 𝓞 F} (le : ν v * ‖x‖ ≤ G) :
    IsLocalSum G ((A.divisorPairing v).pair · x) :=
  ⟨primeSupport v, fun 𝔭 => 𝔭.nnord v • x,
    by simpa [EuclideanCone.norm_smul, meanLogAbs_eq_sum, sum_mul, mul_assoc] using le, rfl⟩

theorem isLocalSum_divisorPairing_add {v v' : 𝓞 F} (coprime : IsCoprime v v') {x' : A}
    (le : ν v * ‖x‖ + ν v' * ‖x'‖ ≤ G) :
    IsLocalSum G fun y => (A.divisorPairing v).pair y x + (A.divisorPairing v').pair y x' := by
  classical
  have disjoint := coprime.disjoint_primeSupport
  let z (𝔭) := if 𝔭 ∈ primeSupport v then 𝔭.nnord v • x else 𝔭.nnord v' • x'
  have split (f : _ → A → ℝ) : ∑ 𝔭 ∈ disjUnion _ _ disjoint, f 𝔭 (z 𝔭) =
      ∑ 𝔭 ∈ primeSupport v, f 𝔭 (𝔭.nnord v • x) + ∑ 𝔭 ∈ primeSupport v', f 𝔭 (𝔭.nnord v' • x') := by
    rw [sum_disjUnion]
    congr 1 <;> refine sum_congr rfl fun 𝔭 mem => ?_
    · simp [z, mem]
    · simp [z, disjoint_right.1 disjoint mem]
  refine ⟨disjUnion _ _ disjoint, z, ?norm, funext fun y => ?sum⟩
  case norm =>
    rw [split fun 𝔭 w => 𝔭.normalizedLogNorm * ‖w‖]
    simpa [EuclideanCone.norm_smul, meanLogAbs_eq_sum, sum_mul, mul_assoc] using le
  exact (split fun 𝔭 w => 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y w).symm

theorem excess_le_add_sqrt {v : 𝓞 F} (le : 2 * (ν v * ‖z‖) ≤ Λ) (le' : 2 * (ν v * ‖z‖) ≤ Λ') :
    (A.divisorPairing v).excess y z ≤
      lipschitzHeight Λ 0 y + ‖y‖ * √(ν v * (2 * lipschitzHeight Λ' 0 z)) := by
  set b := A.divisorPairing v
  set H := lipschitzHeight Λ 0 y
  set H' := lipschitzHeight Λ' 0 z
  have moved : IsLocalSum (min Λ Λ' / 2) (b.pair · z) := isLocalSum_divisorPairing <| by
    grw [NNReal.coe_div, NNReal.coe_min, ← le, ← le']
    simp
  have quadratic (t : ℝ≥0) : t * b.excess y z ≤ t * H + H' + ν v * ((t * ‖y‖) ^ 2 / 2) := by
    let s := t • y ∔ z
    have split : lipschitzHeight 0 0 s - b.pair s z ≤ t * (H - b.pair y z) + (H' - b.pair z z) := by
      grw [moved.lipschitzHeight_sub_le, lipschitzHeight_coneAdd_le, lipschitzHeight_smul,
        moved.lipschitzHeight_le_sub (Λ := Λ) (by simp),
        moved.lipschitzHeight_le_sub (Λ := Λ') (by simp)]
    have back : b.pair s z ≤
        ν v * (((t * ‖y‖) ^ 2 + ‖z‖ ^ 2 + 2 * (t * ⟪y, z⟫) + ‖z‖ ^ 2) / 2) := by
      simpa [BusemannPairing.defect, s, norm_coneAdd_sq, EuclideanCone.norm_smul,
        EuclideanCone.inner_smul_left, mul_div_assoc] using b.defect_nonneg s z
    have self : ν v * ‖z‖ ^ 2 ≤ b.pair z z := inner_self z ▸ b.inner_le z z
    unfold BusemannPairing.excess
    linarith [lipschitzHeight_nonneg (Λ := 0) (x := s)]
  have height_nonneg : 0 ≤ 2 * H' := mul_nonneg zero_le_two lipschitzHeight_nonneg
  rw [← sub_le_iff_le_add', Real.sqrt_mul b.weight_nonneg, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity [EuclideanCone.norm_nonneg y])
    (by positivity) fun t => ?_
  simp only [mul_pow, Real.sq_sqrt, b.weight_nonneg, height_nonneg]
  linarith [quadratic t]

end FiltrationCone
