import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianBases
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.CasimirOperator
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem cayley {u : M n} (hu : uᴴ * u = 1) (hd : (1 + u).det ≠ 0) :
    ∃ Z : M n, Zᴴ = -Z ∧ NormedSpace.exp Z = u := by
  set w : M n := 1 + u with hw_def
  clear_value w
  have hw : IsUnit w.det := isUnit_iff_ne_zero.2 hd
  have hw' : IsUnit wᴴ.det := by rw [det_conjTranspose]; exact hw.star
  set P : M n := (1 - u) * w⁻¹
  have hPw : P * w = 1 - u := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hw, Matrix.mul_one]
  have hskew : Pᴴ = -P := by
    have h1 : wᴴ * (P + Pᴴ) * w = 0 := by
      have e : wᴴ * Pᴴ = (1 - u)ᴴ := by rw [← conjTranspose_mul, hPw]
      rw [show wᴴ * (P + Pᴴ) * w = wᴴ * (P * w) + (wᴴ * Pᴴ) * w by noncomm_ring, hPw, e, hw_def]
      simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one]
      rw [show (1 + uᴴ) * (1 - u) + (1 - uᴴ) * (1 + u) = 2 • (1 - uᴴ * u) by noncomm_ring, hu, sub_self, smul_zero]
    have := congrArg (fun X => (wᴴ)⁻¹ * X * w⁻¹) h1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hw', Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hw, Matrix.mul_one] at this
    exact eq_neg_of_add_eq_zero_right this
  have hrel : u * (1 + P) = 1 - P := by
    have : u * (1 + P) * w = (1 - P) * w := by
      rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, hPw, Matrix.one_mul, hw_def]; noncomm_ring
    have := congrArg (· * w⁻¹) this
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hw, Matrix.mul_one] using this
  set Hm : M n := Complex.I • P
  have hH : Hm.IsHermitian := by
    show Hmᴴ = Hm
    rw [conjTranspose_smul, hskew]; simp [Hm]
  set V : M n := (hH.eigenvectorUnitary : M n)
  set d := hH.eigenvalues
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  have hsp : Hm = V * diagonal (fun j => (d j : ℂ)) * star V := hH.spectral_theorem
  have hP : P = -(Complex.I • Hm) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hne : ∀ j, (1 - Complex.I * d j : ℂ) ≠ 0 := fun j h => by
    have := congrArg Complex.re h; simp at this
  set e : Fin n → ℂ := fun j => (1 + Complex.I * d j) / (1 - Complex.I * d j)
  have hd1 : 1 + P = V * diagonal (fun j => 1 - Complex.I * d j) * star V := by
    rw [hP, hsp, ← sub_eq_add_neg, show diagonal (fun j => 1 - Complex.I * d j) =
      1 - Complex.I • diagonal (fun j => (d j : ℂ)) by ext i j; by_cases h : i = j <;> simp [h, diagonal, one_apply],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV2, Matrix.mul_smul, Matrix.smul_mul]
  have hd2 : 1 - P = V * (diagonal e * diagonal (fun j => 1 - Complex.I * d j)) * star V := by
    rw [diagonal_mul_diagonal, hP, hsp, sub_neg_eq_add, show diagonal (fun j => e j * (1 - Complex.I * d j)) =
      1 + Complex.I • diagonal (fun j => (d j : ℂ)) by
        ext i j; by_cases h : i = j <;> simp [h, diagonal, one_apply, e, div_mul_cancel₀ _ (hne j)],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV2, Matrix.mul_smul, Matrix.smul_mul]
  have huV : u * V = V * diagonal e := by
    have h := hrel
    rw [hd1, hd2] at h
    have h' := congrArg (fun X => X * V * diagonal (fun j => (1 - Complex.I * d j)⁻¹)) h
    simp only [Matrix.mul_assoc, hV1, Matrix.one_mul, diagonal_mul_diagonal] at h'
    simpa [mul_inv_cancel₀ (hne _), mul_inv_cancel_right₀ (hne _), diagonal_one] using h'
  have hu' : u = V * diagonal e * star V := by
    rw [← huV, Matrix.mul_assoc, hV2, Matrix.mul_one]
  have hnorm : ∀ j, ‖e j‖ = 1 := fun j => by
    have : (1 - Complex.I * d j : ℂ) = (starRingEnd ℂ) (1 + Complex.I * d j) := by
      rw [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [norm_div, this, Complex.norm_conj, div_self (by rw [← Complex.norm_conj, ← this]; exact norm_ne_zero_iff.2 (hne j))]
  have he : ∀ j, e j = Complex.exp ((Complex.arg (e j) : ℂ) * Complex.I) := fun j => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (e j), hnorm j]
    simp
  set Dg : M n := diagonal fun j => (Complex.arg (e j) : ℂ) * Complex.I
  have hExp_neg_tsum_add_half_pairing : V⁻¹ = star V := Matrix.inv_eq_left_inv hV1
  have hVu : IsUnit V := (isUnit_iff_isUnit_det V).2 (isUnit_det_of_left_inverse hV1)
  have hDg : Dgᴴ = -Dg := by
    rw [diagonal_conjTranspose, show -Dg = diagonal (fun j => -((Complex.arg (e j) : ℂ) * Complex.I)) from diagonal_neg _]
    congr 1; funext j; simp
  refine ⟨V * Dg * star V, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, hDg, star_eq_conjTranspose, conjTranspose_conjTranspose]
    simp [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  · rw [← hExp_neg_tsum_add_half_pairing, Matrix.exp_conj _ _ hVu, hExp_neg_tsum_add_half_pairing, hu', Matrix.exp_diagonal]
    congr 3; funext j; rw [he j, Pi.coe_exp]; simp only [Function.comp_apply, Complex.exp_eq_exp_ℂ]

theorem phase (k : M n) : ∃ φ : ℝ, (1 + Complex.exp (φ * Complex.I) • k).det ≠ 0 := by
  classical
  let p : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • k.map Polynomial.C).det
  have hev : ∀ c : ℂ, p.eval c = (1 + c • k).det := fun c => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext i j
    by_cases h : i = j <;> simp [h] <;> ring
  have hp : p ≠ 0 := fun h => by have := hev 0; rw [h] at this; simp at this
  have hfin : {c : ℂ | p.IsRoot c}.Finite := Polynomial.finite_setOfPred_isRoot hp
  have hinj : Set.InjOn (fun φ : ℝ => Complex.exp (φ * Complex.I)) (Set.Icc 0 1) := by
    intro a ha b hb h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have him := congrArg Complex.im hm
    simp at him
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith [Real.pi_gt_three, ha.1, ha.2, hb.1, hb.2]
    · simpa using him
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [Real.pi_gt_three, ha.1, ha.2, hb.1, hb.2]
  have hinf := Set.Infinite.image hinj (Set.Icc_infinite (zero_lt_one' ℝ))
  obtain ⟨c, ⟨φ, _, rfl⟩, hc⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨φ, by rw [← hev]; exact hc⟩

theorem exp_scalar (a : ℂ) : NormedSpace.exp (a • (1 : M n)) = Complex.exp a • 1 := by
  have e : ∀ b : ℂ, b • (1 : M n) = diagonal (fun _ => b) := fun b => by
    ext i j; by_cases h : i = j <;> simp [h, one_apply]
  rw [e, e, Matrix.exp_diagonal]
  congr 1; funext i; rw [Pi.coe_exp]; simp [Complex.exp_eq_exp_ℂ]

theorem unitary_exp {k : M n} (hk : kᴴ * k = 1) : ∃ Z₁ Z₂ : M n, Z₁ᴴ = -Z₁ ∧ Z₂ᴴ = -Z₂ ∧
    k = NormedSpace.exp Z₁ * NormedSpace.exp Z₂ := by
  obtain ⟨φ, hφ⟩ := phase k
  set c := Complex.exp (φ * Complex.I)
  have hc : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
  have hu : (c • k)ᴴ * (c • k) = 1 := by
    rw [conjTranspose_smul, smul_mul_smul_comm, hc, hk, one_smul]
  obtain ⟨Z, hZ, he⟩ := cayley hu hφ
  refine ⟨(-(φ : ℂ) * Complex.I) • 1, Z, ?_, hZ, ?_⟩
  · rw [conjTranspose_smul, conjTranspose_one, ← neg_smul]; congr 1; simp
  · rw [he, exp_scalar, smul_mul_smul_comm, Matrix.one_mul, ← Complex.exp_add]
    simp [c]

end UnitaryBaseChange.Sy
end
end
section
open Matrix
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

def hermitianCoordinates (n : ℕ) : M n →ₗ[ℝ] (ιP n → ℝ) where
  toFun Z i := ip (HermitianBasisMatrix₂ i) Z
  map_add' Z Z' := by funext i; exact realTraceInner_add_right _ _ _
  map_smul' c Z := by funext i; exact realTraceInner_smul_right _ _ _
def hermitianCoordinateVector (Z : M n) : ιP n → ℝ := hermitianCoordinates n Z
def hY (y : ιP n → ℝ) : M n := 1 + (2 : ℝ) • ∑ i, y i • HermitianBasisMatrix₂ i
def act (a : M n) (y : ιP n → ℝ) : ιP n → ℝ := hermitianCoordinateVector ((2 : ℝ)⁻¹ • (a * hY y * aᴴ - 1))
def Uset (n : ℕ) : Set (ιP n → ℝ) := {y | (hY y).PosDef}
def coneInversion (y : ιP n → ℝ) : ιP n → ℝ := hermitianCoordinateVector ((2 : ℝ)⁻¹ • ((hY y)⁻¹ - 1))

theorem hermitianCoordinate_apply (Z : M n) (i : ιP n) : hermitianCoordinateVector Z i = ip (HermitianBasisMatrix₂ i) Z := rfl
theorem hermitianCoordinate_add (Z Z' : M n) : hermitianCoordinateVector (Z + Z') = hermitianCoordinateVector Z + hermitianCoordinateVector Z' := map_add (hermitianCoordinates n) Z Z'
theorem hermitianCoordinate_smul (c : ℝ) (Z : M n) : hermitianCoordinateVector (c • Z) = c • hermitianCoordinateVector Z := map_smul (hermitianCoordinates n) c Z
theorem hermitianCoordinate_sum_smul_basis (y : ιP n → ℝ) : hermitianCoordinateVector (∑ i, y i • HermitianBasisMatrix₂ i) = y := by
  funext j; simp only [hermitianCoordinate_apply, realTraceInner_sum_right, realTraceInner_smul_right, ip_Yv_Yv_orthonormal]; simp
theorem hermitian_conjTranspose_hY (y : ιP n → ℝ) : (hY y)ᴴ = hY y := by
  simp [hY, conjTranspose_sum, conjTranspose_smul, hermitian_conjTranspose_Yv]
theorem hY_crd_of_hermitian {W : M n} (hW : Wᴴ = W) : hY (hermitianCoordinateVector ((2 : ℝ)⁻¹ • (W - 1))) = W := by
  have hZ : ((2 : ℝ)⁻¹ • (W - 1))ᴴ = (2 : ℝ)⁻¹ • (W - 1) := by simp [conjTranspose_smul, hW]
  rw [hY]; simp only [hermitianCoordinate_apply]; rw [sum_ip_smul_Yv_of_hermitian hZ, smul_smul]; norm_num
theorem crd_half_hY_sub_one (y : ιP n → ℝ) : hermitianCoordinateVector ((2 : ℝ)⁻¹ • (hY y - 1)) = y := by
  rw [hY, add_sub_cancel_left, smul_smul]; norm_num; exact hermitianCoordinate_sum_smul_basis y
theorem hY_act_eq_mul_mul_conjTranspose (a : M n) (y : ιP n → ℝ) : hY (act a y) = a * hY y * aᴴ :=
  hY_crd_of_hermitian (by simp [Matrix.mul_assoc, hermitian_conjTranspose_hY])
theorem hY_zero_eq_one : hY (0 : ιP n → ℝ) = 1 := by simp [hY]
theorem eq_of_hY_eq {y y' : ιP n → ℝ} (h : hY y = hY y') : y = y' := by rw [← crd_half_hY_sub_one y, h, crd_half_hY_sub_one]

def conjTransposeRealCLM (n : ℕ) : M n →L[ℝ] M n := LinearMap.toContinuousLinearMap
  { toFun := conjTranspose, map_add' := conjTranspose_add, map_smul' := fun c Z => by simp [conjTranspose_smul] }
def coordContinuousLinearMap (n : ℕ) : M n →L[ℝ] (ιP n → ℝ) := LinearMap.toContinuousLinearMap (hermitianCoordinates n)

theorem contDiff_hY : ContDiff ℝ (⊤ : WithTop ℕ∞) (hY (n := n)) := by
  unfold hY; fun_prop

theorem contDiff_hermitianConeAction : ContDiff ℝ (⊤ : WithTop ℕ∞) fun p : M n × (ιP n → ℝ) => act p.1 p.2 := by
  have : (fun p : M n × (ιP n → ℝ) => act p.1 p.2) =
      fun p => coordContinuousLinearMap n ((2 : ℝ)⁻¹ • (p.1 * hY p.2 * conjTransposeRealCLM n p.1 - 1)) := rfl
  rw [this]
  have := contDiff_hY (n := n)
  fun_prop

theorem isUnit_hermitianOfCoordinates {y : ιP n → ℝ} (hy : y ∈ Uset n) : IsUnit (hY y) :=
  (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hy.det_pos.ne'))

theorem contDiffOn_vth : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (coneInversion (n := n)) (Uset n) := by
  intro y hy
  have hu := isUnit_hermitianOfCoordinates hy
  have e : (coneInversion (n := n)) = fun y => coordContinuousLinearMap n ((2 : ℝ)⁻¹ • (Ring.inverse (hY y) - 1)) := by
    funext y; simp only [coneInversion, hermitianCoordinateVector, coordContinuousLinearMap, LinearMap.coe_toContinuousLinearMap', nonsing_inv_eq_ringInverse]
  rw [e]
  have h0 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Ring.inverse (hY y) :=
    hu.unit_spec ▸ contDiffAt_ringInverse (𝕜 := ℝ) (n := (⊤ : WithTop ℕ∞)) hu.unit
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun y => Ring.inverse (hY (n := n) y)) y :=
    h0.comp y contDiff_hY.contDiffAt
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun y => (2 : ℝ)⁻¹ • (Ring.inverse (hY (n := n) y) - 1)) y :=
    (h1.sub contDiffAt_const).const_smul _
  exact ((coordContinuousLinearMap n).contDiff.contDiffAt.comp y h2).contDiffWithinAt

end UnitaryBaseChange.Sy
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem posDef_of (H : M n) (hH : Hᴴ = H) (h : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (H *ᵥ x)).re) :
    H.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have him := IsHermitian.im_star_dotProduct_mulVec_self (A := H) hH x
  exact Complex.lt_def.2 ⟨by simpa using h x hx, by simpa using him.symm⟩

theorem quad_smul (H : M n) (t : ℝ) (x : Fin n → ℂ) :
    (star (t • x) ⬝ᵥ (H *ᵥ (t • x))).re = t ^ 2 * (star x ⬝ᵥ (H *ᵥ x)).re := by
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, star_trivial, smul_smul, Complex.smul_re]; ring

theorem Uset_open : IsOpen (Uset n) := by
  rw [isOpen_iff_mem_nhds]
  intro y0 hy0
  set q : (ιP n → ℝ) × (Fin n → ℂ) → ℝ := fun p => (star p.2 ⬝ᵥ (hY p.1 *ᵥ p.2)).re
  have hq : Continuous q := by
    have := (contDiff_hY (n := n)).continuous
    exact Complex.continuous_re.comp ((continuous_snd.star).dotProduct ((this.comp continuous_fst).matrix_mulVec continuous_snd))
  set S := Metric.sphere (0 : Fin n → ℂ) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hpos : ∀ x ∈ S, ∀ᶠ p in 𝓝 (y0, x), 0 < q p := fun x hx => by
    have hx0 : x ≠ 0 := fun h => by simp [S, h] at hx
    have := (posDef_iff_dotProduct_mulVec.1 hy0).2 hx0
    exact continuousAt_const.eventually_lt hq.continuousAt (Complex.lt_def.1 this).1
  have := hS.eventually_forall_of_forall_eventually (P := fun y x => 0 < q (y, x)) hpos
  filter_upwards [this] with y hy
  apply posDef_of _ (hermitian_conjTranspose_hY y)
  intro x hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hxs : (‖x‖⁻¹ : ℝ) • x ∈ S := by
    simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 := hy _ hxs
  simp only [q, quad_smul] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

end UnitaryBaseChange.Sy
end
end
section
open Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem act_mem' (x : GL (Fin n) ℂ) {y : ιP n → ℝ} (hy : y ∈ Uset n) : act x.val y ∈ Uset n := by
  show (hY (act x.val y)).PosDef
  rw [hY_act_eq_mul_mul_conjTranspose]
  exact PosDef.mul_mul_conjTranspose_same hy (vecMul_injective_iff_isUnit.2 x.isUnit)

theorem act_zero (a : M n) : act a 0 = hermitianCoordinateVector ((2 : ℝ)⁻¹ • (a * aᴴ - 1)) := by
  simp [act, hY_zero_eq_one]

theorem stab' (x : GL (Fin n) ℂ) (h : act x.val 0 = 0) : x ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := by
  have e := hY_act_eq_mul_mul_conjTranspose x.val 0
  rw [h, hY_zero_eq_one, Matrix.mul_one] at e
  exact AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 e.symm)

theorem trans' {y : ιP n → ℝ} (hy : y ∈ Uset n) : ∃ x : GL (Fin n) ℂ, act x.val 0 = y := by
  classical
  have hH : (hY y).IsHermitian := hy.1
  set V : M n := (hH.eigenvectorUnitary : M n)
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  set D : M n := diagonal fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  have hsp : hY y = V * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * star V := hH.spectral_theorem
  have hx : V * D * (V * D)ᴴ = hY y := by
    rw [hsp, conjTranspose_mul, diagonal_conjTranspose, ← star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc, diagonal_mul_diagonal]; congr 2; funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy.eigenvalues_pos i).le]
  have hdet : (V * D).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    refine mul_ne_zero (isUnit_det_of_left_inverse hV1).ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    exact_mod_cast (Real.sqrt_pos.2 (hy.eigenvalues_pos i)).ne'
  refine ⟨((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)).unit, ?_⟩
  rw [IsUnit.unit_spec, act_zero, hx, crd_half_hY_sub_one]

theorem ent_sq_le (N : M n) (a b : Fin n) : ‖N a b‖ ^ 2 ≤ ((N * Nᴴ).trace).re := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  have : ∀ c d, (N c d * star (N c d)).re = ‖N c d‖ ^ 2 := fun c d => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [this]
  exact (Finset.single_le_sum (f := fun d => ‖N a d‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun c => ∑ d, ‖N c d‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))

theorem ent_sq_le' (N : M n) (a b : Fin n) : ‖N a b‖ ^ 2 ≤ ((Nᴴ * N).trace).re := by
  rw [trace_mul_comm]; exact ent_sq_le N a b

theorem continuous_hermitianOfCoordinates : Continuous (hY (n := n)) := by unfold hY; fun_prop

theorem continuous_hermitianCoordinate : Continuous (hermitianCoordinateVector (n := n)) :=
  continuous_pi fun i => Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)

theorem hY_vth_eq_inv {y : ιP n → ℝ} (hy : y ∈ Uset n) : hY (coneInversion y) = (hY y)⁻¹ :=
  hY_crd_of_hermitian (by rw [conjTranspose_nonsing_inv, hermitian_conjTranspose_hY])

theorem proper' {Q : Set (ιP n → ℝ)} (hQU : Q ⊆ Uset n) (hQ : IsCompact Q) :
    IsCompact {x : GL (Fin n) ℂ | act x.val 0 ∈ Q} := by
  have c1 : ContinuousOn (fun y => ((hY y).trace).re) Q :=
    (Complex.continuous_re.comp (continuous_hermitianOfCoordinates.matrix_trace)).continuousOn
  have c2 : ContinuousOn (fun y => ((hY (coneInversion y)).trace).re) Q :=
    (Complex.continuous_re.comp (continuous_hermitianOfCoordinates.matrix_trace)).comp_continuousOn (contDiffOn_vth.continuousOn.mono hQU)
  obtain ⟨C1, hC1⟩ := hQ.bddAbove_image c1
  obtain ⟨C2, hC2⟩ := hQ.bddAbove_image c2
  set r := Real.sqrt (max C1 C2)
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : ℂ) r
  have hcont : Continuous fun x : GL (Fin n) ℂ => act x.val 0 := by
    simp_rw [act_zero]
    exact continuous_hermitianCoordinate.comp (by fun_prop)
  refine ((SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := ℂ)).isCompact_preimage (h.prod h)).of_isClosed_subset
    (hQ.isClosed.preimage hcont) fun x hx => ?_
  have hx' : act x.val 0 ∈ Q := hx
  have hU := hQU hx'
  have e1 : x.val * (x.val)ᴴ = hY (act x.val 0) := by rw [hY_act_eq_mul_mul_conjTranspose, hY_zero_eq_one, Matrix.mul_one]
  have e2 : ((x⁻¹).val)ᴴ * (x⁻¹).val = hY (coneInversion (act x.val 0)) := by
    rw [hY_vth_eq_inv hU, ← e1, Matrix.mul_inv_rev, Matrix.coe_units_inv, conjTranspose_nonsing_inv]
  have B1 : ∀ a b, ‖x.val a b‖ ≤ r := fun a b => Real.le_sqrt_of_sq_le ((ent_sq_le _ a b).trans
    (by rw [e1]; exact (hC1 ⟨_, hx', rfl⟩).trans (le_max_left _ _)))
  have B2 : ∀ a b, ‖(x⁻¹).val a b‖ ≤ r := fun a b => Real.le_sqrt_of_sq_le ((ent_sq_le' _ a b).trans
    (by rw [e2]; exact (hC2 ⟨_, hx', rfl⟩).trans (le_max_right _ _)))
  exact ⟨fun i _ j _ => by simpa using B1 i j, fun i _ j _ => by simpa using B2 i j⟩

end UnitaryBaseChange.Sy
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

def adp (k : GL (Fin n) ℂ) : Matrix (ιP n) (ιP n) ℝ := of fun i j => ip (HermitianBasisMatrix₂ i) (k.val * HermitianBasisMatrix₂ j * (k⁻¹).val)
def adk (k : GL (Fin n) ℂ) : Matrix (ιK n) (ιK n) ℝ := of fun a b => ip (SkewHermitianBasisMatrix a) (k.val * SkewHermitianBasisMatrix b * (k⁻¹).val)
def cc (a : ιK n) : Matrix (ιP n) (ιP n) ℝ := of fun i j => ip (HermitianBasisMatrix₂ i) (SkewHermitianBasisMatrix a * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * SkewHermitianBasisMatrix a)

theorem inv_val_eq_conjTranspose_of_unitary {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : (k⁻¹).val = (k.val)ᴴ := by
  have h := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  rw [← Matrix.one_mul (k⁻¹).val, ← h, Matrix.mul_assoc, k.mul_inv, Matrix.mul_one]

theorem ip_eq_re_trace_of_hermitian {Y : M n} (hY : Yᴴ = Y) (W : M n) : ip Y W = (Y * W).trace.re := by rw [ip, hY]
theorem ip_eq_neg_re_trace_of_skewHermitian {X : M n} (hX : Xᴴ = -X) (W : M n) : ip X W = -(X * W).trace.re := by
  rw [ip, hX, Matrix.neg_mul, trace_neg, Complex.neg_re]

theorem parsevalP {Z W : M n} (hZ : Zᴴ = Z) (hW : Wᴴ = W) : ip Z W = ∑ i, ip (HermitianBasisMatrix₂ i) Z * ip (HermitianBasisMatrix₂ i) W := by
  conv_lhs => rw [← sum_ip_smul_Yv_of_hermitian hW]
  rw [realTraceInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realTraceInner_smul_right, realTraceInner_comm Z, mul_comm]
theorem parsevalK {Z W : M n} (hZ : Zᴴ = -Z) (hW : Wᴴ = -W) : ip Z W = ∑ a, ip (SkewHermitianBasisMatrix a) Z * ip (SkewHermitianBasisMatrix a) W := by
  conv_lhs => rw [← sum_ip_smul_Xv_of_skewHermitian hW]
  rw [realTraceInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realTraceInner_smul_right, realTraceInner_comm Z, mul_comm]

theorem realTraceInner_unitary_conj {k : M n} (hk : kᴴ * k = 1) (Z W : M n) : ip (k * Z * kᴴ) (k * W * kᴴ) = ip Z W := by
  rw [ip, ip]
  have : (k * Z * kᴴ)ᴴ * (k * W * kᴴ) = k * (Zᴴ * W) * kᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul]
  rw [this, trace_mul_cycle, hk, Matrix.one_mul]

theorem conj_herm {k Z : M n} (hZ : Zᴴ = Z) : (k * Z * kᴴ)ᴴ = k * Z * kᴴ := by
  simp [Matrix.mul_assoc, hZ]
theorem conj_skew {k Z : M n} (hZ : Zᴴ = -Z) : (k * Z * kᴴ)ᴴ = -(k * Z * kᴴ) := by
  simp [Matrix.mul_assoc, hZ]

theorem mul_hermitianBasis_eq_adjoint {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (j : ιP n) :
    k.val * HermitianBasisMatrix₂ j = (∑ i, adp k i j • HermitianBasisMatrix₂ i) * k.val := by
  have : ∑ i, adp k i j • HermitianBasisMatrix₂ i = k.val * HermitianBasisMatrix₂ j * (k⁻¹).val := by
    rw [inv_val_eq_conjTranspose_of_unitary hk]; exact sum_ip_smul_Yv_of_hermitian (conj_herm (hermitian_conjTranspose_Yv j)) |>.trans rfl |> fun h => by
      simpa [adp, inv_val_eq_conjTranspose_of_unitary hk] using h
  rw [this, Matrix.mul_assoc, k.inv_mul, Matrix.mul_one]
theorem mul_skewHermitianBasis_eq_adjoint {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (b : ιK n) :
    k.val * SkewHermitianBasisMatrix b = (∑ a, adk k a b • SkewHermitianBasisMatrix a) * k.val := by
  have : ∑ a, adk k a b • SkewHermitianBasisMatrix a = k.val * SkewHermitianBasisMatrix b * (k⁻¹).val := by
    rw [inv_val_eq_conjTranspose_of_unitary hk]; exact sum_ip_smul_Xv_of_skewHermitian (conj_skew (conjTranspose_Xv_eq_neg b)) |>.trans rfl |> fun h => by
      simpa [adk, inv_val_eq_conjTranspose_of_unitary hk] using h
  rw [this, Matrix.mul_assoc, k.inv_mul, Matrix.mul_one]

theorem adjointP_orthogonal {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : (adp k)ᵀ * adp k = 1 := by
  have h := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  ext j l
  rw [mul_apply, one_apply]
  simp only [transpose_apply, adp, of_apply, inv_val_eq_conjTranspose_of_unitary hk]
  rw [← parsevalP (conj_herm (hermitian_conjTranspose_Yv j)) (conj_herm (hermitian_conjTranspose_Yv l)), realTraceInner_unitary_conj h, ip_Yv_Yv_orthonormal]
theorem adjointK_orthogonal {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : (adk k)ᵀ * adk k = 1 := by
  have h := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  ext j l
  rw [mul_apply, one_apply]
  simp only [transpose_apply, adk, of_apply, inv_val_eq_conjTranspose_of_unitary hk]
  rw [← parsevalK (conj_skew (conjTranspose_Xv_eq_neg j)) (conj_skew (conjTranspose_Xv_eq_neg l)), realTraceInner_unitary_conj h, ip_Xv_Xv_orthonormal]

theorem tr_anti (A B C : M n) : (A * (C * B - B * C)).trace = -(B * (C * A - A * C)).trace := by
  simp only [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc]
  rw [trace_mul_cycle A C B, trace_mul_cycle B C A]; ring

theorem cc_anti (a : ιK n) : (cc a)ᵀ = -cc a := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, cc, of_apply, ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv _)]
  rw [tr_anti, Complex.neg_re]

end UnitaryBaseChange.Sy
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem commutator_Xv_Yv_eq_sum (a : ιK n) (j : ιP n) : SkewHermitianBasisMatrix a * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * SkewHermitianBasisMatrix a = ∑ i, cc a i j • HermitianBasisMatrix₂ i := by
  have h : (SkewHermitianBasisMatrix a * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * SkewHermitianBasisMatrix a)ᴴ = SkewHermitianBasisMatrix a * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * SkewHermitianBasisMatrix a := by
    simp [conjTranspose_sub, conjTranspose_mul, hermitian_conjTranspose_Yv, conjTranspose_Xv_eq_neg]; abel
  exact (sum_ip_smul_Yv_of_hermitian h).symm

theorem trace_mul_commutator_eq_neg (X A B : M n) : (A * (X * B - B * X)).trace = -(X * (A * B - B * A)).trace := by
  simp only [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc]
  rw [trace_mul_cycle A X B, trace_mul_cycle B A X, trace_mul_cycle A B X]; ring

theorem commutator_Yv_Yv_eq_sum (i j : ιP n) : HermitianBasisMatrix₂ i * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * HermitianBasisMatrix₂ i = ∑ a, cc a i j • SkewHermitianBasisMatrix a := by
  have h : (HermitianBasisMatrix₂ i * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * HermitianBasisMatrix₂ i)ᴴ = -(HermitianBasisMatrix₂ i * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * HermitianBasisMatrix₂ i) := by
    simp [conjTranspose_sub, conjTranspose_mul, hermitian_conjTranspose_Yv]
  conv_lhs => rw [← sum_ip_smul_Xv_of_skewHermitian h]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [ip_eq_neg_re_trace_of_skewHermitian (conjTranspose_Xv_eq_neg a), cc, of_apply, ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv i), trace_mul_commutator_eq_neg, Complex.neg_re, neg_neg]

theorem span' (Z : M n) : ∃ (y : ιP n → ℝ) (x : ιK n → ℝ), Z = ∑ i, y i • HermitianBasisMatrix₂ i + ∑ a, x a • SkewHermitianBasisMatrix a := by
  have h1 : ((2 : ℝ)⁻¹ • (Z + Zᴴ))ᴴ = (2 : ℝ)⁻¹ • (Z + Zᴴ) := by simp [conjTranspose_smul, add_comm]
  have h2 : ((2 : ℝ)⁻¹ • (Z - Zᴴ))ᴴ = -((2 : ℝ)⁻¹ • (Z - Zᴴ)) := by
    simp [conjTranspose_smul, conjTranspose_sub, smul_sub]
  refine ⟨fun i => ip (HermitianBasisMatrix₂ i) ((2 : ℝ)⁻¹ • (Z + Zᴴ)), fun a => ip (SkewHermitianBasisMatrix a) ((2 : ℝ)⁻¹ • (Z - Zᴴ)), ?_⟩
  rw [sum_ip_smul_Yv_of_hermitian h1, sum_ip_smul_Xv_of_skewHermitian h2]
  module

theorem act_K' {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (y : ιP n → ℝ) : act k.val y = adp k *ᵥ y := by
  have h1 : k.val * (k.val)ᴴ = 1 := mul_eq_one_comm.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)
  have e : (2 : ℝ)⁻¹ • (k.val * hY y * (k.val)ᴴ - 1) = ∑ j, y j • (k.val * HermitianBasisMatrix₂ j * (k.val)ᴴ) := by
    rw [hY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, add_sub_cancel_left, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Matrix.mul_sum, Finset.sum_mul]
    norm_num
  funext i
  rw [act, e, hermitianCoordinate_apply, realTraceInner_sum_right, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realTraceInner_smul_right, adp, of_apply, inv_val_eq_conjTranspose_of_unitary hk, mul_comm]

def cartanInvolutionGL (x : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨((x⁻¹).val)ᴴ, (x.val)ᴴ, by rw [← conjTranspose_mul, x.mul_inv, conjTranspose_one],
    by rw [← conjTranspose_mul, x.inv_mul, conjTranspose_one]⟩
theorem cTu_val (x : GL (Fin n) ℂ) : (cartanInvolutionGL x).val = ((x⁻¹).val)ᴴ := rfl
theorem cTu_inv_val (x : GL (Fin n) ℂ) : ((cartanInvolutionGL x)⁻¹).val = (x.val)ᴴ := rfl
theorem cTu_cTu (x : GL (Fin n) ℂ) : cartanInvolutionGL (cartanInvolutionGL x) = x := Units.ext (by rw [cTu_val, cTu_inv_val, conjTranspose_conjTranspose])
theorem cTu_mul (x y : GL (Fin n) ℂ) : cartanInvolutionGL (x * y) = cartanInvolutionGL x * cartanInvolutionGL y :=
  Units.ext (by rw [Units.val_mul, cTu_val, cTu_val, cTu_val, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul])
def thetaE (n : ℕ) : GL (Fin n) ℂ ≃* GL (Fin n) ℂ where
  toFun := cartanInvolutionGL
  invFun := cartanInvolutionGL
  left_inv := cTu_cTu
  right_inv := cTu_cTu
  map_mul' := cTu_mul
theorem cTu_cont : Continuous (cartanInvolutionGL (n := n)) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_conjTranspose, Units.continuous_val.matrix_conjTranspose⟩
theorem cTu_K {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : cartanInvolutionGL k = k :=
  Units.ext (by rw [cTu_val, inv_val_eq_conjTranspose_of_unitary hk, conjTranspose_conjTranspose])
theorem cTu_exp {Y : M n} (hY : Yᴴ = Y) (t : ℝ) : cartanInvolutionGL (AutomorphicRepresentationsGL.matrixExpGL Y t) = AutomorphicRepresentationsGL.matrixExpGL Y (-1 * t) := by
  have e : (AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹ = AutomorphicRepresentationsGL.matrixExpGL Y (-t) :=
    inv_eq_of_mul_eq_one_left (by rw [← AutomorphicRepresentationsGL.Loc.expG_add, neg_add_cancel, AutomorphicRepresentationsGL.Loc.expG_zero])
  refine Units.ext ?_
  rw [cTu_val, e, AutomorphicRepresentationsGL.Loc.expG_val, AutomorphicRepresentationsGL.Loc.expG_val, ← Matrix.exp_conjTranspose, conjTranspose_smul, hY]
  simp
theorem vth_act_zero_eq_act_cartanInvolution (x : GL (Fin n) ℂ) : coneInversion (act x.val 0) = act (cartanInvolutionGL x).val 0 := by
  have e1 : x.val * (x.val)ᴴ = hY (act x.val 0) := by rw [hY_act_eq_mul_mul_conjTranspose, hY_zero_eq_one, Matrix.mul_one]
  rw [coneInversion, ← e1, act_zero, cTu_val, conjTranspose_conjTranspose, Matrix.mul_inv_rev, Matrix.coe_units_inv,
    conjTranspose_nonsing_inv]

theorem unitary_eq_exp_mul_exp_skewHermitian {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : ∃ Z₁ Z₂ : M n, Z₁ᴴ = -Z₁ ∧ Z₂ᴴ = -Z₂ ∧
    k = AutomorphicRepresentationsGL.matrixExpGL Z₁ 1 * AutomorphicRepresentationsGL.matrixExpGL Z₂ 1 := by
  obtain ⟨Z₁, Z₂, h1, h2, e⟩ := unitary_exp (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)
  exact ⟨Z₁, Z₂, h1, h2, Units.ext (by simp [AutomorphicRepresentationsGL.Loc.expG_val, e])⟩

theorem exp_skewHermitian_mem_unitary {Z : M n} (hZ : Zᴴ = -Z) (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL Z t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := LocalHarmonicAnalysis.Lr.P.sk_K hZ t

end UnitaryBaseChange.Sy
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem exp_nhds : Filter.map NormedSpace.exp (𝓝 (0 : M n)) = 𝓝 1 := by
  have := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M n)).map_nhds_eq_of_surj
    (by rw [ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id, LinearMap.range_id])
  rwa [NormedSpace.exp_zero] at this

theorem loc' {V : Set (M n)} (hV : V ∈ 𝓝 0) : {x : GL (Fin n) ℂ | ∃ Z ∈ V, x = AutomorphicRepresentationsGL.matrixExpGL Z 1} ∈ 𝓝 1 := by
  have h1 : NormedSpace.exp '' V ∈ 𝓝 (1 : M n) := exp_nhds (n := n) ▸ Filter.image_mem_map hV
  have h2 : (fun x : GL (Fin n) ℂ => x.val) ⁻¹' (NormedSpace.exp '' V) ∈ 𝓝 1 :=
    Units.continuous_val.continuousAt.preimage_mem_nhds (by simpa using h1)
  refine Filter.mem_of_superset h2 fun x hx => ?_
  obtain ⟨Z, hZ, e⟩ := hx
  exact ⟨Z, hZ, Units.ext (by simp [AutomorphicRepresentationsGL.Loc.expG_val, ← e])⟩

theorem coordContinuousLinearMap_apply (Z : M n) : coordContinuousLinearMap n Z = hermitianCoordinateVector Z := rfl
theorem conjTransposeRealCLM_apply (Z : M n) : conjTransposeRealCLM n Z = Zᴴ := rfl

theorem act_Y' (i : ιP n) : HasDerivAt (fun t => act (AutomorphicRepresentationsGL.matrixExpGL (HermitianBasisMatrix₂ i) t).val 0) (Pi.single i 1) 0 := by
  have hd := (coordContinuousLinearMap n).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((((hasDerivAt_exp_smul_const (𝕂 := ℝ) (HermitianBasisMatrix₂ i) (0 : ℝ)).mul
      ((conjTransposeRealCLM n).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const (𝕂 := ℝ) (HermitianBasisMatrix₂ i) (0 : ℝ)))).sub_const
        1).const_smul (2 : ℝ)⁻¹)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · funext j
    simp only [Function.comp_apply, coordContinuousLinearMap_apply, conjTransposeRealCLM_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one, hermitian_conjTranspose_Yv]
    show hermitianCoordinateVector ((2 : ℝ)⁻¹ • (HermitianBasisMatrix₂ i + (HermitianBasisMatrix₂ i)ᴴ)) j = _
    rw [hermitian_conjTranspose_Yv, ← two_smul ℝ (HermitianBasisMatrix₂ i), smul_smul]; norm_num
    rw [hermitianCoordinate_apply, ip_Yv_Yv_orthonormal, Pi.single_apply]
  · simp only [Function.comp_apply, act_zero, AutomorphicRepresentationsGL.Loc.expG_val, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [coordContinuousLinearMap_apply, conjTransposeRealCLM_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    rfl

end UnitaryBaseChange.Sy
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
open Sy

def complexGLSymmetricSpace (n : ℕ) : Sym (GL (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) (Sy.ιP n) (Sy.ιK n) where
  r := Units.coeHom _
  emb := Units.isOpenEmbedding_val.isEmbedding
  g := ⊤
  ex X t := AutomorphicRepresentationsGL.matrixExpGL X.1 t
  r_ex X t := by
    show (AutomorphicRepresentationsGL.matrixExpGL X.1 t).val = _
    rw [AutomorphicRepresentationsGL.Loc.expG_val, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  ad _ _ _ := Submodule.mem_top
  K := AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)
  cpt := AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact
  Y i := ⟨HermitianBasisMatrix₂ i, Submodule.mem_top⟩
  X a := ⟨SkewHermitianBasisMatrix a, Submodule.mem_top⟩
  span Z _ := span' Z
  adp := adp
  adk := adk
  adjointNoncompactEq _ hk j := mul_hermitianBasis_eq_adjoint hk j
  adjointCompactEq _ hk b := mul_skewHermitianBasis_eq_adjoint hk b
  adjointP_orthogonal _ hk := adjointP_orthogonal hk
  adjointK_orthogonal _ hk := adjointK_orthogonal hk
  exK a t := exp_skewHermitian_mem_unitary (conjTranspose_Xv_eq_neg a) t
  c := cc
  c_anti := cc_anti
  brXY := commutator_Xv_Yv_eq_sum
  brYY := commutator_Yv_Yv_eq_sum
  genK k hk := by
    obtain ⟨Z₁, Z₂, h1, h2, e⟩ := unitary_eq_exp_mul_exp_skewHermitian hk
    rw [e]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨⟨Z₁, Submodule.mem_top⟩, 1, fun a => ip (SkewHermitianBasisMatrix a) Z₁, (sum_ip_smul_Xv_of_skewHermitian h1).symm, rfl⟩)
      (Subgroup.subset_closure ⟨⟨Z₂, Submodule.mem_top⟩, 1, fun a => ip (SkewHermitianBasisMatrix a) Z₂, (sum_ip_smul_Xv_of_skewHermitian h2).symm, rfl⟩)
  genG x := by
    refine LocalHarmonicAnalysis.NumberFieldFlath.gl_gen (𝕜 := ℂ)
      (P := fun g => g ∈ Subgroup.closure {g | ∃ (Z : (⊤ : Submodule ℝ (M n))) (t : ℝ), g = AutomorphicRepresentationsGL.matrixExpGL Z.1 t})
      (fun k hk => ?_)
      (fun X => Subgroup.subset_closure ⟨⟨X, Submodule.mem_top⟩, 1, rfl⟩) (fun _ _ => Subgroup.mul_mem _) x
    obtain ⟨Z₁, Z₂, _, _, e⟩ := unitary_eq_exp_mul_exp_skewHermitian hk
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨⟨Z₁, Submodule.mem_top⟩, 1, rfl⟩)
      (Subgroup.subset_closure ⟨⟨Z₂, Submodule.mem_top⟩, 1, rfl⟩)
  loc V hV := by
    have hV' : {Z : M n | (⟨Z, Submodule.mem_top⟩ : (⊤ : Submodule ℝ (M n))) ∈ V} ∈ 𝓝 (0 : M n) :=
      (continuous_id.subtype_mk fun Z => Submodule.mem_top).continuousAt.preimage_mem_nhds hV
    exact Filter.mem_of_superset (loc' hV') fun x ⟨Z, hZ, e⟩ => ⟨_, hZ, e⟩
  U := Uset n
  U_open := Uset_open
  U_zero := by show (hY 0).PosDef; rw [hY_zero_eq_one]; exact PosDef.one
  act := Sy.act
  actionSmooth _ _ _ := contDiff_hermitianConeAction.contDiffAt
  act_mem x _ hy := act_mem' x hy
  act_one y _ := by
    show Sy.act 1 y = y
    rw [Sy.act, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, crd_half_hY_sub_one]
  act_mul x x' y _ := by
    show Sy.act (x * x').val y = Sy.act x.val (Sy.act x'.val y)
    rw [Sy.act, Sy.act, hY_act_eq_mul_mul_conjTranspose, Units.val_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  act_K k hk y _ := act_K' hk y
  act_Y i := act_Y' i
  stab x h := stab' x h
  trans _ hy := trans' hy
  proper _ hQ hc := proper' hQ hc
  θ := thetaE n
  θ_cont := cTu_cont
  θθ := cTu_cTu
  θK _ hk := cTu_K hk
  s := -1
  hs := Or.inr rfl
  θY i t := cTu_exp (hermitian_conjTranspose_Yv i) t
  ϑ := coneInversion
  contDiffOn_theta := contDiffOn_vth.of_le le_top
  ϑ_act x := vth_act_zero_eq_act_cartanInvolution x

end UnitaryBaseChange
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem root_iff (A : M n) (z : ℂ) : z ∈ A.charpoly.roots ↔ (scalar (Fin n) z - A).det = 0 := by
  rw [mem_roots (A.charpoly_monic.ne_zero), IsRoot, eval_charpoly]

theorem card_roots (A : M n) : A.charpoly.roots.card = n := by
  rw [(splits_iff_card_roots).1 (IsAlgClosed.splits _), charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem sq_facts {k : M n} (hs : (k * k).charpoly.Separable) :
    Set.InjOn (fun z : ℂ => z * z) (k.charpoly.roots.toFinset : Set ℂ) ∧ k.charpoly.roots.Nodup := by
  classical
  set R := k.charpoly.roots
  set S := (k * k).charpoly.roots
  have hS : S.toFinset.card = n := by rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), card_roots]
  have hsub : S.toFinset ⊆ R.toFinset.image (fun z => z * z) := by
    intro μ hμ
    rw [Multiset.mem_toFinset, root_iff] at hμ
    obtain ⟨ν, rfl⟩ := IsAlgClosed.exists_eq_mul_self μ
    have e : scalar (Fin n) (ν * ν) - k * k = (scalar (Fin n) ν - k) * (scalar (Fin n) ν + k) := by
      have hc : scalar (Fin n) ν * k = k * scalar (Fin n) ν := (scalar_commute ν (fun r => Commute.all ν r) k).eq
      rw [map_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hc]; abel
    rw [e, det_mul] at hμ
    rcases mul_eq_zero.1 hμ with h | h
    · exact Finset.mem_image.2 ⟨ν, by rw [Multiset.mem_toFinset, root_iff]; exact h, rfl⟩
    · refine Finset.mem_image.2 ⟨-ν, ?_, by ring⟩
      rw [Multiset.mem_toFinset, root_iff, show scalar (Fin n) (-ν) - k = -(scalar (Fin n) ν + k) by simp; abel,
        det_neg, h, mul_zero]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := R.toFinset) (f := fun z : ℂ => z * z)
  have h3 := Multiset.toFinset_card_le R
  rw [card_roots] at h3
  refine ⟨Finset.card_image_iff.1 (by omega), Multiset.toFinset_card_eq_card_iff_nodup.1 (by rw [card_roots]; omega)⟩

theorem vanish {k : M n} (hs : (k * k).charpoly.Separable) (q : ℂ[X])
    (hq : ∀ z ∈ k.charpoly.roots, q.eval z = 0) : aeval k q = 0 := by
  classical
  by_cases h0 : q = 0
  · simp [h0]
  have hle : k.charpoly.roots ≤ q.roots :=
    (Multiset.le_iff_subset (sq_facts hs).2).2 fun z hz => (mem_roots h0).2 (hq z hz)
  have hd : k.charpoly ∣ q := by
    rw [(IsAlgClosed.splits k.charpoly).eq_prod_roots_of_monic k.charpoly_monic]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans (prod_multiset_X_sub_C_dvd q)
  obtain ⟨r, rfl⟩ := hd
  rw [map_mul, aeval_self_charpoly, zero_mul]

theorem poly_of {k : M n} (hs : (k * k).charpoly.Separable) (h : ℂ → ℂ) :
    ∃ p : ℂ[X], ∀ z ∈ k.charpoly.roots, (p.comp (X * X)).eval z = h z := by
  classical
  set s := k.charpoly.roots.toFinset
  have hinj : Set.InjOn (fun z : ℂ => z * z) (s : Set ℂ) := (sq_facts hs).1
  refine ⟨Lagrange.interpolate s (fun z : ℂ => z * z) h, fun z hz => ?_⟩
  have hz' : z ∈ s := Multiset.mem_toFinset.2 hz
  have := Lagrange.eval_interpolate_at_node (s := s) (v := fun z : ℂ => z * z) h hinj hz'
  rw [eval_comp, eval_mul, eval_X]; exact this

theorem k_poly {k : M n} (hs : (k * k).charpoly.Separable) : ∃ p : ℂ[X], aeval (k * k) p = k := by
  obtain ⟨p, hp⟩ := poly_of hs id
  refine ⟨p, ?_⟩
  have := vanish hs (X - p.comp (X * X)) fun z hz => by rw [eval_sub, eval_X, hp z hz]; simp
  rw [map_sub, aeval_X, aeval_comp, map_mul, aeval_X, sub_eq_zero] at this
  exact this.symm

theorem exists_aeval_sq_eq_inv_of_separable {k : M n} (hk : IsUnit k.det) (hs : (k * k).charpoly.Separable) :
    ∃ p : ℂ[X], aeval (k * k) p = k⁻¹ := by
  have hz : ∀ z ∈ k.charpoly.roots, z ≠ 0 := fun z hz h0 => by
    rw [root_iff, h0, map_zero, zero_sub, det_neg] at hz
    exact hk.ne_zero (by simpa using hz)
  obtain ⟨p, hp⟩ := poly_of hs (fun z => z⁻¹)
  refine ⟨p, ?_⟩
  have := vanish hs (1 - X * p.comp (X * X)) fun z hz' => by
    rw [eval_sub, eval_one, eval_mul, eval_X, hp z hz', mul_inv_cancel₀ (hz z hz'), sub_self]
  rw [map_sub, map_one, map_mul, aeval_X, aeval_comp, map_mul, aeval_X, sub_eq_zero] at this
  exact (Matrix.inv_eq_right_inv this.symm).symm

theorem comm_aeval {m B : M n} (hB : B * m = m * B) (p : ℂ[X]) : B * aeval m p = aeval m p * B := by
  have hc : Commute B m := hB
  rw [aeval_eq_sum_range]
  exact (Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _).eq

theorem comm_of {k B : M n} (hs : (k * k).charpoly.Separable) (hB : B * (k * k) = (k * k) * B) :
    B * k = k * B := by
  obtain ⟨p, hp⟩ := k_poly hs
  rw [← hp]; exact comm_aeval hB p

end UnitaryBaseChange.Sy
end
end
section
open Matrix Polynomial
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem conj_aeval (u : GL (Fin n) ℂ) (a : M n) (p : ℂ[X]) :
    aeval ((u⁻¹).val * a * u.val) p = (u⁻¹).val * aeval a p * u.val := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (u⁻¹).val * a * u.val = (u⁻¹).val * a * (u⁻¹)⁻¹.val by rw [inv_inv], Units.conj_pow, inv_inv,
    Matrix.mul_smul, Matrix.smul_mul]

theorem nd' {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (hs : (k.val * k.val).charpoly.Separable) :
    (1 - (-1 : ℝ) • adp k).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have h1 : act k.val y = -y := by
    rw [act_K' hk]
    have : (1 - (-1 : ℝ) • adp k) *ᵥ y = y + adp k *ᵥ y := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, neg_one_smul, sub_neg_eq_add]
    rw [this] at hy; exact eq_neg_of_add_eq_zero_right hy
  set Z : M n := ∑ j, y j • HermitianBasisMatrix₂ j
  have hkk : k.val * (k.val)ᴴ = 1 := mul_eq_one_comm.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)
  have h2 : k.val * Z * (k.val)ᴴ = -Z := by
    have e := hY_act_eq_mul_mul_conjTranspose k.val y
    rw [h1] at e
    have e1 : hY (-y) = 1 - (2 : ℝ) • Z := by
      simp only [hY, Z, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_eq_add_neg]
    have e2 : k.val * hY y * (k.val)ᴴ = 1 + (2 : ℝ) • (k.val * Z * (k.val)ᴴ) := by
      rw [hY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hkk, Matrix.mul_smul, Matrix.smul_mul]
    have h := e1.symm.trans (e.trans e2)
    have h' : (2 : ℝ) • (k.val * Z * (k.val)ᴴ) = (2 : ℝ) • (-Z) := by
      rw [smul_neg]; exact add_left_cancel (h.symm.trans (sub_eq_add_neg _ _))
    exact smul_right_injective (M n) (two_ne_zero' ℝ) h'
  have h3 : k.val * Z = -(Z * k.val) := by
    have := congrArg (· * k.val) h2
    simpa only [Matrix.mul_assoc, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk, Matrix.mul_one, Matrix.neg_mul] using this
  have h4 : Z * (k.val * k.val) = (k.val * k.val) * Z := by
    symm
    rw [Matrix.mul_assoc, h3, Matrix.mul_neg, ← Matrix.mul_assoc, h3, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h5 := comm_of hs h4
  have h6 : k.val * Z = 0 := by
    have : k.val * Z = -(k.val * Z) := h3.trans (by rw [h5])
    have h7 : (2 : ℝ) • (k.val * Z) = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h7).resolve_left two_ne_zero
  have h8 : Z = 0 := by
    have := congrArg ((k.val)ᴴ * ·) h6
    simpa only [← Matrix.mul_assoc, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk, Matrix.one_mul, Matrix.mul_zero] using this
  exact hy0 (by rw [← hermitianCoordinate_sum_smul_basis y]; show hermitianCoordinateVector Z = 0; rw [h8]; exact map_zero (hermitianCoordinates n))

end UnitaryBaseChange.Sy
end
end
section
open Matrix Polynomial
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem cTu_inv (x : GL (Fin n) ℂ) : cartanInvolutionGL x⁻¹ = (cartanInvolutionGL x)⁻¹ := map_inv (thetaE n) x

theorem uniq' {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (hs : (k.val * k.val).charpoly.Separable)
    (x : GL (Fin n) ℂ) (hx : (cartanInvolutionGL x)⁻¹ * k * x ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : x ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := by
  have e := cTu_K hx
  rw [cTu_mul, cTu_mul, cTu_inv, cTu_cTu, cTu_K hk] at e
  set p := x * (cartanInvolutionGL x)⁻¹
  have hp1 : p * k = k * p⁻¹ := by
    have h := congrArg (fun g => x * g * x⁻¹) e
    calc p * k = x * ((cartanInvolutionGL x)⁻¹ * k * x) * x⁻¹ := by simp only [p]; group
      _ = x * (x⁻¹ * k * cartanInvolutionGL x) * x⁻¹ := h.symm
      _ = k * p⁻¹ := by simp only [p]; group
  have hp2 : p⁻¹ * k = k * p := by
    have h := congrArg (fun g => (k⁻¹ * g)⁻¹) hp1
    calc p⁻¹ * k = k * (k⁻¹ * (p * k))⁻¹ := by group
      _ = k * (k⁻¹ * (k * p⁻¹))⁻¹ := by rw [h]
      _ = k * p := by group
  have hpm : p * (k * k) = (k * k) * p := by
    rw [← mul_assoc, hp1, mul_assoc, hp2, ← mul_assoc]
  have hc := comm_of hs (by simpa using congrArg Units.val hpm)
  have hpp : p * p = 1 := by
    have : k * p = k * p⁻¹ := by rw [← hp1]; exact Units.ext (by simpa using hc.symm)
    have h := mul_left_cancel this
    calc p * p = p * p⁻¹ := congrArg (p * ·) h
      _ = 1 := mul_inv_cancel p
  have hP : x.val * (x.val)ᴴ = 1 := by
    have hval : p.val = x.val * (x.val)ᴴ := by rw [Units.val_mul, cTu_inv_val]
    have hsq : p.val * p.val = 1 := by rw [← Units.val_mul, hpp, Units.val_one]
    have hpos : (p.val + 1).PosDef := by
      rw [hval, add_comm]; exact PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)
    have hu := hpos.isUnit
    have : (p.val - 1) * (p.val + 1) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, hsq]; abel
    have h0 : p.val - 1 = 0 := by
      have := congrArg (· * (p.val + 1)⁻¹) this
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu)] using this
    rw [← hval]; exact sub_eq_zero.1 h0
  exact AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 hP)

end UnitaryBaseChange.Sy
end
end
section
open Matrix Polynomial
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem prop' {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (hs : (k.val * k.val).charpoly.Separable)
    {Q : Set (GL (Fin n) ℂ)} (hQ : IsCompact Q) : IsCompact {x | (cartanInvolutionGL x)⁻¹ * k * x ∈ Q} := by
  obtain ⟨p1, hp1⟩ := exists_aeval_sq_eq_inv_of_separable ((isUnit_iff_isUnit_det _).1 k.isUnit) hs
  obtain ⟨q1, hq1⟩ := k_poly hs
  have hw : ∀ x, cartanInvolutionGL ((cartanInvolutionGL x)⁻¹ * k * x) * ((cartanInvolutionGL x)⁻¹ * k * x) = x⁻¹ * (k * k) * x := fun x => by
    rw [cTu_mul, cTu_mul, cTu_inv, cTu_cTu, cTu_K hk]; group
  have hv : ∀ x : GL (Fin n) ℂ, (x⁻¹ * (k * k) * x).val = (x⁻¹).val * (k.val * k.val) * x.val := fun x => by
    simp only [Units.val_mul]
  have ca : ∀ p : ℂ[X], Continuous fun q : GL (Fin n) ℂ => aeval (cartanInvolutionGL q * q).val p := fun p =>
    (Polynomial.continuous_aeval p).comp (Units.continuous_val.comp (cTu_cont.mul continuous_id))
  set f1 : GL (Fin n) ℂ → ℝ := fun q => (q.val * aeval (cartanInvolutionGL q * q).val p1).trace.re
  set f2 : GL (Fin n) ℂ → ℝ := fun q => (aeval (cartanInvolutionGL q * q).val q1 * (q⁻¹).val).trace.re
  have c1 : Continuous f1 := Complex.continuous_re.comp ((Units.continuous_val.matrix_mul (ca p1)).matrix_trace)
  have c2 : Continuous f2 :=
    Complex.continuous_re.comp (((ca q1).matrix_mul (Units.continuous_val.comp continuous_inv)).matrix_trace)
  obtain ⟨C1, hC1⟩ := hQ.bddAbove_image c1.continuousOn
  obtain ⟨C2, hC2⟩ := hQ.bddAbove_image c2.continuousOn
  set r := Real.sqrt (max C1 C2)
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : ℂ) r
  have hcont : Continuous fun x : GL (Fin n) ℂ => (cartanInvolutionGL x)⁻¹ * k * x :=
    ((cTu_cont.inv).mul continuous_const).mul continuous_id
  refine ((SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := ℂ)).isCompact_preimage (h.prod h)).of_isClosed_subset
    (hQ.isClosed.preimage hcont) fun x hx => ?_
  set δ := (cartanInvolutionGL x)⁻¹ * k * x with hδ_def
  have hδ : δ ∈ Q := hx
  have e1 : f1 δ = ((x.val)ᴴ * x.val).trace.re := by
    have g1 : δ * (x⁻¹ * k⁻¹ * x) = (cartanInvolutionGL x)⁻¹ * x := by rw [hδ_def]; group
    have : δ.val * aeval (cartanInvolutionGL δ * δ).val p1 = (x.val)ᴴ * x.val := by
      have sA : aeval (cartanInvolutionGL δ * δ).val p1 = (x⁻¹ * k⁻¹ * x).val := by
        rw [hw, hv, conj_aeval, hp1, ← Matrix.coe_units_inv]; simp only [Units.val_mul]
      rw [sA, ← Units.val_mul, g1, Units.val_mul, cTu_inv_val]
    simp only [f1, this]
  have e2 : f2 δ = ((x⁻¹).val * ((x⁻¹).val)ᴴ).trace.re := by
    have g2 : (x⁻¹ * k * x) * δ⁻¹ = x⁻¹ * cartanInvolutionGL x := by rw [hδ_def]; group
    have : aeval (cartanInvolutionGL δ * δ).val q1 * (δ⁻¹).val = (x⁻¹).val * ((x⁻¹).val)ᴴ := by
      have sA : aeval (cartanInvolutionGL δ * δ).val q1 = (x⁻¹ * k * x).val := by
        rw [hw, hv, conj_aeval, hq1]; simp only [Units.val_mul]
      rw [sA, ← Units.val_mul, g2, Units.val_mul, cTu_val]
    simp only [f2, this]
  have B1 : ∀ a b, ‖x.val a b‖ ≤ r := fun a b => Real.le_sqrt_of_sq_le ((ent_sq_le' _ a b).trans
    (by rw [← e1]; exact (hC1 ⟨_, hδ, rfl⟩).trans (le_max_left _ _)))
  have B2 : ∀ a b, ‖(x⁻¹).val a b‖ ≤ r := fun a b => Real.le_sqrt_of_sq_le ((ent_sq_le _ a b).trans
    (by rw [← e2]; exact (hC2 ⟨_, hδ, rfl⟩).trans (le_max_right _ _)))
  exact ⟨fun i _ j _ => by simpa using B1 i j, fun i _ j _ => by simpa using B2 i j⟩

end UnitaryBaseChange.Sy

namespace UnitaryBaseChange
theorem complexGLSymmetricSpace_elliptic_of_separable {n : ℕ} (k : GL (Fin n) ℂ) (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n))
    (hs : (k.val * k.val).charpoly.Separable) : (complexGLSymmetricSpace n).Ell k where
  mem := hk
  nd := Sy.nd' hk hs
  uniq x hx := Sy.uniq' hk hs x hx
  prop _ hQ := Sy.prop' hk hs hQ
end UnitaryBaseChange
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sy
variable {n : ℕ}

theorem pow_mulVec {k : M n} {v : Fin n → ℂ} {z : ℂ} (h : k *ᵥ v = z • v) (m : ℕ) : (k ^ m) *ᵥ v = z ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem aeval_mulVec {k : M n} {v : Fin n → ℂ} {z : ℂ} (h : k *ᵥ v = z • v) (p : ℂ[X]) :
    (aeval k p) *ᵥ v = p.eval z • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial m a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, pow_mulVec h,
      eval_monomial, smul_smul]

theorem comm_poly {k B : M n} (hs : k.charpoly.Separable) (hB : B * k = k * B) : ∃ p : ℂ[X], aeval k p = B := by
  classical
  set R := k.charpoly.roots.toFinset with hRdef
  have hR : R.card = n := by rw [hRdef, Multiset.toFinset_card_of_nodup (nodup_roots hs), card_roots]
  have ev : ∀ z : R, ∃ v : Fin n → ℂ, v ≠ 0 ∧ k *ᵥ v = z.1 • v := by
    intro z
    have := (root_iff k z.1).1 (Multiset.mem_toFinset.1 z.2)
    obtain ⟨v, h0, hv⟩ := exists_mulVec_eq_zero_iff.2 this
    refine ⟨v, h0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hv; rw [← hv]
    ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  choose v hv0 hv using ev
  have li : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' k) (fun z : R => z.1) Subtype.val_injective v
      fun z => ⟨Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply] using hv z), hv0 z⟩
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [hR])
  let b := Module.Basis.mk li sp.ge
  have hb : ∀ z, b z = v z := fun z => Module.Basis.mk_apply li sp.ge z
  have e1 : ∀ (u : R) w, b.repr (k *ᵥ w) u = u.1 * b.repr w u := by
    intro u w
    have : (b.coord u) ∘ₗ (Matrix.toLin' k) = u.1 • b.coord u := b.ext fun t => by
      have h0 : k *ᵥ b t = t.1 • b t := by rw [hb, hv]
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, h0, LinearMap.smul_apply, map_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · simp
    simpa [Matrix.toLin'_apply, Module.Basis.coord_apply] using congrArg (· w) this
  have key : ∀ z, ∃ c : ℂ, B *ᵥ v z = c • v z := by
    intro z
    have hw : k *ᵥ (B *ᵥ v z) = z.1 • (B *ᵥ v z) := by
      rw [mulVec_mulVec, ← hB, ← mulVec_mulVec, hv, mulVec_smul]
    refine ⟨b.repr (B *ᵥ v z) z, ?_⟩
    conv_lhs => rw [← b.sum_repr (B *ᵥ v z)]
    rw [Finset.sum_eq_single z, hb]
    · intro u _ hu
      have h2 := e1 u (B *ᵥ v z)
      rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
      have h3 : (z.1 - u.1) * b.repr (B *ᵥ v z) u = 0 := by rw [sub_mul, h2, sub_self]
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd (Subtype.ext (sub_eq_zero.1 h)).symm hu
      · rw [h, zero_smul]
    · simp
  choose c hc using key
  let p : ℂ[X] := Lagrange.interpolate R id (fun x => if h : x ∈ R then c ⟨x, h⟩ else 0)
  have hp : ∀ z : R, p.eval z.1 = c z := fun z => by
    have := Lagrange.eval_interpolate_at_node (s := R) (v := id) (fun x => if h : x ∈ R then c ⟨x, h⟩ else 0)
      (Function.injective_id.injOn) z.2
    exact this.trans (dif_pos z.2)
  refine ⟨p, Matrix.toLin'.injective (b.ext fun z => ?_)⟩
  rw [hb, Matrix.toLin'_apply, Matrix.toLin'_apply, aeval_mulVec (hv z), hp, hc]

end UnitaryBaseChange.Sy
end
end
