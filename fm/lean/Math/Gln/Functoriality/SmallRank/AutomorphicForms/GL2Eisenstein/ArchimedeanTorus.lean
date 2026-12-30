import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.Functoriality.SmallRank.LieTheory.CommutingSL2.CochainAlgebra
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.FockSpaceCalculus
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoArchimedeanDatum
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E)
  (C : Cusps u.S u.Γ (KfTwo E) 1)

def aG (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : GiTwo E := fun i => dgU ℂ (z i)
theorem adelicTorus_arch_eq (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : aH E ((1, z), 1) = (aG z, 1) :=
  Prod.ext rfl (by simp [aH])
theorem archTorus_mul (z z' : AutomorphicRepresentationsGL.CP E → ℂˣ) : aG (z * z') = aG z * aG z' := by
  funext i; exact map_mul (dgU ℂ) _ _
theorem archTorus_inv (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : aG z⁻¹ = (aG z)⁻¹ := by
  funext i; exact map_inv (dgU ℂ) _
theorem val_diagUnit_complex (s : ℂˣ) : (dgU ℂ s).val = Matrix.diagonal ![s.val, 1] := rfl
theorem r_archTorus_eq_diagonal (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (i) : u.S.r (aG z) i = Matrix.diagonal ![(z i).val, 1] := by
  rw [u.r]; rfl

theorem commutator_diag_upperTriangular_mem_unipotent_complex (s : ℂˣ) (q : GL (Fin 2) ℂ) (h : q.val 1 0 = 0) : dgU ℂ s * q * (dgU ℂ s)⁻¹ * q⁻¹ ∈ UnitriangularSubgroup₂ ℂ := by
  have hi : (dgU ℂ s)⁻¹ = dgU ℂ s⁻¹ := (map_inv (dgU ℂ) s).symm
  have e1 := congrFun (congrFun q.mul_inv 1 ) 0
  have e2 := congrFun (congrFun q.mul_inv 1 ) 1
  have e3 := congrFun (congrFun q.mul_inv 0 ) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, Matrix.one_apply_eq] at e1 e2 e3
  have e1' : q.val 1 1 * (q⁻¹).val 1 0 = 0 := by simpa using e1
  have hQ : q.val 1 1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at e2; exact zero_ne_one e2
  have hR : (q⁻¹).val 1 0 = 0 := (mul_eq_zero.1 e1').resolve_left hQ
  rw [hR, mul_zero, add_zero] at e3
  have hv : ∀ a b, (dgU ℂ s * q * (dgU ℂ s)⁻¹ * q⁻¹).val a b =
      ∑ c, (![s.val, 1] a * q.val a c * ![s⁻¹.val, 1] c) * (q⁻¹).val c b := by
    intro a b
    rw [hi, Units.val_mul, Units.val_mul, Units.val_mul, val_diagUnit_complex, val_diagUnit_complex, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hs : s.val * s⁻¹.val = 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]; clear hv; generalize (q⁻¹).val = R at *
    simp [Fin.sum_univ_two, h, hR]
  · rw [hv]; clear hv; generalize (q⁻¹).val = R at *
    simp only [Fin.sum_univ_two, hR, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    linear_combination (q.val 0 0 * R 0 0) * hs + e3
  · rw [hv]; clear hv; generalize (q⁻¹).val = R at *
    simpa [Fin.sum_univ_two, h] using e2

theorem unip (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (q : GiTwo E) (h : ∀ i, (q i).val 1 0 = 0) :
    ((aG z * q * (aG z)⁻¹ * q⁻¹, 1) : ArchimedeanTimesFiniteGL2 E) ∈ AdelicUnipotentSubgroup E := by
  refine Subgroup.mem_prod.2 ⟨?_, one_mem _⟩
  intro i _
  exact commutator_diag_upperTriangular_mem_unipotent_complex (z i) (q i) (h i)

def qf (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (i : AutomorphicRepresentationsGL.CP E) (a b : Fin (1 + 1)) : ℂ := if a = b then 1 else if a = 0 then (z i).val else star (z i).val
def TorusEntryScaling (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : (AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) →ₗ[ℝ] (AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) where
  toFun W := fun i => Matrix.of fun a b => qf z i a b * W i a b
  map_add' W W' := by funext i; ext a b; simp [mul_add]
  map_smul' t W := by funext i; ext a b; simp [mul_left_comm]
theorem Hz_apply_eq_qf_mul (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (W) (i) (a b) : TorusEntryScaling z W i a b = qf z i a b * W i a b := rfl

theorem hermitian_Hz_conjTranspose (z : AutomorphicRepresentationsGL.CP E → ℂˣ) {W : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ} (h : ∀ i, (W i)ᴴ = W i) (i) :
    (TorusEntryScaling z W i)ᴴ = TorusEntryScaling z W i := by
  ext a b
  have e := congrFun (congrFun (h i) a) b
  rw [Matrix.conjTranspose_apply] at e
  rw [Matrix.conjTranspose_apply, Hz_apply_eq_qf_mul, Hz_apply_eq_qf_mul, star_mul', e]
  congr 1
  fin_cases a <;> fin_cases b <;> simp [qf]

variable {u}
def noncompactMatrixOf (y : u.ι → ℝ) : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ := noncompactCombination u.S y
theorem hermitian_vY_conjTranspose (y : u.ι → ℝ) (i) : (noncompactMatrixOf y i)ᴴ = noncompactMatrixOf y i := ((u.lie.herm _).1 ⟨y, rfl⟩).2 i
theorem mem_g (W : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) : W ∈ u.S.g := by rw [u.top]; trivial
variable (u)
def TorusScalingMatrix (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : Matrix u.ι u.ι ℝ := Matrix.of fun i j => FlowProjection.proj u.S (TorusEntryScaling z (u.S.Y j).1) i
variable {u}
theorem Dz_mulVec_eq_proj_Hz (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (y : u.ι → ℝ) : TorusScalingMatrix u z *ᵥ y = FlowProjection.proj u.S (TorusEntryScaling z (noncompactMatrixOf y)) := by
  funext i
  simp [TorusScalingMatrix, Matrix.mulVec, dotProduct, noncompactMatrixOf, noncompactCombination, map_sum, map_smul, Finset.sum_apply, mul_comm]
theorem vY_Dz_mulVec_eq_Hz (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (y : u.ι → ℝ) : noncompactMatrixOf (TorusScalingMatrix u z *ᵥ y) = TorusEntryScaling z (noncompactMatrixOf y) := by
  obtain ⟨y', hy'⟩ := (u.lie.herm (TorusEntryScaling z (noncompactMatrixOf y))).2 ⟨mem_g _, hermitian_Hz_conjTranspose z (hermitian_vY_conjTranspose y)⟩
  rw [Dz_mulVec_eq_proj_Hz, ← hy', FlowProjection.proj_vecY]; rfl

theorem inCompactLieAlgebra_conj_archTorus (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (y : u.ι → ℝ) (Z : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)
    (h0 : ∀ i, Z i 1 0 = 0) (hK : InCompactLieAlgebra₂ u.S (Z - noncompactMatrixOf y)) :
    InCompactLieAlgebra₂ u.S (u.S.r (aG z) * Z * u.S.r (aG z⁻¹) - TorusEntryScaling z (noncompactMatrixOf y)) := by
  refine (u.lie.skew _).2 ⟨mem_g _, fun i => ?_⟩
  have hs := ((u.lie.skew _).1 hK).2 i
  have hh := hermitian_vY_conjTranspose y i
  have f := fun a b => congrFun (congrFun hs a) b
  have g := fun a b => congrFun (congrFun hh a) b
  simp only [Matrix.conjTranspose_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.neg_apply, star_sub] at f g
  have hz : (z i).val ≠ 0 := (z i).ne_zero
  have hzi : (z⁻¹ i).val = (z i).val⁻¹ := by simp
  have hent : ∀ a b, (u.S.r (aG z) * Z * u.S.r (aG z⁻¹) - TorusEntryScaling z (noncompactMatrixOf y)) i a b =
      ![(z i).val, 1] a * Z i a b * ![(z i).val⁻¹, 1] b - qf z i a b * noncompactMatrixOf y i a b := by
    intro a b
    rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, r_archTorus_eq_diagonal, r_archTorus_eq_diagonal, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Hz_apply_eq_qf_mul, hzi]
  have f00 := f 0 0
  have f11 := f 1 1
  have f01 := f 0 1
  have f10 := f 1 0
  have g00 := g 0 0
  have g11 := g 1 1
  have g01 := g 0 1
  have g10 := g 1 0
  rw [h0 i, star_zero] at f01
  rw [h0 i, g10] at f10
  rw [g00] at f00
  rw [g11] at f11
  rw [g01] at f01
  simp only [Complex.star_def] at f00 f11 f10 f01 g00 g11 g01 g10
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, hent, hent]
  fin_cases a <;> fin_cases b <;> simp [qf, h0 i, star_sub, star_mul', hz, g00, g11, g01, g10]
  all_goals first
    | linear_combination f00
    | linear_combination f11
    | linear_combination ((starRingEnd ℂ) (z i).val) * f10
    | linear_combination (z i).val * f01
    | (have a1 : (z i).val * Z i 0 0 * ((z i).val)⁻¹ = Z i 0 0 := by field_simp
       have hz' : (starRingEnd ℂ) (z i).val ≠ 0 := (map_ne_zero _).2 hz
       have a2 : (starRingEnd ℂ) (z i).val * (starRingEnd ℂ) (Z i 0 0) * ((starRingEnd ℂ) (z i).val)⁻¹ = (starRingEnd ℂ) (Z i 0 0) := by
         field_simp
       rw [a1, a2]; linear_combination f00)

theorem vecY_proj_of_hermitian {W : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ} (h : ∀ i, (W i)ᴴ = W i) :
    noncompactCombination u.S (FlowProjection.proj u.S W) = W := by
  obtain ⟨y, rfl⟩ := (u.lie.herm W).2 ⟨mem_g _, h⟩
  rw [FlowProjection.proj_vecY]

def a0 (a : AutomorphicRepresentationsGL.CP E → ℝ) : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ := fun i => Matrix.diagonal ![(a i : ℂ), 0]
variable (u) in
def A0g (a : AutomorphicRepresentationsGL.CP E → ℝ) : u.S.g := ⟨a0 a, mem_g _⟩
def eU (a : AutomorphicRepresentationsGL.CP E → ℝ) : AutomorphicRepresentationsGL.CP E → ℂˣ := fun i => Units.mk0 (Complex.exp (a i)) (Complex.exp_ne_zero _)
theorem expUnits_neg (a : AutomorphicRepresentationsGL.CP E → ℝ) : eU (-a) = (eU a)⁻¹ := by
  funext i; ext; simp [eU, Complex.exp_neg]
theorem a0_herm (a : AutomorphicRepresentationsGL.CP E → ℝ) (i) : (a0 a i)ᴴ = a0 a i := by
  ext b c; fin_cases b <;> fin_cases c <;> simp [a0, Matrix.conjTranspose_apply]

theorem r_ex (a : AutomorphicRepresentationsGL.CP E → ℝ) (t : ℝ) : u.S.r (u.S.ex (A0g u a) t) = u.S.r (aG (eU (t • a))) := by
  rw [u.S.toLG.r_ex]
  funext i
  have h1 : (t • (A0g u a).1) i = Matrix.diagonal ![((t * a i : ℝ) : ℂ), 0] := by
    ext b c; fin_cases b <;> fin_cases c <;> simp [A0g, a0]
  rw [Pi.coe_exp, h1, r_archTorus_eq_diagonal]
  refine (Matrix.exp_diagonal _).trans ?_
  congr 1
  funext b
  fin_cases b <;> simp [eU, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
theorem ex_eq (a : AutomorphicRepresentationsGL.CP E → ℝ) (t : ℝ) : u.S.ex (A0g u a) t = aG (eU (t • a)) :=
  u.S.toLG.emb.injective (r_ex a t)

theorem up_diag {U : Matrix (Fin 2) (Fin 2) ℂ} (h : Uᴴ * U = 1) (h0 : U 1 0 = 0) : U 0 1 = 0 := by
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h0, star_zero, zero_mul, add_zero,
    Matrix.one_apply_eq] at e0 e1
  have h1 : star (U 0 0) ≠ 0 := fun hh => by rw [hh, zero_mul] at e0; exact zero_ne_one e0
  have e2 : star (U 0 0) * U 0 1 = 0 := by rw [e1]; rfl
  exact (mul_eq_zero.1 e2).resolve_left h1
theorem diag_comm {U : Matrix (Fin 2) (Fin 2) ℂ} (h1 : U 1 0 = 0) (h2 : U 0 1 = 0) (d : Fin 2 → ℂ) :
    U * Matrix.diagonal d = Matrix.diagonal d * U := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> simp [h1, h2, mul_comm]

def pa (hC : u.IsCuspGL2 C) (a : AutomorphicRepresentationsGL.CP E → ℝ) : ParabolicData u.S where
  P := (C.par 0).P
  a := FlowProjection.proj u.S (a0 a)
  A0 := A0g u a
  hA := (vecY_proj_of_hermitian (a0_herm a)).symm
  mem t := by
    refine (hC.par _).2 fun i => ?_
    rw [ex_eq]
    exact (by simp : (Matrix.diagonal ![(eU (t • a) i).val, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
  iw := (C.par 0).iw
  cen k hP hK t := by
    refine u.S.toLG.emb.injective ?_
    rw [map_mul, map_mul, ex_eq]
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, r_archTorus_eq_diagonal, u.r]
    exact diag_comm ((hC.par _).1 hP i) (up_diag ((u.K _).1 hK i) ((hC.par _).1 hP i)) _
  lp := (C.par 0).lp
  lp_ex := (C.par 0).lp_ex
  lie := (C.par 0).lie
  ad Z hZ t := by
    refine (hC.lp _).2 fun i => ?_
    rw [ex_eq, ex_eq, Pi.mul_apply, Pi.mul_apply, r_archTorus_eq_diagonal, r_archTorus_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, (hC.lp _).1 hZ i]
    simp
  kc Z hZ hK := by
    funext i
    have h0 := (hC.lp _).1 hZ i
    have hs := congrFun (congrFun (((u.lie.skew _).1 hK).2 i) 1) 0
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, h0, neg_zero] at hs
    have h1 : Z.1 i 0 1 = 0 := by simpa using hs
    exact diag_comm h0 h1 _
  adK := (C.par 0).adK

theorem D_real (hC : u.IsCuspGL2 C) (a : AutomorphicRepresentationsGL.CP E → ℝ) {D : ℝ → Matrix u.ι u.ι ℝ} (hD : (pa C hC a).IsAdjointFlowMatrix D) :
    D (-1) = TorusScalingMatrix u (eU a) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  obtain ⟨Z, hZ, hK⟩ := (C.par 0).lie y
  have h1 : InCompactLieAlgebra₂ u.S (u.S.r (u.S.ex (A0g u a) (-(-1))) * Z.1 * u.S.r (u.S.ex (A0g u a) (-1)) - noncompactCombination u.S (D (-1) *ᵥ y)) :=
    hD (-1) y Z hZ hK
  have h2 := inCompactLieAlgebra_conj_archTorus (eU a) y Z.1 ((hC.lp _).1 hZ) hK
  have e1 : u.S.ex (A0g u a) (-(-1)) = aG (eU a) := by rw [ex_eq]; simp
  have e2 : u.S.ex (A0g u a) (-1) = aG (eU a)⁻¹ := by rw [ex_eq, ← expUnits_neg]; simp
  rw [e1, e2] at h1
  have h3 := FlowProjection.proj_eq_zero_of_inCompactLieAlgebra u.S (FlowProjection.inCompactLieAlgebra_sub u.S h1 h2)
  rw [sub_sub_sub_cancel_left, map_sub, FlowProjection.proj_vecY ] at h3
  rw [Dz_mulVec_eq_proj_Hz]
  exact (sub_eq_zero.1 h3).symm

theorem aG_mem_K_of_norm_eq_one (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (hz : ∀ i, ‖(z i).val‖ = 1) : aG z ∈ u.S.K := by
  refine (u.K _).2 fun i => ?_
  show (Matrix.diagonal ![(z i).val, 1])ᴴ * Matrix.diagonal ![(z i).val, 1] = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  fin_cases b
  · simp [Complex.conj_mul', hz i]
  · simp

theorem r_mul_vY_eq_vY_adp_mul {k : GiTwo E} (hk : k ∈ u.S.K) (y : u.ι → ℝ) : u.S.r k * noncompactMatrixOf y = noncompactMatrixOf (u.S.adp k *ᵥ y) * u.S.r k := by
  have h1 : noncompactMatrixOf (u.S.adp k *ᵥ y) = ∑ j, y j • ∑ i, u.S.adp k i j • (u.S.Y i).1 := by
    simp only [noncompactMatrixOf, noncompactCombination, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [h1, Finset.sum_mul]
  simp only [noncompactMatrixOf, noncompactCombination, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, u.S.adjointNoncompactEq k hk]

theorem adp_aG_eq_Dz_of_norm_eq_one (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (hz : ∀ i, ‖(z i).val‖ = 1) : u.S.adp (aG z) = TorusScalingMatrix u z := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have h := r_mul_vY_eq_vY_adp_mul (aG_mem_K_of_norm_eq_one z hz) y
  have h2 : noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) = TorusEntryScaling z (noncompactMatrixOf y) := by
    funext i
    have hi := congrFun h i
    rw [Pi.mul_apply, Pi.mul_apply, r_archTorus_eq_diagonal] at hi
    have t : ∀ a b, ![(z i).val, 1] a * noncompactMatrixOf y i a b = noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) i a b * ![(z i).val, 1] b := by
      intro a b
      have := congrFun (congrFun hi a) b
      rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    have t00 : (z i).val * noncompactMatrixOf y i 0 0 = noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) i 0 0 * (z i).val := t 0 0
    have t01 : (z i).val * noncompactMatrixOf y i 0 1 = noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) i 0 1 * 1 := t 0 1
    have t10 : 1 * noncompactMatrixOf y i 1 0 = noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) i 1 0 * (z i).val := t 1 0
    have t11 : 1 * noncompactMatrixOf y i 1 1 = noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) i 1 1 * 1 := t 1 1
    have hc : (starRingEnd ℂ) (z i).val * (z i).val = 1 := by simp [Complex.conj_mul', hz i]
    have hz0 : (z i).val ≠ 0 := (z i).ne_zero
    ext a b
    rw [Hz_apply_eq_qf_mul]
    fin_cases a <;> fin_cases b <;> simp [qf]
    · exact mul_right_cancel₀ hz0 (by rw [← t00, mul_comm])
    · linear_combination -t01
    · linear_combination (-(noncompactMatrixOf (u.S.adp (aG z) *ᵥ y) i 1 0)) * hc - ((starRingEnd ℂ) (z i).val) * t10
    · linear_combination -t11
  rw [Dz_mulVec_eq_proj_Hz, ← h2]
  exact (FlowProjection.proj_vecY u.S _).symm
end GLTwoArchimedeanDatum
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoArchimedeanDatum
open GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {b : G × Gf → ℝ}

structure Lin (S : Sym G A ι κ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) : Prop where
  lin : ∀ c c' (s : ℂ), Form S Γ L c → Form S Γ L c' → Form S Γ L (s • c + c') ∧ dExt S (s • c + c') = s • dExt S c + dExt S c'
  dd : ∀ c, Form S Γ L c → Form S Γ L (dExt S c) ∧ dExt S (dExt S c) = 0

theorem lin_of (CA : Calc) (h : HasCompactOpenSubgroupBasis Gf) (S : Sym G A ι κ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) : Lin S Γ L := by
  have := CA G A ι κ Gf S h Γ L
  exact ⟨fun c c' s h1 h2 => ⟨(this.1 c c' s h1 h2).1, (this.1 c c' s h1 h2).2.1⟩,
    fun c h1 => ⟨(this.2.1 c h1).1, (this.2.1 c h1).2.2.1⟩⟩

theorem Lin.sub (H : Lin S Γ L) {c c' : Frm G Gf ι} (h : Form S Γ L c) (h' : Form S Γ L c') :
    Form S Γ L (c - c') ∧ dExt S (c - c') = dExt S c - dExt S c' := by
  have e : c - c' = (-1 : ℂ) • c' + c := by rw [neg_one_smul, neg_add_eq_sub]
  have e' : dExt S c - dExt S c' = (-1 : ℂ) • dExt S c' + dExt S c := by rw [neg_one_smul, neg_add_eq_sub]
  rw [e, e']; exact H.lin c' c (-1) h' h
theorem Lin.add (H : Lin S Γ L) {c c' : Frm G Gf ι} (h : Form S Γ L c) (h' : Form S Γ L c') :
    Form S Γ L (c + c') ∧ dExt S (c + c') = dExt S c + dExt S c' := by
  have := H.lin c c' 1 h h'
  rwa [one_smul, one_smul] at this
theorem Lin.smul (H : Lin S Γ L) {c : Frm G Gf ι} (s : ℂ) (h : Form S Γ L c) :
    Form S Γ L (s • c) ∧ dExt S (s • c) = s • dExt S c := by
  have h0 := H.sub h h
  have := H.lin c (c - c) s h h0.1
  rw [h0.2, sub_self, sub_self, add_zero, add_zero] at this
  exact this

theorem near_add {c₁ c₂ c₁' c₂' : Frm G Gf ι} (h : Near b c₁ c₁') (h' : Near b c₂ c₂') : Near b (c₁ + c₂) (c₁' + c₂') := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  exact ⟨max T T', fun x hx => by
    rw [Pi.add_apply, Pi.add_apply, hT x (lt_of_le_of_lt (le_max_left _ _) hx), hT' x (lt_of_le_of_lt (le_max_right _ _) hx)]⟩

theorem ExactNearCusp.add {c c' : Frm G Gf ι} (H : Lin S Γ L) (h : IsExactNearCusp S Γ L b c) (h' : IsExactNearCusp S Γ L b c') : IsExactNearCusp S Γ L b (c + c') := by
  obtain ⟨γ, hγ, hn⟩ := h
  obtain ⟨γ', hγ', hn'⟩ := h'
  refine ⟨γ + γ', (H.add hγ hγ').1, ?_⟩
  rw [(H.add hγ hγ').2]; exact near_add hn hn'

theorem ex_self (H : Lin S Γ L) {c : Frm G Gf ι} (h : Form S Γ L c) : IsExactNearCusp S Γ L b (c - c) := by
  refine ⟨c - c, (H.sub h h).1, 0, fun x _ => ?_⟩
  rw [(H.sub h h).2, sub_self, sub_self]

theorem near_d (hb : Lip b) {c c' : Frm G Gf ι} (h : Near b c c') : Near b (dExt S c) (dExt S c') := by
  obtain ⟨T, hT⟩ := h
  have hQ : IsCompact (⋃ i, (fun t : ℝ => ((S.ex (S.Y i) t, 1) : G × Gf)) '' Set.Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image ((S.toLG.ex_cont _).prodMk continuous_const)
  obtain ⟨B, hB⟩ := hb _ hQ
  refine ⟨T + B, fun x hx => ?_⟩
  have key : ∀ i, deriv (fun t => c (x.1 * S.ex (S.Y i) t, x.2)) 0 = deriv (fun t => c' (x.1 * S.ex (S.Y i) t, x.2)) 0 := by
    intro i
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    have hq := hB x (S.ex (S.Y i) t, 1) (Set.mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    have h1 := (abs_le.1 hq).1
    have e : x * (S.ex (S.Y i) t, 1) = (x.1 * S.ex (S.Y i) t, x.2) := Prod.ext rfl (mul_one _)
    rw [e] at h1
    exact hT _ (by linarith)
  simp only [dExt, dRight]
  exact Finset.sum_congr rfl fun i _ => by rw [key i]

theorem cl_of (H : Lin S Γ L) (hb : Lip b) {a a' : Frm G Gf ι} (h : Form S Γ L a) (h' : Form S Γ L a') (hc : ClN S b a)
    (he : IsExactNearCusp S Γ L b (a - a')) : ClN S b a' := by
  obtain ⟨γ, hγ, hn⟩ := he
  obtain ⟨T, hT⟩ := near_d (S := S) hb hn
  obtain ⟨T', hT'⟩ := hc
  refine ⟨max T T', fun x hx => ?_⟩
  have e1 := hT x (lt_of_le_of_lt (le_max_left _ _) hx)
  have e2 := hT' x (lt_of_le_of_lt (le_max_right _ _) hx)
  rw [(H.sub h h').2, (H.dd γ hγ).2, Pi.sub_apply, e2] at e1
  simpa using e1

theorem list_step (H : Lin S Γ L) (hb : Lip b) : ∀ {n : ℕ} (T B : Fin n → Module.End ℂ (Frm G Gf ι)),
    (∀ j c, Form S Γ L c → ClN S b c → Form S Γ L (T j c) ∧ Form S Γ L (B j c) ∧ ClN S b (T j c) ∧ IsExactNearCusp S Γ L b (T j c - B j c)) →
    (∀ j c, IsExactNearCusp S Γ L b c → IsExactNearCusp S Γ L b (T j c)) →
    ∀ c, Form S Γ L c → ClN S b c → (Form S Γ L ((List.ofFn T).prod c) ∧ ClN S b ((List.ofFn T).prod c)) ∧
      (Form S Γ L ((List.ofFn B).prod c) ∧ ClN S b ((List.ofFn B).prod c)) ∧
      IsExactNearCusp S Γ L b ((List.ofFn T).prod c - (List.ofFn B).prod c)
  | 0, T, B, _, _, c, hc, hcl => by
    simp only [List.ofFn_zero, List.prod_nil, Module.End.one_apply]
    exact ⟨⟨hc, hcl⟩, ⟨hc, hcl⟩, ex_self H hc⟩
  | n + 1, T, B, h1, h2, c, hc, hcl => by
    obtain ⟨⟨f1, k1⟩, ⟨f2, k2⟩, e⟩ := list_step H hb (fun j => T j.succ) (fun j => B j.succ)
      (fun j => h1 j.succ) (fun j => h2 j.succ) c hc hcl
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply]
    have t1 := h1 0 _ f1 k1
    have t2 := h1 0 _ f2 k2
    refine ⟨⟨t1.1, t1.2.2.1⟩, ⟨t2.2.1, cl_of H hb t2.1 t2.2.1 t2.2.2.1 t2.2.2.2⟩, ?_⟩
    have e3 := ExactNearCusp.add H (h2 0 _ e) t2.2.2.2
    rwa [map_sub, sub_add_sub_cancel] at e3
end GLTwoArchimedeanDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoArchimedeanDatum
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}
  (C : Cusps u.S u.Γ (KfTwo E) 1)

theorem exists_parabolic_mul_compact_part {G A ι κ : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} (p : ParabolicData S) (x : G) :
    ∃ q ∈ p.P, p.kk x ∈ S.K ∧ x = q * p.kk x :=
  ⟨(p.iw x).choose, (p.iw x).choose_spec.1, (p.iw x).choose_spec.2.choose_spec.1, (p.iw x).choose_spec.2.choose_spec.2⟩

def Aop (M : Matrix u.ι u.ι ℝ) : Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) where
  toFun c := fun x => complexify₂ (Lam ((u.S.adp ((C.par 0).kk x.1))ᵀ * M * u.S.adp ((C.par 0).kk x.1))) *ᵥ c x
  map_add' c c' := by funext x; simp [Matrix.mulVec_add]
  map_smul' s c := by funext x; simp [Matrix.mulVec_smul]
theorem Aop_apply (M : Matrix u.ι u.ι ℝ) (c) (x) :
    Aop C M c x = complexify₂ (Lam ((u.S.adp ((C.par 0).kk x.1))ᵀ * M * u.S.adp ((C.par 0).kk x.1))) *ᵥ c x := rfl

theorem map_ofReal_mul_map_ofReal {ν : Type} [Fintype ν] [DecidableEq ν] (P Q : Matrix ν ν ℝ) : (Matrix.map · Complex.ofReal) P * (Matrix.map · Complex.ofReal) Q = (Matrix.map · Complex.ofReal) (P * Q) :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

theorem Aop_mul (M M' : Matrix u.ι u.ι ℝ) (c) : Aop C M (Aop C M' c) = Aop C (M * M') c := by
  funext x
  obtain ⟨q, hq, hk, hx⟩ := exists_parabolic_mul_compact_part (C.par 0) x.1
  rw [Aop_apply, Aop_apply, Aop_apply, Matrix.mulVec_mulVec, map_ofReal_mul_map_ofReal, ← Lam_mul]
  congr 3
  calc _ = (u.S.adp ((C.par 0).kk x.1))ᵀ * M * (u.S.adp ((C.par 0).kk x.1) * (u.S.adp ((C.par 0).kk x.1))ᵀ) * M' *
        u.S.adp ((C.par 0).kk x.1) := by simp only [mul_assoc]
    _ = _ := by rw [u.S.adjointP_orthogonal' hk, mul_one, mul_assoc _ M M']

theorem leftTranslateForm_apply (g : ArchimedeanTimesFiniteGL2 E) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (x) : formLeftTranslation g c x = c (g * x) := rfl
theorem leftTranslate_mul (g g' : ArchimedeanTimesFiniteGL2 E) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : formLeftTranslation (g' * g) c = formLeftTranslation g (formLeftTranslation g' c) := by
  funext x; simp [leftTranslateForm_apply, mul_assoc]
theorem dExt_leftTranslate (g : ArchimedeanTimesFiniteGL2 E) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : dExt u.S (formLeftTranslation g c) = formLeftTranslation g (dExt u.S c) := by
  funext x
  simp only [dExt, dRight, leftTranslateForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext t
  congr 1
  exact Prod.ext (mul_assoc _ _ _).symm rfl

theorem NH_le_GI : AdelicUnipotentSubgroup E ≤ RationalBorelAdelicUnipotent u C := le_sup_right
theorem fst_mem_parabolic_of_mem_GI (hC : u.IsCuspGL2 C) : ∀ γ ∈ RationalBorelAdelicUnipotent u C, γ.1 ∈ (C.par 0).P := by
  have h : RationalBorelAdelicUnipotent u C ≤ (C.par 0).P.comap (MonoidHom.fst _ _) := by
    refine sup_le inf_le_right fun n hn => ?_
    refine (hC.par _).2 fun i => ?_
    exact (Subgroup.mem_prod.1 hn).1 i (Set.mem_univ i) |>.1
  exact fun γ hγ => h hγ

theorem inv_P {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} (hC : u.IsCuspGL2 C) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (z : AutomorphicRepresentationsGL.CP E → ℂˣ) {q : GiTwo E} (hq : q ∈ (C.par 0).P) (v : GiTwo E) (y : GLTwoFiniteAdelic E) :
    c (aG z * q * (aG z)⁻¹ * v, y) = c (q * v, y) := by
  have hn := NH_le_GI C (unip z q ((hC.par _).1 hq))
  have := hc.1.inv _ hn (q * v, y)
  rw [← this]
  congr 1
  exact Prod.ext (by show _ = aG z * q * (aG z)⁻¹ * q⁻¹ * (q * v); group) (one_mul _).symm

theorem unit_case {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} (hC : u.IsCuspGL2 C) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (hz : ∀ i, ‖(z i).val‖ = 1) : formLeftTranslation (aG z, 1) c = Aop C (TorusScalingMatrix u z)ᵀ c := by
  funext x
  obtain ⟨x1, y⟩ := x
  obtain ⟨q, hq, hk, hx⟩ := exists_parabolic_mul_compact_part (C.par 0) x1
  set k := (C.par 0).kk x1 with hkdef
  have ha := aG_mem_K_of_norm_eq_one (u := u) z hz
  rw [leftTranslateForm_apply, Aop_apply]
  show c (aG z * x1, 1 * y) = complexify₂ (Lam ((u.S.adp k)ᵀ * (TorusScalingMatrix u z)ᵀ * u.S.adp k)) *ᵥ c (x1, y)
  have hk' : k⁻¹ * aG z * k ∈ u.S.K := mul_mem (mul_mem (inv_mem hk) ha) hk
  have e1 : c (aG z * x1, 1 * y) = c (x1 * (k⁻¹ * aG z * k), y) := by
    have := inv_P C hC hc z hq (aG z * k) y
    rw [one_mul]
    have e2 : aG z * q * (aG z)⁻¹ * (aG z * k) = aG z * x1 := by rw [hx]; group
    have e3 : q * (aG z * k) = x1 * (k⁻¹ * aG z * k) := by rw [hx]; group
    rw [← e2, this, e3]
  have e4 := hc.1.eqK _ (inv_mem hk') (x1 * (k⁻¹ * aG z * k), y)
  have e5 : x1 * (k⁻¹ * aG z * k) * (k⁻¹ * aG z * k)⁻¹ = x1 := by group
  rw [show ((x1 * (k⁻¹ * aG z * k), y).1 * (k⁻¹ * aG z * k)⁻¹, (x1 * (k⁻¹ * aG z * k), y).2) = (x1, y) from Prod.ext e5 rfl] at e4
  have e6 : u.S.adp (k⁻¹ * aG z * k)⁻¹ = (u.S.adp k)ᵀ * (TorusScalingMatrix u z)ᵀ * u.S.adp k := by
    rw [u.S.adp_inv_eq_transpose hk', u.S.adjointMatrix_mul₃ (mul_mem (inv_mem hk) ha) hk, u.S.adjointMatrix_mul₃ (inv_mem hk) ha, u.S.adp_inv_eq_transpose hk, adp_aG_eq_Dz_of_norm_eq_one z hz]
    simp [Matrix.transpose_mul, mul_assoc]
  rw [e1, ← e4, e6]

theorem near_leftTranslateForm {b : ArchimedeanTimesFiniteGL2 E → ℝ} {g : ArchimedeanTimesFiniteGL2 E} {c₀ : ℝ} (hb : ∀ x, b (g * x) = b x + c₀) {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι}
    (h : Near b c c') : Near b (formLeftTranslation g c) (formLeftTranslation g c') := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T - c₀, fun x hx => hT _ (by rw [hb]; linarith)⟩
theorem clN_leftTranslate {b : ArchimedeanTimesFiniteGL2 E → ℝ} {g : ArchimedeanTimesFiniteGL2 E} {c₀ : ℝ} (hb : ∀ x, b (g * x) = b x + c₀) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι}
    (h : ClN u.S b c) : ClN u.S b (formLeftTranslation g c) := by
  have := near_leftTranslateForm hb h
  rwa [map_zero, ← dExt_leftTranslate] at this

theorem real_case {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} (FL : GeodesicActionProperties) (hC : u.IsCuspGL2 C) (H : Lin u.S (RationalBorelAdelicUnipotent u C) L) (a : AutomorphicRepresentationsGL.CP E → ℝ)
    {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c) (h1 : Form u.S (RationalBorelAdelicUnipotent u C) L (formLeftTranslation (aG (eU a), 1) c))
    (hcl : ClN u.S (C.b 0) (formLeftTranslation (aG (eU a), 1) c)) :
    Form u.S (RationalBorelAdelicUnipotent u C) L (Aop C (TorusScalingMatrix u (eU a))ᵀ c) ∧
      IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) L (C.b 0) (formLeftTranslation (aG (eU a), 1) c - Aop C (TorusScalingMatrix u (eU a))ᵀ c) := by
  obtain ⟨D, hD, -, -, -, -, -, -, -, -, hF⟩ := FL _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty (pa C hC a)
  have hG := (hF (RationalBorelAdelicUnipotent u C) L (fst_mem_parabolic_of_mem_GI C hC)).2 _ (-1) h1
  have hA : (pa C hC a).pull D (-1) (formLeftTranslation (aG (eU a), 1) c) = Aop C (TorusScalingMatrix u (eU a))ᵀ c := by
    funext x
    obtain ⟨x1, y⟩ := x
    obtain ⟨q, hq, hk, hx⟩ := exists_parabolic_mul_compact_part (C.par 0) x1
    show complexify₂ (Lam ((u.S.adp ((C.par 0).kk x1))ᵀ * (D (-1))ᵀ * u.S.adp ((C.par 0).kk x1))) *ᵥ
      c (aG (eU a) * (x1 * ((C.par 0).kk x1)⁻¹ * u.S.ex (A0g u a) (-1) * (C.par 0).kk x1), 1 * y) = _
    rw [D_real C hC a hD, Aop_apply]
    have e1 : u.S.ex (A0g u a) (-1) = (aG (eU a))⁻¹ := by rw [ex_eq, ← archTorus_inv, ← expUnits_neg]; simp
    have e2 : aG (eU a) * (x1 * ((C.par 0).kk x1)⁻¹ * u.S.ex (A0g u a) (-1) * (C.par 0).kk x1) =
        aG (eU a) * q * (aG (eU a))⁻¹ * (C.par 0).kk x1 := by
      rw [e1]; nth_rw 1 [hx]; group
    rw [e2, one_mul, inv_P C hC hc _ hq, ← hx]
  obtain ⟨T, hT⟩ := hcl
  have hQ : IsCompact ((fun w : GiTwo E × ℝ => ((w.1⁻¹ * u.S.ex (A0g u a) w.2 * w.1, 1) : ArchimedeanTimesFiniteGL2 E)) ''
      ((u.S.K : Set (GiTwo E)) ×ˢ Set.Icc (-1 : ℝ) 0)) :=
    (u.S.cpt.prod isCompact_Icc).image
      (((continuous_fst.inv.mul ((u.S.toLG.ex_cont _).comp continuous_snd)).mul continuous_fst).prodMk continuous_const)
  obtain ⟨B, hB⟩ := C.lip _ hQ
  have hz : ∀ x, T + B < C.b 0 x → (pa C hC a).htpy D (-1) (dExt u.S (formLeftTranslation (aG (eU a), 1) c)) x = 0 := by
    intro x hx
    obtain ⟨q, hq, hk, hxq⟩ := exists_parabolic_mul_compact_part (C.par 0) x.1
    have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) (-1), (pa C hC a).pull D t (fun z => contr ((pa C hC a).xi z.1) *ᵥ
        dExt u.S (formLeftTranslation (aG (eU a), 1) c) z) x = 0 := by
      intro t ht
      rw [Set.uIcc_of_ge (by norm_num)] at ht
      have hq' := hB 0 x _ ⟨((C.par 0).kk x.1, t), ⟨hk, ht⟩, rfl⟩
      have e : x * (((C.par 0).kk x.1)⁻¹ * u.S.ex (A0g u a) t * (C.par 0).kk x.1, 1) = (pa C hC a).flow t x :=
        Prod.ext (by show x.1 * _ = x.1 * ((C.par 0).kk x.1)⁻¹ * u.S.ex (A0g u a) t * (C.par 0).kk x.1; group) (mul_one _)
      have hz0 : dExt u.S (formLeftTranslation (aG (eU a), 1) c) ((pa C hC a).flow t x) = 0 := by
        have h1 := (abs_le.1 hq').1
        simp only [e] at h1
        exact hT _ (by linarith)
      show complexify₂ _ *ᵥ (contr _ *ᵥ dExt u.S (formLeftTranslation (aG (eU a), 1) c) ((pa C hC a).flow t x)) = 0
      rw [hz0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    show ∫ t in (0 : ℝ)..(-1), _ = 0
    rw [intervalIntegral.integral_congr h0]
    simp
  have hS := H.smul (-1) hG.2.1
  refine ⟨hA ▸ hG.1, _, hS.1, T + B, fun x hx => ?_⟩
  have e := congrFun hG.2.2.2 x
  rw [Pi.add_apply, Pi.sub_apply, hz x hx, add_zero, hA] at e
  rw [hS.2, Pi.smul_apply, e, Pi.sub_apply]
  simp

def ze (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : AutomorphicRepresentationsGL.CP E → ℂˣ := eU fun i => Real.log ‖(z i).val‖
def zm (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : AutomorphicRepresentationsGL.CP E → ℂˣ := z * (ze z)⁻¹
theorem norm_zm_eq_one (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (i) : ‖(zm z i).val‖ = 1 := by
  have h : ‖(z i).val‖ ≠ 0 := norm_ne_zero_iff.2 (z i).ne_zero
  have hp : 0 < ‖(z i).val‖ := norm_pos_iff.2 (z i).ne_zero
  have e1 : ((ze z i).val) = Complex.exp ((Real.log ‖(z i).val‖ : ℝ) : ℂ) := rfl
  have e2 : ‖(ze z i).val‖ = ‖(z i).val‖ := by
    rw [e1, Complex.norm_exp_ofReal, Real.exp_log hp]
  simp [zm, e2, h]
theorem zm_mul_ze (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : zm z * ze z = z := by simp [zm]

variable (u) in
def TorusScalingTransposeProduct (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : Matrix u.ι u.ι ℝ := (TorusScalingMatrix u (ze z))ᵀ * (TorusScalingMatrix u (zm z))ᵀ

theorem core {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} (FL : GeodesicActionProperties) (hC : u.IsCuspGL2 C) (H : Lin u.S (RationalBorelAdelicUnipotent u C) L)
    (hL : ∀ s c, Form u.S (RationalBorelAdelicUnipotent u C) L c → Form u.S (RationalBorelAdelicUnipotent u C) L (formLeftTranslation (aH E s) c))
    (hb : ∀ s, ∃ c₀ : ℝ, ∀ x, C.b 0 (aH E s * x) = C.b 0 x + c₀) (z : AutomorphicRepresentationsGL.CP E → ℂˣ)
    {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c) (hcl : ClN u.S (C.b 0) c) :
    Form u.S (RationalBorelAdelicUnipotent u C) L (Aop C (TorusScalingTransposeProduct u z) c) ∧ IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) L (C.b 0) (formLeftTranslation (aG z, 1) c - Aop C (TorusScalingTransposeProduct u z) c) := by
  have hL' : ∀ w c, Form u.S (RationalBorelAdelicUnipotent u C) L c → Form u.S (RationalBorelAdelicUnipotent u C) L (formLeftTranslation (aG w, 1) c) := fun w c h => by
    have := hL ((1, w), 1) c h; rwa [adelicTorus_arch_eq] at this
  have hcl' : ∀ w c, ClN u.S (C.b 0) c → ClN u.S (C.b 0) (formLeftTranslation (aG w, 1) c) := fun w c h => by
    obtain ⟨c₀, h0⟩ := hb ((1, w), 1)
    rw [adelicTorus_arch_eq] at h0
    exact clN_leftTranslate h0 h
  have e1 := unit_case C hC hc (zm z) (norm_zm_eq_one z)
  have h1 := hL' (zm z) c hc
  have h2 := real_case C FL hC H (fun i => Real.log ‖(z i).val‖) h1 (hL' _ _ h1) (hcl' _ _ (hcl' _ _ hcl))
  have e2 : formLeftTranslation (aG z, 1) c = formLeftTranslation (aG (ze z), 1) (formLeftTranslation (aG (zm z), 1) c) := by
    have e0 : ((aG z, 1) : ArchimedeanTimesFiniteGL2 E) = (aG (zm z), 1) * (aG (ze z), 1) :=
      Prod.ext (by show aG z = aG (zm z) * aG (ze z); rw [← archTorus_mul, zm_mul_ze]) (mul_one _).symm
    rw [e0, leftTranslate_mul]
  rw [e1, Aop_mul] at h2
  rw [e2, e1]
  exact h2
end GLTwoArchimedeanDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoArchimedeanDatum
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}
  (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × Fin (1 + 1) × Fin (1 + 1))

def FrameEntryMatrix : Matrix u.ι u.ι ℂ := Matrix.of fun r i => (u.S.Y i).1 (w r).1 (w r).2.1 (w r).2.2
def lm (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (r : u.ι) : ℂ := qf z (w r).1 (w r).2.1 (w r).2.2

theorem vY_apply_eq_sum (y : u.ι → ℝ) (p a b) : noncompactMatrixOf y p a b = ∑ i, (y i : ℂ) * (u.S.Y i).1 p a b := by
  simp [noncompactMatrixOf, noncompactCombination, Finset.sum_apply, Matrix.sum_apply]

theorem qf_mul_apply (z z' : AutomorphicRepresentationsGL.CP E → ℂˣ) (p a b) : qf (z * z') p a b = qf z p a b * qf z' p a b := by
  fin_cases a <;> fin_cases b <;> simp [qf]
theorem lm_mul (z z' : AutomorphicRepresentationsGL.CP E → ℂˣ) (r : u.ι) : lm w (z * z') r = lm w z r * lm w z' r := qf_mul_apply _ _ _ _ _

theorem Ph_mul_Dz_eq_diagonal_mul (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : FrameEntryMatrix w * (TorusScalingMatrix u z).map Complex.ofReal = Matrix.diagonal (lm w z) * FrameEntryMatrix w := by
  ext r j
  have h := congrFun (congrFun (congrFun (vY_Dz_mulVec_eq_Hz (u := u) z (Pi.single j 1)) (w r).1) (w r).2.1) (w r).2.2
  rw [Hz_apply_eq_qf_mul, vY_apply_eq_sum, vY_apply_eq_sum] at h
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simpa [FrameEntryMatrix, lm, Matrix.mulVec_single, Pi.single_apply, mul_comm, apply_ite Complex.ofReal, ite_mul] using h

theorem Dz_transpose_mul_Ph_transpose (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : (TorusScalingMatrix u z)ᵀ.map Complex.ofReal * (FrameEntryMatrix w)ᵀ = (FrameEntryMatrix w)ᵀ * Matrix.diagonal (lm w z) := by
  have := congrArg Matrix.transpose (Ph_mul_Dz_eq_diagonal_mul w z)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.transpose_map] at this

theorem Me_mul_Ph_transpose (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : (TorusScalingTransposeProduct u z).map Complex.ofReal * (FrameEntryMatrix w)ᵀ = (FrameEntryMatrix w)ᵀ * Matrix.diagonal (lm w z) := by
  have e : (TorusScalingTransposeProduct u z).map Complex.ofReal = (TorusScalingMatrix u (ze z))ᵀ.map Complex.ofReal * (TorusScalingMatrix u (zm z))ᵀ.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [e, mul_assoc, Dz_transpose_mul_Ph_transpose, ← mul_assoc, Dz_transpose_mul_Ph_transpose, mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2
  funext r
  rw [mul_comm, ← lm_mul, zm_mul_ze]

theorem eq_zero_of_Ph_mulVec_eq_zero (v : u.ι → ℂ) (h : FrameEntryMatrix w *ᵥ v = 0) : v = 0 := by
  set y : u.ι → ℝ := fun i => (v i).re
  set y' : u.ι → ℝ := fun i => (v i).im
  have hent : ∀ p a b, noncompactMatrixOf y p a b + Complex.I * noncompactMatrixOf y' p a b = 0 := by
    intro p a b
    have h1 := congrFun h (w.symm (p, a, b))
    simp only [Matrix.mulVec, dotProduct, FrameEntryMatrix, Matrix.of_apply, Equiv.apply_symm_apply, Pi.zero_apply] at h1
    rw [vY_apply_eq_sum, vY_apply_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← Complex.re_add_im (v i)]
    ring
  have hst : ∀ (y : u.ι → ℝ) p a b, (starRingEnd ℂ) (noncompactMatrixOf y p b a) = noncompactMatrixOf y p a b := fun y p a b => by
    have := congrFun (congrFun (hermitian_vY_conjTranspose y p) a) b
    rwa [Matrix.conjTranspose_apply] at this
  have h0 : ∀ p a b, noncompactMatrixOf y p a b = 0 ∧ noncompactMatrixOf y' p a b = 0 := by
    intro p a b
    have e1 := hent p a b
    have e2 := congrArg (starRingEnd ℂ) (hent p b a)
    rw [map_add, map_mul, hst, hst, Complex.conj_I, map_zero] at e2
    have e3 : noncompactMatrixOf y p a b = 0 := by linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2
    have e4 : Complex.I * noncompactMatrixOf y' p a b = 0 := by rw [e3, zero_add] at e1; exact e1
    exact ⟨e3, (mul_eq_zero.1 e4).resolve_left Complex.I_ne_zero⟩
  have hz : ∀ y : u.ι → ℝ, (∀ p a b, noncompactMatrixOf y p a b = 0) → y = 0 := fun y hy => by
    have e : noncompactMatrixOf y = 0 := by funext p; ext a b; exact hy p a b
    have := FlowProjection.proj_vecY u.S y
    rw [← this]
    show FlowProjection.proj u.S (noncompactMatrixOf y) = 0
    rw [e, map_zero]
  have e1 := hz y fun p a b => (h0 p a b).1
  have e2 := hz y' fun p a b => (h0 p a b).2
  funext i
  exact Complex.ext (congrFun e1 i) (congrFun e2 i)

theorem exists_right_inverse_Ph_transpose : ∃ G : Matrix u.ι u.ι ℂ, (FrameEntryMatrix w)ᵀ * G = 1 := by
  have h1 : IsUnit (FrameEntryMatrix w) := Matrix.mulVec_injective_iff_isUnit.1 fun v v' h => by
    have := eq_zero_of_Ph_mulVec_eq_zero w (v - v') (by rw [Matrix.mulVec_sub, h, sub_self])
    exact sub_eq_zero.1 this
  have h2 : IsUnit (FrameEntryMatrix w)ᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 h1
  exact ⟨_, Matrix.mul_nonsing_inv _ h2⟩

def mP (P : Finset u.ι) (p : AutomorphicRepresentationsGL.CP E) : ℤ := ((P.filter fun r => w r = (p, 0, 1)).card : ℤ)
def mQ (P : Finset u.ι) (p : AutomorphicRepresentationsGL.CP E) : ℤ := ((P.filter fun r => w r = (p, 1, 0)).card : ℤ)

theorem lm_eq (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (r : u.ι) : lm w z r =
    ∏ p, ((if w r = (p, 0, 1) then (z p).val else 1) * (if w r = (p, 1, 0) then star (z p).val else 1)) := by
  unfold lm
  rcases w r with ⟨p0, a, b⟩
  fin_cases a <;> fin_cases b <;> simp [qf, Finset.prod_mul_distrib, Finset.prod_ite_eq, Prod.ext_iff]

theorem archCharacter_eq_prod (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (P : Finset u.ι) : chI (mP w P) (mQ w P) z = ∏ r ∈ P, lm w z r := by
  simp only [lm_eq]
  rw [Finset.prod_comm]
  unfold chI
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, Finset.prod_const, Finset.prod_const]
  simp [mP, mQ]
end GLTwoArchimedeanDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

abbrev F2 : Type := Fin (1 + 1)
abbrev AA (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : Type := AutomorphicRepresentationsGL.CP E → Matrix F2 F2 ℂ

def matrixTraceCoordinate (a b : F2) (M : Matrix F2 F2 ℂ) : ℂ := if a = b then (M 0 0 + (if a = 0 then -1 else 1) * M 1 1) / 2 else M a b / 2
def gf (r : AutomorphicRepresentationsGL.CP E × F2 × F2) : AA E →ₗ[ℝ] ℂ where
  toFun W := matrixTraceCoordinate r.2.1 r.2.2 (W r.1)
  map_add' W W' := by
    simp only [matrixTraceCoordinate, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' s W := by
    simp only [matrixTraceCoordinate, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul]
    split_ifs <;> ring
theorem gf_eq_matrixTraceCoordinate (r : AutomorphicRepresentationsGL.CP E × F2 × F2) (W : AA E) : gf r W = matrixTraceCoordinate r.2.1 r.2.2 (W r.1) := rfl

variable (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2)
def FrameCoordinateMatrix : Matrix u.ι u.ι ℂ := Matrix.of fun r i => gf (w r) (u.S.Y i).1
theorem Gm_apply (r i) : FrameCoordinateMatrix w r i = gf (w r) (u.S.Y i).1 := rfl

theorem Gm_inj (v : u.ι → ℂ) (h : FrameCoordinateMatrix w *ᵥ v = 0) : v = 0 := by
  refine eq_zero_of_Ph_mulVec_eq_zero w v ?_
  have key : ∀ p a b, ∑ i, matrixTraceCoordinate a b ((u.S.Y i).1 p) * v i = 0 := fun p a b => by
    have := congrFun h (w.symm (p, a, b))
    simpa [Matrix.mulVec, dotProduct, FrameCoordinateMatrix, gf_eq_matrixTraceCoordinate] using this
  have e00 : ∀ M : Matrix F2 F2 ℂ, M 0 0 = matrixTraceCoordinate 0 0 M + matrixTraceCoordinate 1 1 M := fun M => by simp [matrixTraceCoordinate]; ring
  have e11 : ∀ M : Matrix F2 F2 ℂ, M 1 1 = matrixTraceCoordinate 1 1 M - matrixTraceCoordinate 0 0 M := fun M => by simp [matrixTraceCoordinate]; ring
  have e01 : ∀ M : Matrix F2 F2 ℂ, M 0 1 = 2 * matrixTraceCoordinate 0 1 M := fun M => by simp [matrixTraceCoordinate]; ring
  have e10 : ∀ M : Matrix F2 F2 ℂ, M 1 0 = 2 * matrixTraceCoordinate 1 0 M := fun M => by simp [matrixTraceCoordinate]; ring
  have ent : ∀ p a b, ∑ i, (u.S.Y i).1 p a b * v i = 0 := by
    intro p a b
    have k00 := key p 0 0
    have k11 := key p 1 1
    have k01 := key p 0 1
    have k10 := key p 1 0
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
    · simp only [e00 ((u.S.Y _).1 p), add_mul, Finset.sum_add_distrib, k00, k11, add_zero]
    · simp only [e01 ((u.S.Y _).1 p), mul_assoc, ← Finset.mul_sum, k01, mul_zero]
    · simp only [e10 ((u.S.Y _).1 p), mul_assoc, ← Finset.mul_sum, k10, mul_zero]
    · simp only [e11 ((u.S.Y _).1 p), sub_mul, Finset.sum_sub_distrib, k00, k11, sub_zero]
  funext r
  simpa [Matrix.mulVec, dotProduct, FrameEntryMatrix] using ent (w r).1 (w r).2.1 (w r).2.2

theorem Gm_unit : ∃ F : Matrix u.ι u.ι ℂ, FrameCoordinateMatrix w * F = 1 ∧ F * FrameCoordinateMatrix w = 1 := by
  have h1 : IsUnit (FrameCoordinateMatrix w) := Matrix.mulVec_injective_iff_isUnit.1 fun v v' h => by
    have := Gm_inj w (v - v') (by rw [Matrix.mulVec_sub, h, sub_self])
    exact sub_eq_zero.1 this
  have h2 : IsUnit (FrameCoordinateMatrix w).det := (Matrix.isUnit_iff_isUnit_det _).1 h1
  exact ⟨_, Matrix.mul_nonsing_inv _ h2, Matrix.nonsing_inv_mul _ h2⟩

theorem polar {c : ℝ} (hn : ∀ y : u.ι → ℝ, y ⬝ᵥ y = c * ∑ i, ((noncompactCombination u.S y i)ᴴ * noncompactCombination u.S y i).trace.re) (y y' : u.ι → ℝ) :
    y ⬝ᵥ y' = c * ∑ i, (noncompactMatrixOf y i * noncompactMatrixOf y' i).trace.re := by
  have hv : noncompactMatrixOf (y + y') = noncompactMatrixOf y + noncompactMatrixOf y' := by
    simp [noncompactMatrixOf, noncompactCombination, add_smul, Finset.sum_add_distrib]
  have hh : ∀ (y : u.ι → ℝ) i, ((noncompactCombination u.S y i)ᴴ * noncompactCombination u.S y i) = noncompactMatrixOf y i * noncompactMatrixOf y i := fun y i => by
    have := hermitian_vY_conjTranspose y i
    simp only [noncompactMatrixOf] at this ⊢
    rw [this]
  have h1 := hn (y + y')
  have h2 := hn y
  have h3 := hn y'
  simp only [hh] at h1 h2 h3
  have hs : ∑ i, (noncompactMatrixOf (y + y') i * noncompactMatrixOf (y + y') i).trace.re = ∑ i, (noncompactMatrixOf y i * noncompactMatrixOf y i).trace.re +
      2 * ∑ i, (noncompactMatrixOf y i * noncompactMatrixOf y' i).trace.re + ∑ i, (noncompactMatrixOf y' i * noncompactMatrixOf y' i).trace.re := by
    rw [hv, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (noncompactMatrixOf y' i * noncompactMatrixOf y i).trace = (noncompactMatrixOf y i * noncompactMatrixOf y' i).trace := Matrix.trace_mul_comm _ _
    simp only [Pi.add_apply, add_mul, mul_add, Matrix.trace_add, Complex.add_re, e]
    ring
  rw [hs] at h1
  have h4 : (y + y') ⬝ᵥ (y + y') = y ⬝ᵥ y + 2 * (y ⬝ᵥ y') + y' ⬝ᵥ y' := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm y' y]
    ring
  rw [h4, h2, h3] at h1
  linarith

theorem Gm_zero {i : u.ι} {p : AutomorphicRepresentationsGL.CP E} (h : u.pl i ≠ p) (a b : F2) : FrameCoordinateMatrix w (w.symm (p, a, b)) i = 0 := by
  have : (u.S.Y i).1 p = 0 := u.plY i p (Ne.symm h)
  simp [Gm_apply, gf_eq_matrixTraceCoordinate, this, matrixTraceCoordinate]

theorem cas {c : ℝ} (hn : ∀ y : u.ι → ℝ, y ⬝ᵥ y = c * ∑ i, ((noncompactCombination u.S y i)ᴴ * noncompactCombination u.S y i).trace.re)
    (p : AutomorphicRepresentationsGL.CP E) (M : Matrix F2 F2 ℂ) (hM : Mᴴ = M) (r) :
    gf r (Pi.single p M : AA E) = ∑ i, ((c * ((u.S.Y i).1 p * M).trace.re : ℝ) : ℂ) * gf r (u.S.Y i).1 := by
  have hZ : ∀ q, ((Pi.single p M : AA E) q)ᴴ = (Pi.single p M : AA E) q := fun q => by
    by_cases h : q = p
    · subst h; simpa using hM
    · simp [Pi.single_eq_of_ne h]
  have e := vecY_proj_of_hermitian (u := u) hZ
  have hi : ∀ i, FlowProjection.proj u.S (Pi.single p M : AA E) i = c * ((u.S.Y i).1 p * M).trace.re := fun i => by
    have h1 := polar hn (Pi.single i 1) (FlowProjection.proj u.S (Pi.single p M : AA E))
    have h2 : noncompactMatrixOf (Pi.single i (1 : ℝ)) = (u.S.Y i).1 := by
      simp [noncompactMatrixOf, noncompactCombination, Pi.single_apply, ite_smul]
    have h3 : noncompactMatrixOf (FlowProjection.proj u.S (Pi.single p M : AA E)) = Pi.single p M := e
    rw [h2, h3, single_dotProduct, one_mul] at h1
    rw [h1, Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · simp
  conv_lhs => rw [← e]
  simp only [noncompactCombination, map_sum, map_smul, Complex.real_smul, hi]

def sH : Matrix F2 F2 ℂ := Matrix.single 0 0 1 - Matrix.single 1 1 1
def sP : Matrix F2 F2 ℂ := Matrix.single 0 1 1 + Matrix.single 1 0 1
def sQ : Matrix F2 F2 ℂ := Complex.I • Matrix.single 0 1 1 - Complex.I • Matrix.single 1 0 1
theorem sH_herm : sHᴴ = sH := by
  ext a b; obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  all_goals simp [sH, Matrix.conjTranspose_apply, Matrix.single_apply]
theorem hermitian_sP_conjTranspose : sPᴴ = sP := by
  ext a b; obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  all_goals simp [sP, Matrix.conjTranspose_apply, Matrix.single_apply]
theorem sQ_herm : sQᴴ = sQ := by
  ext a b; obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  all_goals simp [sQ, Matrix.conjTranspose_apply, Matrix.single_apply]

theorem vH (p : AutomorphicRepresentationsGL.CP E) (r) : gf r (Pi.single p sH : AA E) = if r = (p, 0, 0) then 1 else 0 := by
  obtain ⟨q, a, b⟩ := r
  by_cases h : q = p
  · subst h
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
    all_goals simp [gf_eq_matrixTraceCoordinate, matrixTraceCoordinate, sH, Matrix.single_apply]
  · simp [gf_eq_matrixTraceCoordinate, matrixTraceCoordinate, Pi.single_eq_of_ne h, h]
theorem vP (p : AutomorphicRepresentationsGL.CP E) (r) : gf r (Pi.single p sP : AA E) + Complex.I * gf r (Pi.single p sQ : AA E) =
    if r = (p, 1, 0) then 1 else 0 := by
  obtain ⟨q, a, b⟩ := r
  by_cases h : q = p
  · subst h
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
    all_goals simp [gf_eq_matrixTraceCoordinate, matrixTraceCoordinate, sP, sQ, Matrix.single_apply]
    all_goals first | done | (ring_nf; simp; try ring)
  · simp [gf_eq_matrixTraceCoordinate, matrixTraceCoordinate, Pi.single_eq_of_ne h, h]
theorem coordinate_sub_I_mul_eq_ite (p : AutomorphicRepresentationsGL.CP E) (r) : gf r (Pi.single p sP : AA E) - Complex.I * gf r (Pi.single p sQ : AA E) =
    if r = (p, 0, 1) then 1 else 0 := by
  obtain ⟨q, a, b⟩ := r
  by_cases h : q = p
  · subst h
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
    all_goals simp [gf_eq_matrixTraceCoordinate, matrixTraceCoordinate, sP, sQ, Matrix.single_apply]
    all_goals first | done | (ring_nf; simp; try ring)
  · simp [gf_eq_matrixTraceCoordinate, matrixTraceCoordinate, Pi.single_eq_of_ne h, h]

theorem Y_herm (i : u.ι) (p : AutomorphicRepresentationsGL.CP E) : ((u.S.Y i).1 p)ᴴ = (u.S.Y i).1 p := by
  have h2 : noncompactMatrixOf (Pi.single i (1 : ℝ)) = (u.S.Y i).1 := by
    simp [noncompactMatrixOf, noncompactCombination, Pi.single_apply, ite_smul]
  have := hermitian_vY_conjTranspose (Pi.single i (1 : ℝ)) p
  rwa [h2] at this

theorem sum_univ_two_complex (f : F2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem ent_re (Y : Matrix F2 F2 ℂ) (h : Yᴴ = Y) : Y 1 0 = (starRingEnd ℂ) (Y 0 1) ∧ (Y 0 0).im = 0 ∧ (Y 1 1).im = 0 := by
  have f := fun a b => congrFun (congrFun h a) b
  simp only [Matrix.conjTranspose_apply] at f
  have f0 := f 0 0
  have f1 := f 1 1
  have f2 := f 0 1
  simp only [Complex.star_def] at f0 f1 f2
  exact ⟨by rw [← f2]; simp, Complex.conj_eq_iff_im.1 f0, Complex.conj_eq_iff_im.1 f1⟩

theorem tr_H (Y : Matrix F2 F2 ℂ) (c : ℝ) (h : Yᴴ = Y) : ((c * (Y * sH).trace.re : ℝ) : ℂ) = 2 * c * matrixTraceCoordinate 0 0 Y := by
  obtain ⟨h1, h2, h3⟩ := ent_re Y h
  have e : (Y * sH).trace = Y 0 0 - Y 1 1 := by
    simp [Matrix.trace, sH, Matrix.mul_apply, sum_univ_two_complex, Matrix.single_apply]
    ring
  rw [e]
  apply Complex.ext <;> simp [matrixTraceCoordinate, h2, h3]
  ring
theorem tr_P (Y : Matrix F2 F2 ℂ) (c : ℝ) (h : Yᴴ = Y) : ((c * (Y * sP).trace.re : ℝ) : ℂ) + Complex.I * ((c * (Y * sQ).trace.re : ℝ) : ℂ) =
    4 * c * matrixTraceCoordinate 0 1 Y ∧ ((c * (Y * sP).trace.re : ℝ) : ℂ) - Complex.I * ((c * (Y * sQ).trace.re : ℝ) : ℂ) = 4 * c * matrixTraceCoordinate 1 0 Y := by
  obtain ⟨h1, h2, h3⟩ := ent_re Y h
  have e : (Y * sP).trace = Y 0 1 + Y 1 0 := by
    simp [Matrix.trace, sP, Matrix.mul_apply, sum_univ_two_complex, Matrix.single_apply]
  have e' : (Y * sQ).trace = Complex.I * (Y 1 0 - Y 0 1) := by
    simp [Matrix.trace, sQ, Matrix.mul_apply, sum_univ_two_complex, Matrix.single_apply]
    try ring
  rw [e, e']
  constructor <;> apply Complex.ext <;> simp [matrixTraceCoordinate, h1] <;> ring

theorem gram : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ p s,
    (∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (w.symm (p, 0, 0)) i = if s = w.symm (p, 0, 0) then 2 * ν else 0) ∧
    (∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (w.symm (p, 0, 1)) i = if s = w.symm (p, 1, 0) then ν else 0) ∧
    (∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (w.symm (p, 1, 0)) i = if s = w.symm (p, 0, 1) then ν else 0) := by
  obtain ⟨c, hc, hn⟩ := u.lie.nrm
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨1 / (4 * c), by simp [hc0], fun p s => ?_⟩
  have hw : ∀ a b, s = w.symm (p, a, b) ↔ w s = (p, a, b) := fun a b => Equiv.eq_symm_apply w
  have g1 := cas hn p sH sH_herm (w s)
  have g2 := cas hn p sP hermitian_sP_conjTranspose (w s)
  have g3 := cas hn p sQ sQ_herm (w s)
  have t1 := fun i => tr_H _ c (Y_herm (u := u) i p)
  have t2 := fun i => (tr_P _ c (Y_herm (u := u) i p)).1
  have t3 := fun i => (tr_P _ c (Y_herm (u := u) i p)).2
  have ga : ∀ i a b, FrameCoordinateMatrix w (w.symm (p, a, b)) i = matrixTraceCoordinate a b ((u.S.Y i).1 p) := fun i a b => by
    simp [Gm_apply, gf_eq_matrixTraceCoordinate]
  refine ⟨?_, ?_, ?_⟩
  · have e : ∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (w.symm (p, 0, 0)) i = (1 / (2 * c)) * gf (w s) (Pi.single p sH : AA E) := by
      rw [g1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [t1, ga, Gm_apply]
      field_simp
    rw [e, vH]
    simp only [hw]
    split_ifs
    · field_simp; norm_num
    · simp
  · have e : ∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (w.symm (p, 0, 1)) i = (1 / (4 * c)) * (gf (w s) (Pi.single p sP : AA E) +
        Complex.I * gf (w s) (Pi.single p sQ : AA E)) := by
      rw [g2, g3, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ga, Gm_apply, ← mul_assoc, ← add_mul, t2]
      field_simp
    rw [e, vP]
    simp only [hw]
    split_ifs <;> simp
  · have e : ∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (w.symm (p, 1, 0)) i = (1 / (4 * c)) * (gf (w s) (Pi.single p sP : AA E) -
        Complex.I * gf (w s) (Pi.single p sQ : AA E)) := by
      rw [g2, g3, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ga, Gm_apply, ← mul_assoc, ← sub_mul, t3]
      field_simp
    rw [e, coordinate_sub_I_mul_eq_ite]
    simp only [hw]
    split_ifs <;> simp
end FockNumberOperators
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

variable (C : Cusps u.S u.Γ (KfTwo E) 1)

variable (u) in
def gZ (W : AA E) : u.S.g := ⟨W, mem_g W⟩

theorem lin_exists {φ : GiTwo E → Finset u.ι → ℂ} (hφ : UnitaryBaseChange.IsLocallySmoothRestriction u.S.toLG φ) (x : GiTwo E) :
    ∃ Lx : AA E →ₗ[ℝ] (Finset u.ι → ℂ), ∀ Z : u.S.g, UnitaryBaseChange.rightLieDerivative₂ u.S.toLG Z φ x = Lx Z.1 := by
  obtain ⟨T, -, -, hT⟩ := hφ.exT x
  exact ⟨T.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (u.S.r x), fun Z => hT Z⟩

theorem exp_sq {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (x : B) (hx : x * x = 0) :
    NormedSpace.exp x = 1 + x := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 : HasSum (fun n => ((Nat.factorial n : ℝ)⁻¹) • x ^ n) (∑ n ∈ ({0, 1} : Finset ℕ), ((Nat.factorial n : ℝ)⁻¹) • x ^ n) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have h2 : 2 ≤ n := by
      by_contra hh
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, pow_two, hx, zero_mul, smul_zero]
  exact (h1.unique h2).trans (by simp)

theorem up_conj (q n : GL (Fin 2) ℂ) (h : q.val 1 0 = 0) (hn : n ∈ UnitriangularSubgroup₂ ℂ) : q * n * q⁻¹ ∈ UnitriangularSubgroup₂ ℂ := by
  obtain ⟨n1, n2, n3⟩ := hn
  have e1 := congrFun (congrFun q.mul_inv 1) 0
  have e2 := congrFun (congrFun q.mul_inv 1) 1
  have e3 := congrFun (congrFun q.mul_inv 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, Matrix.one_apply_eq] at e1 e2 e3
  have e1' : q.val 1 1 * (q⁻¹).val 1 0 = 0 := by simpa using e1
  have hQ : q.val 1 1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at e2; exact zero_ne_one e2
  have hR : (q⁻¹).val 1 0 = 0 := (mul_eq_zero.1 e1').resolve_left hQ
  rw [hR, mul_zero, add_zero] at e3
  have hv : ∀ a b, (q * n * q⁻¹).val a b = ∑ c, (∑ d, q.val a d * n.val d c) * (q⁻¹).val c b := by
    intro a b
    simp [Units.val_mul, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]; clear hv; generalize (q⁻¹).val = R at *; simp [Fin.sum_univ_two, h, hR, n1, n3]
  · rw [hv]; clear hv; generalize (q⁻¹).val = R at *; simp [Fin.sum_univ_two, hR, n1, n2, e3]
  · rw [hv]; clear hv; generalize (q⁻¹).val = R at *; simpa [Fin.sum_univ_two, h, n1, n3] using e2

theorem nil_zero (hC : u.IsCuspGL2 C) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    {q : GiTwo E} (hq : q ∈ (C.par 0).P) (y : GLTwoFiniteAdelic E) (Z : u.S.g)
    (hZ : ∀ i, Z.1 i 0 0 = 0 ∧ Z.1 i 1 0 = 0 ∧ Z.1 i 1 1 = 0) : dRight u.S Z c (q, y) = 0 := by
  have hsq : Z.1 * Z.1 = 0 := by
    funext i
    ext a b
    obtain ⟨h1, h2, h3⟩ := hZ i
    rw [Pi.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
    all_goals simp [h1, h2, h3]
  have hr : ∀ t : ℝ, u.S.r (u.S.ex Z t) = 1 + t • Z.1 := fun t => by
    rw [u.S.toLG.r_ex, exp_sq]
    rw [smul_mul_smul_comm, hsq, smul_zero]
  have hU : ∀ t i, (u.S.ex Z t i) ∈ UnitriangularSubgroup₂ ℂ := fun t i => by
    have e : (u.S.ex Z t i).val = (1 : Matrix F2 F2 ℂ) + t • Z.1 i := (u.r _ _).symm.trans (congrFun (hr t) i)
    obtain ⟨h1, h2, h3⟩ := hZ i
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; simp [h2]
    · rw [e]; simp [h1]
    · rw [e]; simp [h3]
  have hP := (hC.par _).1 hq
  have hN : ∀ t, ((q * u.S.ex Z t * q⁻¹, 1) : ArchimedeanTimesFiniteGL2 E) ∈ AdelicUnipotentSubgroup E := fun t => by
    refine Subgroup.mem_prod.2 ⟨?_, one_mem _⟩
    intro i _
    exact up_conj (q i) _ (hP i) (hU t i)
  have hk : ∀ t, c (q * u.S.ex Z t, y) = c (q, y) := fun t => by
    have := hc.1.inv _ (NH_le_GI C (hN t)) (q, y)
    rw [← this]
    congr 1
    exact Prod.ext (by show _ = q * u.S.ex Z t * q⁻¹ * q; group) (one_mul _).symm
  show deriv (fun t => c (q * u.S.ex Z t, y)) 0 = 0
  simp [hk]

def dG (α β : AutomorphicRepresentationsGL.CP E → ℂ) : AA E := fun i => Matrix.diagonal ![α i, β i]

theorem r_exp_diag_eq_diagonal_exp (α β : AutomorphicRepresentationsGL.CP E → ℂ) (t : ℝ) (i) : u.S.r (u.S.ex (gZ u (dG α β)) t) i =
    Matrix.diagonal ![Complex.exp (t * α i), Complex.exp (t * β i)] := by
  rw [u.S.toLG.r_ex]
  have h1 : (t • (gZ u (dG α β)).1) i = Matrix.diagonal ![(t : ℂ) * α i, t * β i] := by
    ext b c; fin_cases b <;> fin_cases c <;> simp [gZ, dG]
  rw [Pi.coe_exp, h1]
  refine (Matrix.exp_diagonal _).trans ?_
  congr 1
  funext b
  fin_cases b <;> simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem basic_form_mul_center {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hb : u.z.Bas c) {x : GiTwo E} (hx : x ∈ u.z.CentralFlowSubgroup) :
    ∀ (v : GiTwo E) y, c (v * x, y) = c (v, y) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, t, rfl⟩ := hx
    exact fun v y => (hb j (v, y)).2 t
  | one => simp
  | mul a b _ _ ha hb' => exact fun v y => by rw [← mul_assoc, hb', ha]
  | inv a _ ha => exact fun v y => by rw [← ha (v * a⁻¹) y, inv_mul_cancel_right]

theorem cen_zero {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hb : u.z.Bas c) (β : AutomorphicRepresentationsGL.CP E → ℝ) (x : GiTwo E) (y : GLTwoFiniteAdelic E) :
    dRight u.S (gZ u (dG (fun i => (β i : ℂ)) fun i => (β i : ℂ))) c (x, y) = 0 := by
  have hk : ∀ t : ℝ, c (x * u.S.ex (gZ u (dG (fun i => (β i : ℂ)) fun i => (β i : ℂ))) t, y) = c (x, y) := fun t => by
    refine basic_form_mul_center hb ((u.zc _).2 fun i => ⟨Real.exp (t * β i), Real.exp_pos _, ?_⟩) x y
    have := (u.r _ _).symm.trans (r_exp_diag_eq_diagonal_exp (u := u) (fun i => (β i : ℂ)) (fun i => (β i : ℂ)) t i)
    rw [this]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
  show deriv (fun t => c (x * u.S.ex (gZ u (dG (fun i => (β i : ℂ)) fun i => (β i : ℂ))) t, y)) 0 = 0
  simp [hk]
end FockNumberOperators
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

variable (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2)

theorem skew_eq {Γ : Subgroup (ArchimedeanTimesFiniteGL2 E)} {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S Γ L c)
    {x : GiTwo E} {y : GLTwoFiniteAdelic E} {Lx : AA E →ₗ[ℝ] (Finset u.ι → ℂ)}
    (hLx : ∀ Z : u.S.g, dRight u.S Z c (x, y) = Lx Z.1) {X : AA E} (hX : InCompactLieAlgebra₂ u.S X) :
    ∃ D : Matrix u.ι u.ι ℝ, (∀ j, ∑ i, D i j • (u.S.Y i).1 = X * (u.S.Y j).1 - (u.S.Y j).1 * X) ∧
      Lx X = -(complexify₂ (dLam D) *ᵥ c (x, y)) := by
  obtain ⟨a, rfl⟩ := hX
  refine ⟨∑ b, a b • u.S.c b, fun j => ?_, ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, u.S.brXY, Finset.smul_sum]
    simp only [smul_smul]
  · have e1 : ∀ b, Lx (u.S.X b).1 = -(complexify₂ (dLam (u.S.c b)) *ᵥ c (x, y)) := fun b => by
      rw [← hLx]
      exact DifferentialSquareZero.dR_compactGenerator_eq_neg hc b x y
    have e2 : complexify₂ (dLam (∑ b, a b • u.S.c b)) = ∑ b, (a b : ℂ) • complexify₂ (dLam (u.S.c b)) := by
      simp only [complexify₂, dLam_map_ofReal]
      have : (∑ b, a b • u.S.c b).map Complex.ofReal = ∑ b, (a b : ℂ) • (u.S.c b).map Complex.ofReal := by
        ext i j; simp [Matrix.sum_apply]
      rw [this, ← exteriorDerivationLinear_apply, map_sum]
      simp only [map_smul, exteriorDerivationLinear_apply]
    rw [map_sum, e2, Matrix.sum_mulVec, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, e1, Matrix.smul_mulVec]
    funext P
    simp

theorem hatK {G F : Matrix u.ι u.ι ℂ} (hGF : G * F = 1) (hFG : F * G = 1) {M : Matrix u.ι u.ι ℂ} {D : Matrix u.ι u.ι ℝ}
    (h : G * D.map Complex.ofReal = M * G) (v : Finset u.ι → ℂ) :
    Lam G *ᵥ (complexify₂ (dLam D) *ᵥ v) = dLam M *ᵥ (Lam G *ᵥ v) := by
  have e : G * D.map Complex.ofReal * F = M := by rw [h, mul_assoc, hGF, mul_one]
  have e2 : complexify₂ (dLam D) = dLam (D.map Complex.ofReal) := dLam_map_ofReal D
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e2, Lam_dLam hFG, e]

theorem G_ad {X : AA E} {M : Matrix u.ι u.ι ℂ} {D : Matrix u.ι u.ι ℝ}
    (h1 : ∀ W r, gf (w r) (X * W - W * X) = ∑ s, M r s * gf (w s) W)
    (h2 : ∀ j, ∑ i, D i j • (u.S.Y i).1 = X * (u.S.Y j).1 - (u.S.Y j).1 * X) :
    FrameCoordinateMatrix w * D.map Complex.ofReal = M * FrameCoordinateMatrix w := by
  ext r j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Gm_apply, Matrix.map_apply]
  rw [← h1, ← h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul, mul_comm]

variable (p : AutomorphicRepresentationsGL.CP E)
def hh : u.ι := w.symm (p, 0, 0)
def pp : u.ι := w.symm (p, 1, 0)
def mm : u.ι := w.symm (p, 0, 1)
def UpperNilpotentActionMatrix : Matrix u.ι u.ι ℂ := (2 : ℂ) • Matrix.single (hh w p) (pp w p) 1 - Matrix.single (mm w p) (hh w p) 1
def LowerNilpotentActionMatrix : Matrix u.ι u.ι ℂ := Matrix.single (pp w p) (hh w p) 1 - (2 : ℂ) • Matrix.single (hh w p) (mm w p) 1
def Mrt : Matrix u.ι u.ι ℂ := Complex.I • Matrix.single (mm w p) (mm w p) 1 - Complex.I • Matrix.single (pp w p) (pp w p) 1

theorem f2c : ∀ a : F2, a = 0 ∨ a = 1 := by decide

theorem sum_single_one_mul {ν : Type} [Fintype ν] [DecidableEq ν] (i j r : ν) (f : ν → ℂ) :
    ∑ s, (Matrix.single i j (1 : ℂ)) r s * f s = if r = i then f j else 0 := by
  simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
  by_cases h : i = r
  · subst h; simp
  · simp [h, Ne.symm h]

theorem ad0 (α β : ℂ) (W : Matrix F2 F2 ℂ) :
    matrixTraceCoordinate 0 0 ((Matrix.single 0 1 α + Matrix.single 1 0 β) * W - W * (Matrix.single 0 1 α + Matrix.single 1 0 β)) =
      α * (2 * matrixTraceCoordinate 1 0 W) - β * (2 * matrixTraceCoordinate 0 1 W) ∧
    matrixTraceCoordinate 1 1 ((Matrix.single 0 1 α + Matrix.single 1 0 β) * W - W * (Matrix.single 0 1 α + Matrix.single 1 0 β)) = 0 ∧
    matrixTraceCoordinate 1 0 ((Matrix.single 0 1 α + Matrix.single 1 0 β) * W - W * (Matrix.single 0 1 α + Matrix.single 1 0 β)) = β * matrixTraceCoordinate 0 0 W ∧
    matrixTraceCoordinate 0 1 ((Matrix.single 0 1 α + Matrix.single 1 0 β) * W - W * (Matrix.single 0 1 α + Matrix.single 1 0 β)) = -(α * matrixTraceCoordinate 0 0 W) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matrixTraceCoordinate, Matrix.mul_apply, sum_univ_two_complex, Matrix.single_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring

theorem rt0 (W : Matrix F2 F2 ℂ) :
    matrixTraceCoordinate 0 0 (Matrix.single 0 0 Complex.I * W - W * Matrix.single 0 0 Complex.I) = 0 ∧
    matrixTraceCoordinate 1 1 (Matrix.single 0 0 Complex.I * W - W * Matrix.single 0 0 Complex.I) = 0 ∧
    matrixTraceCoordinate 1 0 (Matrix.single 0 0 Complex.I * W - W * Matrix.single 0 0 Complex.I) = -(Complex.I * matrixTraceCoordinate 1 0 W) ∧
    matrixTraceCoordinate 0 1 (Matrix.single 0 0 Complex.I * W - W * Matrix.single 0 0 Complex.I) = Complex.I * matrixTraceCoordinate 0 1 W := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matrixTraceCoordinate, Matrix.mul_apply, sum_univ_two_complex, Matrix.single_apply, Matrix.sub_apply] <;> ring

theorem ad_hat (α β : ℂ) (W : AA E) (r : u.ι) :
    gf (w r) ((Pi.single p (Matrix.single 0 1 α + Matrix.single 1 0 β) : AA E) * W - W * (Pi.single p (Matrix.single 0 1 α + Matrix.single 1 0 β) : AA E)) =
      ∑ s, (α • UpperNilpotentActionMatrix w p + β • LowerNilpotentActionMatrix w p) r s * gf (w s) W := by
  have e : ∑ s, (α • UpperNilpotentActionMatrix w p + β • LowerNilpotentActionMatrix w p) r s * gf (w s) W =
      α * (2 * (if r = hh w p then gf (w (pp w p)) W else 0) - (if r = mm w p then gf (w (hh w p)) W else 0)) +
      β * ((if r = pp w p then gf (w (hh w p)) W else 0) - 2 * (if r = hh w p then gf (w (mm w p)) W else 0)) := by
    simp only [UpperNilpotentActionMatrix, LowerNilpotentActionMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, add_mul, sub_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_single_one_mul]
  rw [e]
  obtain ⟨q, a, b, rfl⟩ : ∃ q a b, r = w.symm (q, a, b) := ⟨_, _, _, ((w.symm_apply_apply r).symm)⟩
  simp only [hh, mm, pp, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, gf_eq_matrixTraceCoordinate]
  by_cases hq : q = p
  · subst hq
    obtain ⟨t1, t2, t3, t4⟩ := ad0 α β (W q)
    have ev : ∀ a b, matrixTraceCoordinate a b (((Pi.single q (Matrix.single 0 1 α + Matrix.single 1 0 β) : AA E) * W - W * (Pi.single q (Matrix.single 0 1 α + Matrix.single 1 0 β) : AA E)) q) =
        matrixTraceCoordinate a b ((Matrix.single 0 1 α + Matrix.single 1 0 β) * W q - W q * (Matrix.single 0 1 α + Matrix.single 1 0 β)) := fun a b => by
      simp [Pi.sub_apply, Pi.mul_apply]
    rw [ev]
    rcases f2c a with rfl | rfl
    all_goals rcases f2c b with rfl | rfl
    · simp [t1]; ring
    · simp [t4]
    · simp [t3]
    · simp [t2]
  · have ev : ((Pi.single p (Matrix.single 0 1 α + Matrix.single 1 0 β) : AA E) * W - W * (Pi.single p (Matrix.single 0 1 α + Matrix.single 1 0 β) : AA E)) q = 0 := by
      simp [Pi.sub_apply, Pi.mul_apply, Pi.single_eq_of_ne hq]
    rw [ev]
    simp [matrixTraceCoordinate, hq]

theorem rot_hat (W : AA E) (r : u.ι) :
    gf (w r) ((Pi.single p (Matrix.single 0 0 Complex.I) : AA E) * W - W * (Pi.single p (Matrix.single 0 0 Complex.I) : AA E)) =
      ∑ s, (Mrt w p) r s * gf (w s) W := by
  have e : ∑ s, (Mrt w p) r s * gf (w s) W = Complex.I * ((if r = mm w p then gf (w (mm w p)) W else 0) - (if r = pp w p then gf (w (pp w p)) W else 0)) := by
    simp only [Mrt, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_single_one_mul]
    ring
  rw [e]
  obtain ⟨q, a, b, rfl⟩ : ∃ q a b, r = w.symm (q, a, b) := ⟨_, _, _, ((w.symm_apply_apply r).symm)⟩
  simp only [mm, pp, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, gf_eq_matrixTraceCoordinate]
  by_cases hq : q = p
  · subst hq
    obtain ⟨t1, t2, t3, t4⟩ := rt0 (W q)
    have ev : ∀ a b, matrixTraceCoordinate a b (((Pi.single q (Matrix.single 0 0 Complex.I) : AA E) * W - W * (Pi.single q (Matrix.single 0 0 Complex.I) : AA E)) q) =
        matrixTraceCoordinate a b (Matrix.single 0 0 Complex.I * W q - W q * Matrix.single 0 0 Complex.I) := fun a b => by
      simp [Pi.sub_apply, Pi.mul_apply]
    rw [ev]
    rcases f2c a with rfl | rfl
    all_goals rcases f2c b with rfl | rfl
    · simp [t1]
    · simp [t4]
    · simp [t3]
    · simp [t2]
  · have ev : ((Pi.single p (Matrix.single 0 0 Complex.I) : AA E) * W - W * (Pi.single p (Matrix.single 0 0 Complex.I) : AA E)) q = 0 := by
      simp [Pi.sub_apply, Pi.mul_apply, Pi.single_eq_of_ne hq]
    rw [ev]
    simp [matrixTraceCoordinate, hq]
end FockNumberOperators
end LocallySymmetricDeRham
end
end
