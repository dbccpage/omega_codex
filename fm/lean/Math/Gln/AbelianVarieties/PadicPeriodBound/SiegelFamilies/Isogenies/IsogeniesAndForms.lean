import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogenySpecialisation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.BasePointFreeTuples
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.QuadraticFunctions
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.NullValueDependence

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {τ τ' : Fin n → ℂ} {φ : Mx g ℤ}

def kk (Φ : Raw K₀ n g) (τ : Fin n → ℂ) (x : Fin (g + g) → ℂ) : Φ.ι → ℂ := fun i => Φ.Ψ i x τ 0
def ex (Φ : Raw K₀ n g) (τ : Fin n → ℂ) (x : Fin (g + g) → ℂ) : ℂ := exp (-((Φ.η τ *ᵥ x) ⬝ᵥ (Φ.P τ *ᵥ x)) / 2)
lemma ex_ne (x) : ex Φ τ x ≠ 0 := exp_ne_zero _
lemma normalisedTheta_eq_factor_mul_theta (x i) : kk Φ τ x i = ex Φ τ x * Φ.θ i τ (Φ.P τ *ᵥ x) := by
  simp only [kk, ex, Raw.Ψ, add_zero, dotProduct_smul, smul_eq_mul]
  congr 2; ring
lemma twistedTheta_zero (i) : kk Φ τ 0 i = Φ.θ i τ 0 := by simp [normalisedTheta_eq_factor_mul_theta, ex]
lemma eval_twistedTheta_of_isHomogeneous {H : MP Φ.ι ℂ} {e} (h : H.IsHomogeneous e) (x) : eval (kk Φ τ x) H = ex Φ τ x ^ e * frm Φ τ H (Φ.P τ *ᵥ x) := by
  rw [show kk Φ τ x = ex Φ τ x • fun i => Φ.θ i τ (Φ.P τ *ᵥ x) from funext (normalisedTheta_eq_factor_mul_theta x), D.eval_smul h]; rfl
lemma toComplex_realFraction_eq (N : ℕ) (m : Fin (g + g) → ℤ) : rc (rr N m) = rq N m := by funext i; simp [rc, rr, rq]
lemma complexify_mulVec_rationalPoint (φ : Mx g ℤ) (N : ℕ) (m) : cm φ *ᵥ rq N (8 • m) = rq N (8 • φ *ᵥ m) := by
  funext i; simp [rq, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, mul_left_comm, mul_div_assoc]
lemma cm_rc (φ : Mx g ℤ) (x) : cm φ *ᵥ rc x = rc (qr (zq φ) *ᵥ x) := by
  funext i; simp [rc, qr, zq, mulVec, dotProduct]
lemma th_d (hF : Φ.Fam l) (h : τ ∈ Φ.T) (i) : Differentiable ℂ (Φ.θ i τ) := fun z => (function_is_analytic hF h i z).differentiableAt
lemma frm_d (hF : Φ.Fam l) (h : τ ∈ Φ.T) (H : MP Φ.ι ℂ) : Differentiable ℂ (frm Φ τ H) := by
  unfold frm
  induction H using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (th_d hF h i)
lemma mv_d {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) : Differentiable ℂ fun v : Fin b → ℂ => A *ᵥ v :=
  (LinearMap.toContinuousLinearMap A.mulVecLin).differentiable
lemma rc_c : Continuous (rc : Vr g → _) := by unfold rc; fun_prop
lemma continuous_twistedTheta (hF : Φ.Fam l) (h : τ ∈ Φ.T) : Continuous (kk Φ τ) := continuous_pi fun i => by
  rw [show (fun x => kk Φ τ x i) = _ from funext fun x => normalisedTheta_eq_factor_mul_theta x i]
  exact Continuous.mul (by unfold ex; fun_prop) ((th_d hF h i).comp (mv_d _)).continuous
lemma th_nz (hF : Φ.Fam l) (h : τ ∈ Φ.T) (v) : ∃ i, Φ.θ i τ v ≠ 0 := by
  obtain ⟨Θ, -, -, -, -, hθ⟩ := hF.klein τ h
  simpa only [hθ] using Θ.nz v
lemma theta_map_immersion (hF : Φ.Fam l) (h : τ ∈ Φ.T) {v} (a : ℂ) (k : ∀ i, fderiv ℂ (Φ.θ i τ) 0 v = a * Φ.θ i τ 0) : v = 0 := by
  obtain ⟨Θ, -, -, -, -, hθ⟩ := hF.klein τ h
  exact Θ.imm 0 v a (by simpa only [hθ] using k)

lemma exists_tendsto_power_torsion_point (hl : 1 < l) (x : Vr g) : ∃ m : ℕ → Fin (g + g) → ℤ, Tendsto (fun a => rr (l ^ a) (8 • m a)) atTop (𝓝 x) := by
  refine ⟨fun a i => ⌊x i / 8 * (l : ℝ) ^ a⌋, tendsto_pi_nhds.2 fun i => ?_⟩
  have h1 : Tendsto (fun a : ℕ => x i - 8 * ((l : ℝ) ^ a)⁻¹) atTop (𝓝 (x i - 8 * 0)) :=
    tendsto_const_nhds.sub (Tendsto.const_mul _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hl)).inv_tendsto_atTop)
  rw [mul_zero, sub_zero] at h1
  have h0 : ∀ a : ℕ, (0 : ℝ) < (l : ℝ) ^ a := fun a => pow_pos (by exact_mod_cast one_pos.trans hl) a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun a => ?_) fun a => ?_
  all_goals
    have h2 := Int.floor_le (x i / 8 * (l : ℝ) ^ a)
    have h3 := Int.lt_floor_add_one (x i / 8 * (l : ℝ) ^ a)
    simp only [rr, Pi.smul_apply, nsmul_eq_mul]
    push_cast
  · rw [le_div_iff₀ (h0 a), sub_mul, mul_assoc, inv_mul_cancel₀ (h0 a).ne']; linarith
  · rw [div_le_iff₀ (h0 a)]; linarith
lemma continuous_ext_of_torsion_points (hl : 1 < l) {X : Type} [TopologicalSpace X] [T2Space X] {f f' : (Fin (g + g) → ℂ) → X} (h : Continuous f) (h' : Continuous f')
    (e : ∀ a m, f (rq (l ^ a) (8 • m)) = f' (rq (l ^ a) (8 • m))) (x : Vr g) : f (rc x) = f' (rc x) := by
  obtain ⟨m, hm⟩ := exists_tendsto_power_torsion_point hl x
  refine tendsto_nhds_unique (((h.comp rc_c).tendsto x).comp hm) ((((h'.comp rc_c).tendsto x).comp hm).congr fun a => ?_)
  simp only [Function.comp, toComplex_realFraction_eq, e]

lemma complexMatrix_mulVec_intCast_nsmul (φ : Mx g ℤ) (r : ℕ) (m) : cm φ *ᵥ zc (r • m) = zc (r • φ *ᵥ m) := by
  rw [← mulVec_smul]
  exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) φ (r • m) i).symm
lemma mem_thetaSpace_iff_automorphyType {z f} {e : ℕ} : f ∈ Th Φ z e ↔ IsEntireWithFactor (Φ.P z) (e • Φ.η z) f := by rw [mem_thetaSpace_iff_hasType, Nat.cast_smul_eq_nsmul]
lemma isEntireWithFactor_pow {P M : HalfPeriodMatrix g} {f} (h : IsEntireWithFactor P M f) (k : ℕ) : IsEntireWithFactor P (k • M) (f ^ k) := by
  induction k with
  | zero => exact ⟨by rw [pow_zero]; exact differentiable_const _, by simp⟩
  | succ k ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
lemma automorphyType_comp_mulVec {P P' M : HalfPeriodMatrix g} {f} {a : Mat ℂ g} (h : IsEntireWithFactor P' M f) (k : P' * cm φ = a * P) : IsEntireWithFactor P (aᵀ * M * cm φ) fun v => f (a *ᵥ v) := by
  refine ⟨h.1.comp (mv_d a), fun m v => ?_⟩
  have av : ∀ r : ℕ, a *ᵥ (v + P *ᵥ zc (r • m)) = a *ᵥ v + P' *ᵥ zc (r • φ *ᵥ m) := fun r => by
    rw [mulVec_add, mulVec_mulVec, ← k, ← mulVec_mulVec, complexMatrix_mulVec_intCast_nsmul]
  show f _ = _ * f _
  rw [av, h.2, ← av, ← mulVec_mulVec, ← mulVec_mulVec, complexMatrix_mulVec_intCast_nsmul, mulVec_transpose, ← dotProduct_mulVec]
lemma lm_comp {P P' M : HalfPeriodMatrix g} {B} {a : Mat ℂ g} (h : FactorMatrixRelation P' M B) (k : P' * cm φ = a * P) : FactorMatrixRelation P (aᵀ * M * cm φ) (φᵀ * B * φ) := by
  have k' : Pᵀ * (aᵀ * (M * cm φ)) = (cm φ)ᵀ * (P'ᵀ * (M * cm φ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (cm φ)ᵀ, ← transpose_mul, ← transpose_mul, k]
  rw [FactorMatrixRelation, map_mul, map_mul, complexify_matrix_transpose, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, k', k]
lemma automorphyType_exp_quadratic {P : HalfPeriodMatrix g} {Q : Mat ℂ g} (s : Qᵀ = Q) : IsEntireWithFactor P (Q * P) fun v => exp (v ⬝ᵥ Q *ᵥ v / 2) := by
  refine ⟨by simp only [mulVec, dotProduct]; fun_prop, fun m v => ?_⟩
  have e : zc (4 • m) = (2 : ℂ) • zc (2 • m) := by funext j; simp [zc]; ring
  show exp _ = _ * exp _
  rw [← mulVec_mulVec, e, mulVec_smul, ← exp_add]
  generalize P *ᵥ zc (2 • m) = w
  have t : w ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, s, dotProduct_comm]
  have u : ∀ x, (Q *ᵥ w) ⬝ᵥ x = x ⬝ᵥ Q *ᵥ w := fun x => dotProduct_comm _ _
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, t, u]
  congr 1
  ring

theorem forms [Fact l.Prime] (hH : HeatRow) (hP : SpanRow) (hS : Std Φ Z c) (hF : Φ.Fam l) (h : τ ∈ Φ.T) (h' : τ' ∈ Φ.T) (k : Hom Φ τ τ' φ) {μ d r : ℕ}
    (hμ : φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g) (hr : μ + d = 2 ^ r) (i o) :
    ∃ H : MP Φ.ι ℂ, H.IsHomogeneous (2 ^ r) ∧ ∀ x, eval (kk Φ τ x) H = kk Φ τ' (cm φ *ᵥ x) i * kk Φ τ x o ^ d := by
  obtain ⟨a, k⟩ := k
  replace k : Φ.P τ' * cm φ = a * Φ.P τ := k
  have t : ∀ y ∈ Φ.T, ∀ i, IsEntireWithFactor (Φ.P y) (Φ.η y) (Φ.θ i y) := fun y hy i => by
    simpa using mem_thetaSpace_iff_automorphyType.1 ((hH K₀ n g Φ Z c l hS hF).1 y hy i)
  have l0 := lm_of hS hF h
  obtain ⟨R, -, -, hR, -⟩ := l0.inv
  have l1 := lm_comp (lm_of hS hF h') k
  obtain ⟨N, hN⟩ : ∃ N, N = μ • Φ.η τ - aᵀ * Φ.η τ' * cm φ := ⟨_, rfl⟩
  have l2 : (Φ.P τ)ᵀ * N = Nᵀ * Φ.P τ := by
    rw [FactorMatrixRelation, hμ, map_nsmul, smul_comm, ← l0] at l1
    rw [hN, transpose_sub, transpose_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, sub_eq_sub_iff_sub_eq_sub, l1, smul_sub]
  have e : N = (N * R)ᵀ * Φ.P τ := by
    rw [transpose_mul, Matrix.mul_assoc, ← l2, ← Matrix.mul_assoc, ← transpose_mul, hR, transpose_one, Matrix.one_mul]
  have s : (N * R)ᵀ = N * R := by conv_rhs => rw [e, Matrix.mul_assoc, hR, mul_one]
  rw [s] at e
  have := ((automorphyType_exp_quadratic s).mul (automorphyType_comp_mulVec (t _ h' i) k)).mul (isEntireWithFactor_pow (t _ h o) d)
  rw [← e, show N + aᵀ * Φ.η τ' * cm φ + d • Φ.η τ = 2 ^ r • Φ.η τ by rw [hN, sub_add_cancel, ← add_nsmul, hr], ← mem_thetaSpace_iff_automorphyType,
    hP K₀ n g Φ Z c l hS hF τ h r] at this
  obtain ⟨H, h1, h2⟩ := this
  refine ⟨H, h1, fun x => ?_⟩
  have e1 : Φ.P τ' *ᵥ cm φ *ᵥ x = a *ᵥ Φ.P τ *ᵥ x := by rw [mulVec_mulVec, k, mulVec_mulVec]
  have e2 : ex Φ τ x ^ μ * exp (Φ.P τ *ᵥ x ⬝ᵥ (N * R) *ᵥ Φ.P τ *ᵥ x / 2) = ex Φ τ' (cm φ *ᵥ x) := by
    rw [ex, ex, ← exp_nat_mul, ← exp_add, e1, mulVec_mulVec _ (N * R), ← e, hN, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_transpose, dotProduct_comm (Φ.P τ *ᵥ x), sub_dotProduct, smul_dotProduct, ← dotProduct_mulVec, nsmul_eq_mul]
    congr 1; ring
  rw [eval_twistedTheta_of_isHomogeneous h1, h2, normalisedTheta_eq_factor_mul_theta, normalisedTheta_eq_factor_mul_theta, e1, ← e2, ← hr]
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

theorem hom_of (hS : Std Φ Z c) (hF : Φ.Fam l) (h : τ ∈ Φ.T) (h' : τ' ∈ Φ.T) (G : Φ.ι → (Fin g → ℂ) → ℂ) (d : ∀ i, Differentiable ℂ (G i)) {a : ℂ} (ha : a ≠ 0)
    (h0 : ∀ i, G i 0 = a * Φ.θ i τ' 0) (e : ∀ i j (x : Vr g), G i (Φ.P τ *ᵥ rc x) * Φ.θ j τ' (Φ.P τ' *ᵥ cm φ *ᵥ rc x) =
      G j (Φ.P τ *ᵥ rc x) * Φ.θ i τ' (Φ.P τ' *ᵥ cm φ *ᵥ rc x)) : Hom Φ τ τ' φ := by
  obtain ⟨R, -, -, hR, -⟩ := (lm_of hS hF h).inv
  obtain ⟨i, hi⟩ := th_nz hF h' 0
  have key : ∀ v, Φ.P τ *ᵥ v = 0 → Φ.P τ' *ᵥ cm φ *ᵥ v = 0 := fun v hv => by
    refine theta_map_immersion hF h' (fderiv ℂ (Φ.θ i τ') 0 (Φ.P τ' *ᵥ cm φ *ᵥ v) / Φ.θ i τ' 0) fun j => ?_
    let f := fun x => G i (Φ.P τ *ᵥ x) * Φ.θ j τ' (Φ.P τ' *ᵥ cm φ *ᵥ x) - G j (Φ.P τ *ᵥ x) * Φ.θ i τ' (Φ.P τ' *ᵥ cm φ *ᵥ x)
    have df : Differentiable ℂ f := (((d i).comp (mv_d _)).mul ((th_d hF h' j).comp ((mv_d _).comp (mv_d _)))).sub
      (((d j).comp (mv_d _)).mul ((th_d hF h' i).comp ((mv_d _).comp (mv_d _))))
    have ln : ∀ {m : ℕ} {F : (Fin m → ℂ) → ℂ}, Differentiable ℂ F → ∀ w, HasDerivAt (fun t : ℂ => F (t • w)) (fderiv ℂ F 0 w) 0 := fun dF w => by
      have := (dF ((0 : ℂ) • w)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℂ)).smul_const w)
      rwa [zero_smul, one_smul] at this
    have h1 : fderiv ℂ f 0 v = 0 := by
      rw [pi_eq_sum_univ' v, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h2 := (show HasDerivAt _ _ ((0 : ℝ) : ℂ) from ln df (Pi.single k 1)).comp_ofReal
      have h3 : (fun t : ℝ => f ((t : ℂ) • Pi.single k 1)) = fun _ => 0 := funext fun t => by
        rw [show (t : ℂ) • (Pi.single k 1 : Fin (g + g) → ℂ) = rc (Pi.single k t) from funext fun s => by
          by_cases q : s = k <;> simp [rc, q]]
        exact sub_eq_zero.2 (e i j _)
      rw [h3] at h2
      rw [map_smul, h2.unique (hasDerivAt_const _ _), smul_zero]
    have h2 := ln df v
    simp only [f, mulVec_smul, hv, smul_zero] at h2
    have h3 := h1.symm.trans (h2.unique (((ln (th_d hF h' j) _).const_mul _).sub ((ln (th_d hF h' i) _).const_mul _)))
    rw [h0, h0] at h3
    field_simp
    exact mul_left_cancel₀ ha (by linear_combination -h3)
  refine ⟨Φ.P τ' * cm φ * R, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := key (v - R *ᵥ Φ.P τ *ᵥ v) (by rw [mulVec_sub, mulVec_mulVec, hR, one_mulVec, sub_self])
  rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
  simp only [toLin'_apply, ← mulVec_mulVec]
  exact (mulVec_mulVec _ _ _).symm.trans this

end MumfordTateTateForms.LG.LevelRing.P
