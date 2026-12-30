import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.Statements
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.UnitaryCartanBases
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
theorem hS (s : Fin N → ℤˣ) : UnitaryWhittaker.IsHermitianInvolution (sgM s) := UnitaryBaseChange.IndefiniteUnitarySymmetricSpace.hS s
def mu (s : Fin N → ℤˣ) : Measure (UnitaryWhittaker.UC (sgM s)) := Measure.haar
instance : (mu s).IsHaarMeasure := by unfold mu; infer_instance
instance : (mu s).IsMulRightInvariant := (UnitaryWhittaker.stVol _ _ (hS s)).2.1 _ inferInstance
variable {S : Sym (UnitaryWhittaker.UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ}
def lI (s : Fin N → ℤˣ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] (Fin N → Fin N → ℂ) where
  toFun M := fun i j => (sgM s * Mᴴ * sgM s) i j
  map_add' M M' := by ext i j; simp only [conjTranspose_add, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c M := by
    ext i j
    simp only [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem smooth_of_kFinite (hr : ∀ x, S.r x = UnitaryWhittaker.mat x) (Y : SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM s))) {u} (hu : UnitaryWhittaker.IsKFiniteVector₃ (ur Y) u) : u ∈ SmoothVectors₄ S (ur Y) := by
  obtain ⟨α, a, ha, hα, hc, -, -, hi⟩ := UnitaryWhittaker.unitaryGroup_kFinite_fixed_by_testFunction (hS s) (mu s) inferInstance Y Unit (fun _ => u) (fun _ => hu) _ Filter.univ_mem
  have e : ∀ g, a (lI s (S.r g)) = α g⁻¹ := fun g => by
    rw [hα g⁻¹]; congr 1; ext i j; simp only [lI, hr, UnitaryWhittaker.mat_inv (hS s)]; rfl
  have ht : S.Test fun M => a (lI s M) := ⟨ha.comp (LinearMap.toContinuousLinearMap (lI s)).contDiff, by
    simp only [e]; exact hc.comp_homeomorph (Homeomorph.inv _)⟩
  have := garding_mem_smooth (π := ur Y) (mu s) ht u
  have h2 : gardingVector S (ur Y) (mu s) (fun M => a (lI s M)) u = u := by
    have : (mu s).IsInvInvariant := SymplecticTransfer.haar_inv_of_right _
    rw [gardingVector]
    simp only [e]
    exact (integral_inv_eq_self (fun g => α g • (ur Y).ρ g u) (mu s)).trans (hi ())
  rwa [h2] at this
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {π : UnitaryContinuousRep (UC (sgM s))} (d : Diff π)
theorem eig_exp {Z γ} (h : IsOneParameterSubgroup₂ Z γ) (v : d.D) {z : ℂ} (e : d.L Z v = z • v) (t : ℝ) :
    π.ρ (γ t) v.1 = Complex.exp (z * t) • v.1 := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-z * t) • π.ρ (γ t) v.1) 0 t := fun t => by
    have h1 := L_der d h v t
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-z * t)) (Complex.exp (-z * t) * (-z * 1)) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul (-z)).congr_deriv (by simp)).cexp
    refine (h2.smul h1).congr_deriv ?_
    rw [e]
    simp only [Submodule.coe_smul, map_smul, smul_smul]
    rw [← add_smul]
    have : Complex.exp (-z * t) * z + Complex.exp (-z * t) * (-z * 1) = 0 := by ring
    rw [this, zero_smul]
  have := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t 0
  have h0 : γ 0 = 1 := h.zero
  simp only [h0, π.one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at this
  have e2 := congrArg (Complex.exp (z * t) • ·) this
  simp only [smul_smul, ← Complex.exp_add] at e2
  rwa [show z * t + -z * t = 0 by ring, Complex.exp_zero, one_smul] at e2
theorem sgM_mul_single (a b : Fin N) (z : ℂ) : sgM s * single a b z = ((s a : ℤ) : ℂ) • single a b z := by
  ext c e; simp only [sgM, diagonal_mul, single_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.1]
  · simp
theorem single_mul_sgM (a b : Fin N) (z : ℂ) : single a b z * sgM s = ((s b : ℤ) : ℂ) • single a b z := by
  ext c e; simp only [sgM, mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.2, mul_comm]
  · simp
theorem sq_s (a : Fin N) : ((s a : ℤ) : ℂ) * ((s a : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
theorem s_mul (a b : Fin N) : ((s a : ℤ) : ℂ) * ((s b : ℤ) : ℂ) = if s a = s b then 1 else -1 := by
  rcases Int.units_eq_one_or (s a) with h | h <;> rcases Int.units_eq_one_or (s b) with h' | h' <;> simp [h, h']
theorem comm_single {a b : Fin N} (h : s a = s b) (z : ℂ) : sgM s * single a b z = single a b z * sgM s := by
  rw [sgM_mul_single, single_mul_sgM, h]
theorem stS_sgM_single (a b : Fin N) : stS (sgM s) (single a b 1) = (if s a = s b then (1 : ℂ) else -1) • single b a 1 := by
  rw [stS, conjTranspose_single, star_one, sgM_mul_single, Matrix.smul_mul, single_mul_sgM, smul_smul, s_mul, if_congr eq_comm rfl rfl]
theorem exp_circle (a : Fin N) : NormedSpace.exp (((2 * Real.pi : ℝ)) • (Complex.I • single a a (1 : ℂ))) = 1 := by
  have e : ((2 * Real.pi : ℝ)) • (Complex.I • single a a (1 : ℂ)) = diagonal fun b => if b = a then (2 * Real.pi * Complex.I : ℂ) else 0 := by
    ext c e
    simp only [Matrix.smul_apply, single_apply, diagonal_apply, smul_eq_mul, Complex.real_smul]
    by_cases h : c = e <;> by_cases h' : c = a <;> simp_all [eq_comm]
  rw [e, Matrix.exp_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun b => ?_)
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  split_ifs
  · exact Complex.exp_two_pi_mul_I
  · simp
theorem int_L (a : Fin N) (v : d.D) (z : ℂ) (hv : v ≠ 0) (e : d.L (single a a 1) v = z • v) : ∃ n : ℤ, z = n := by
  have hZ : InCompactLieAlgebra (sgM s) (Complex.I • single a a (1 : ℂ)) := ⟨by
    rw [conjTranspose_smul, conjTranspose_single, star_one, ← smul_neg]
    simp, by
    rw [Matrix.mul_smul, Matrix.smul_mul, comm_single rfl]⟩
  obtain ⟨γ, hγ⟩ := exists_isOneParameterSubgroup (hS s) hZ.inG
  have e' : d.L (Complex.I • single a a (1 : ℂ)) v = (Complex.I * z) • v := by
    rw [map_smul, LinearMap.smul_apply, e, smul_smul]
  have h1 := eig_exp d hγ v e' (2 * Real.pi)
  have h2 : γ (2 * Real.pi) = 1 := mat_inj (by rw [hγ, exp_circle, mat_one])
  rw [h2, π.one] at h1
  have h3 : (1 - Complex.exp (Complex.I * z * (2 * Real.pi : ℝ))) • v.1 = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  have h4 : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
  have h5 := sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h4)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h5.symm
  refine ⟨n, ?_⟩
  have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [p]
  apply mul_right_cancel₀ this
  push_cast at hn
  linear_combination hn
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {π : UnitaryContinuousRep (UC (sgM s))} (d : Diff π)
def unitaryModuleOfDiff (sg : Fin N → Bool) (hsg : ∀ a b, sg a = sg b ↔ s a = s b) : UnitaryGKModule sg d.D where
  ip := innerₛₗ ℂ
  pd := ⟨fun x hx => by
    show 0 < (⟪x, x⟫_ℂ).re
    rw [show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
    exact pow_pos (norm_pos_iff.2 hx) 2, fun x y => (inner_conj_symm _ _).symm⟩
  L := d.L
  br := d.br
  adj a b v w := by
    show ⟪d.L _ v, w⟫_ℂ = _ * ⟪v, d.L _ w⟫_ℂ
    rw [L_adj d (hS s), stS_sgM_single, map_smul, LinearMap.smul_apply, inner_smul_right]
    exact congrArg (· * _) (if_congr (hsg a b).symm rfl rfl)
  fin v := ⟨sp d v, inferInstance, self_mem_sp₂ d v, fun a b h u hu =>
    k_st d (hS s) (rK_mem_sp d v) (comm_single ((hsg a b).1 h) 1) u hu⟩
  int a v z h e := int_L d a v z h e
section ten
variable {A : Type} [Ring A] [Algebra ℂ A] (Lm : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] A)
theorem EM_tr2 : (ElementaryImageMatrix Lm ^ 2).trace = ∑ a, ∑ b, Lm (single a b 1) * Lm (single b a 1) := by
  simp [pow_two, trace, mul_apply, ElementaryImageMatrix]
theorem one_eq : (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ a, single a a 1 := by
  ext i j; simp [Matrix.sum_apply, single_apply, one_apply, ite_and]
theorem EM_tr1 : (ElementaryImageMatrix Lm ^ 1).trace = Lm 1 := by
  rw [pow_one, one_eq, map_sum]; simp [trace, ElementaryImageMatrix]
theorem L_exp (Z : Matrix (Fin N) (Fin N) ℂ) : Lm Z = ∑ p : Fin N × Fin N, Z p.1 p.2 • Lm (single p.1 p.2 1) := by
  conv_lhs => rw [← sum_single Z]
  simp only [map_sum, map_smul]
theorem casimir_Lm_eq_smul_sum_single {ν κ : Type} [Fintype ν] [Fintype κ] (Yb : ν → Matrix (Fin N) (Fin N) ℂ) (Xb : κ → Matrix (Fin N) (Fin N) ℂ)
    (r : ℂ) (h : ∀ a b c d, ∑ i, Yb i a b * Yb i c d - ∑ t, Xb t a b * Xb t c d = if a = d ∧ b = c then r else 0) :
    ∑ i, Lm (Yb i) * Lm (Yb i) - ∑ t, Lm (Xb t) * Lm (Xb t) = r • ∑ a, ∑ b, Lm (single a b 1) * Lm (single b a 1) := by
  have q : ∀ Z, Lm Z * Lm Z = ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
      (Z p.1 p.2 * Z q.1 q.2) • (Lm (single p.1 p.2 1) * Lm (single q.1 q.2 1)) := fun Z => by
    rw [L_exp Lm Z, Finset.sum_mul_sum]; simp only [smul_mul_smul_comm]
  simp only [q]
  rw [Finset.sum_comm (s := Finset.univ (α := ν)), Finset.sum_comm (s := Finset.univ (α := κ)), ← Finset.sum_sub_distrib]
  have : ∀ p : Fin N × Fin N, ∑ i, ∑ q : Fin N × Fin N, (Yb i p.1 p.2 * Yb i q.1 q.2) • (Lm (single p.1 p.2 1) * Lm (single q.1 q.2 1)) -
      ∑ i, ∑ q : Fin N × Fin N, (Xb i p.1 p.2 * Xb i q.1 q.2) • (Lm (single p.1 p.2 1) * Lm (single q.1 q.2 1)) =
      r • (Lm (single p.1 p.2 1) * Lm (single p.2 p.1 1)) := fun p => by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := κ)), ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_smul, ← sub_smul, h]
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp
    · rintro ⟨a, b⟩ - hb
      rw [if_neg, zero_smul]
      rintro ⟨rfl, rfl⟩; exact hb rfl
    · simp
  simp only [this]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  simp only [Finset.smul_sum]
end ten
variable {δ : Type} [Fintype δ] [DecidableEq δ] {lam : Fin N → ℂ}
section coef
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} 
theorem xi2 (C : Coef δ lam) : ∑ a, ∑ b, C.ξ (single a b 1) * C.ξ (single b a 1) = UnitaryWhittaker.pp lam 2 • (1 : Matrix δ δ ℂ) := by
  have h := C.inf 2
  have e : ((Matrix.of fun a b => -(C.ξ (single a b 1))ᵀ) ^ 2).trace =
      (∑ a, ∑ b, C.ξ (single a b 1) * C.ξ (single b a 1))ᵀ := by
    simp only [pow_two, trace, mul_apply, diag_apply, of_apply, neg_mul_neg, transpose_sum, transpose_mul]
    exact Finset.sum_comm
  rw [e] at h
  have := congrArg transpose h
  simpa using this
theorem xi1 (C : Coef δ lam) : C.ξ 1 = (-UnitaryWhittaker.pp lam 1) • (1 : Matrix δ δ ℂ) := by
  have h := C.inf 1
  have e : ((Matrix.of fun a b => -(C.ξ (single a b 1))ᵀ) ^ 1).trace = -(C.ξ 1)ᵀ := by
    rw [pow_one, one_eq, map_sum, transpose_sum, ← Finset.sum_neg_distrib]; simp [trace]
  rw [e] at h
  have := congrArg (fun M => -Mᵀ) h
  simpa using this
end coef
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ δ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {sg : Fin N → Bool} {lam : Fin N → ℂ}
  {S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ} {w : S.CoefficientSystem δ} {B : PB sg ι κ} {C : Coef δ lam}
  {π : UnitaryContinuousRep (UC (sgM s))}
theorem oneP_exp (hr : ∀ x, S.r x = mat x) (Z : S.g) : IsOneParameterSubgroup₂ Z.1 (S.ex Z) := fun t => by
  rw [← hr, S.r_ex]; rfl
theorem diff_L_eq_DL (hr : ∀ x, S.r x = mat x) (d : Diff π) (Z : S.g) (u : d.D) : (d.L Z.1 u).1 = S.DL π Z u.1 :=
  ((d.der _ _ (oneP_exp hr Z) u).deriv).symm
theorem casimir_derivative (hr : ∀ x, S.r x = mat x) {Y : SymplecticTransfer.URep (UC (sgM s))} (d : Diff (ur Y)) {c : ℝ} (hC : S.CasimirActsByScalar (ur Y) c) (v : d.D) :
    (∑ i, d.L (S.Y i).1 * d.L (S.Y i).1 - ∑ a, d.L (S.X a).1 * d.L (S.X a).1) v = (c : ℂ) • v := Subtype.ext (by
  have := hC v.1 (smooth_of_kFinite hr Y (d.kf _ v.2))
  simpa [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, diff_L_eq_DL hr d] using this)
theorem tensor_key (hc : Compat S w B C) : ∃ r : ℝ, 0 < r ∧ (w.cas : ℂ) = r * UnitaryWhittaker.pp lam 2 ∧
    ∀ {A : Type} [Ring A] [Algebra ℂ A] (Lm : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] A),
    ∑ i, Lm (S.Y i).1 * Lm (S.Y i).1 - ∑ a, Lm (S.X a).1 * Lm (S.X a).1 = (r : ℂ) • (ElementaryImageMatrix Lm ^ 2).trace := by
  obtain ⟨r, r0, hr⟩ := hc.cas
  have key : ∀ {A : Type} [Ring A] [Algebra ℂ A] (Lm : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] A),
      ∑ i, Lm (S.Y i).1 * Lm (S.Y i).1 - ∑ a, Lm (S.X a).1 * Lm (S.X a).1 = (r : ℂ) • (ElementaryImageMatrix Lm ^ 2).trace := fun Lm => by
    simp only [hc.Y_eq, hc.X_eq, EM_tr2]; exact casimir_Lm_eq_smul_sum_single Lm B.Y B.X r hr
  refine ⟨r, r0, ?_, key⟩
  have h1 := w.casimirEq
  simp only [hc.derivativeEqAction] at h1
  rw [key C.ξ, EM_tr2, xi2, smul_smul] at h1
  obtain ⟨x⟩ := C.ne
  have := congrFun (congrFun h1 x) x
  simpa using this.symm
theorem gelfand_invariant_two_eq_smul (hc : Compat S w B C) {Y : SymplecticTransfer.URep (UC (sgM s))} (d : Diff (ur Y)) (hC : S.CasimirActsByScalar (ur Y) w.cas) (v : d.D) :
    (ElementaryImageMatrix d.L ^ 2).trace v = UnitaryWhittaker.pp lam 2 • v := by
  obtain ⟨r, r0, e, key⟩ := tensor_key hc
  have h := casimir_derivative hc.r_eq d hC v
  rw [key d.L, e, LinearMap.smul_apply, mul_smul] at h
  have r1 : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  exact smul_right_injective _ r1 h
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.KFiniteVectorsSmooth
open UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ δ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {sg : Fin N → Bool} {lam : Fin N → ℂ}
  {S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ} {w : S.CoefficientSystem δ} {B : PB sg ι κ} {C : Coef δ lam}
  {π : UnitaryContinuousRep (UC (sgM s))}
theorem co_kf (hK : ∀ k, k ∈ RealUnitaryMaximalCompact (sgM s) → k ∈ S.K) {c} (h : c ∈ w.RelativeLieCochains π) (p) : UnitaryWhittaker.IsKFiniteVector₃ π (c p) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range c)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e := congrFun ((mem_Co w).1 h _ (inv_mem (hK k hk))) p
  simp only [matrixTensorOperator_apply] at e
  show π.ρ k (c p) ∈ _
  rw [← e, map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul, rE_apply₂, ← π.mul, mul_inv_cancel, π.one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
theorem smV_of_mem_chevalleyEilenbergAlgebra (hr : ∀ x, S.r x = mat x) (hK : ∀ k, k ∈ RealUnitaryMaximalCompact (sgM s) → k ∈ S.K) (Y : SymplecticTransfer.URep (UC (sgM s))) {c}
    (h : c ∈ w.RelativeLieCochains (ur Y)) (p) : S.SmV (ur Y) (c p) := smooth_of_kFinite hr Y (co_kf hK h p)
theorem mem_K_of_mem_KC (hc : Compat S w B C) (k) (h : k ∈ RealUnitaryMaximalCompact (sgM s)) : k ∈ S.K :=
  (hc.K_iff k).2 (mul_eq_one_comm.1 (mem_realUnitaryMaximalCompact.1 h))
end UnitaryBaseChange.KFiniteVectorsSmooth
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ δ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {sg : Fin N → Bool} {lam : Fin N → ℂ}
  {S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ} {w : S.CoefficientSystem δ} {B : PB sg ι κ} {C : Coef δ lam}
  {π : UnitaryContinuousRep (UC (sgM s))}
theorem co_kf (hK : ∀ k, k ∈ RealUnitaryMaximalCompact (sgM s) → k ∈ S.K) {c} (h : c ∈ w.RelativeLieCochains π) (p) : UnitaryWhittaker.IsKFiniteVector₃ π (c p) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range c)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e := congrFun ((mem_Co w).1 h _ (inv_mem (hK k hk))) p
  simp only [matrixTensorOperator_apply] at e
  show π.ρ k (c p) ∈ _
  rw [← e, map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul, rE_apply₂, ← π.mul, mul_inv_cancel, π.one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
theorem cochain_value_smV (hr : ∀ x, S.r x = mat x) (hK : ∀ k, k ∈ RealUnitaryMaximalCompact (sgM s) → k ∈ S.K) (Y : SymplecticTransfer.URep (UC (sgM s))) {c}
    (h : c ∈ w.RelativeLieCochains (ur Y)) (p) : S.SmV (ur Y) (c p) := smooth_of_kFinite hr Y (co_kf hK h p)
theorem Compat.KC_le_K_of_compat (hc : Compat S w B C) (k) (h : k ∈ RealUnitaryMaximalCompact (sgM s)) : k ∈ S.K :=
  (hc.K_iff k).2 (mul_eq_one_comm.1 (mem_realUnitaryMaximalCompact.1 h))
theorem inv_iff {V : Type} [AddCommGroup V] [Module ℂ V] (M : UnitaryGKModule sg V) (c : Finset ι × δ → V) :
    IsCompactInvariantCochain M B C c ↔ ∀ t, PP _ δ (M.L (B.X t)) c + WW _ _ (C.ξ (B.X t)) c + LeftKroneckerOperator δ _ (dLam ((B.c t).map Complex.ofReal)) c = 0 := by
  refine forall_congr' fun t => ?_
  have : matrixTensorOperator (1 : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (M.L (B.X t)) c +
    matrixTensorOperator ((1 : Matrix (Finset ι) (Finset ι) ℂ) ⊗ₖ C.ξ (B.X t) +
      dLam ((B.c t).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 c =
      PP _ δ (M.L (B.X t)) c + WW _ _ (C.ξ (B.X t)) c + LeftKroneckerOperator δ _ (dLam ((B.c t).map Complex.ofReal)) c := by
    rw [add_assoc, PP_eq_matrixTensorOperator, rightKroneckerOperator_eq, leftKroneckerOperator_eq, tenC_eq_tenB _ (1 : V →ₗ[ℂ] V), map_add, LinearMap.add_apply, LinearMap.add_apply]; rfl
  exact Iff.of_eq (congrArg (· = 0) this)
theorem inv_of_co (hc : Compat S w B C) {Y : SymplecticTransfer.URep (UC (sgM s))} (d : Diff (ur Y)) (hd : ∀ u, IsKFiniteVector₃ (ur Y) u → u ∈ d.D) {c}
    (h : c ∈ w.RelativeLieCochains (ur Y)) :
    ∃ c' : Finset ι × δ → d.D, (∀ p, (c' p).1 = c p) ∧ IsCompactInvariantCochain (unitaryModuleOfDiff d sg hc.sg_eq) B C c' := by
  have hk := co_kf hc.KC_le_K_of_compat h
  let x : Finset ι × δ → SmoothVectors₄ S (ur Y) := fun p => ⟨c p, smooth_of_kFinite hc.r_eq Y (hk p)⟩
  have hx : x ∈ SmoothInvariantCochains (ur Y) w := h
  refine ⟨fun p => ⟨c p, hd _ (hk p)⟩, fun _ => rfl, (inv_iff _ _).2 fun t => funext fun p => Subtype.ext ?_⟩
  have e := congrArg (fun f => (f p).1) (X_id w hx t)
  simp only [aa, LinearMap.add_apply, Pi.add_apply, Pi.neg_apply, leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_apply₂, matrixTensorOperator_apply, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sum,
    Submodule.coe_smul, Module.End.one_apply, D_coe, hc.derivativeEqAction, hc.X_eq, hc.c_eq, x] at e
  have e1 : ((unitaryModuleOfDiff d sg hc.sg_eq).L (B.X t) ⟨c p, hd _ (hk p)⟩).1 = S.DL (ur Y) (S.X t) (c p) := by
    rw [← hc.X_eq]; exact diff_L_eq_DL hc.r_eq d _ _
  simp only [LinearMap.add_apply, Pi.add_apply, leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_apply₂, matrixTensorOperator_apply, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_smul, Module.End.one_apply, Pi.zero_apply, Submodule.coe_zero, e1]
  rw [e]
  show S.DL (ur Y) (S.X t) (c p) + _ + -(S.DL (ur Y) (S.X t) (c p) + _) = 0
  abel
theorem Y_inj (B : PB sg ι κ) (y : ι → ℂ) (h : ∑ i, y i • B.Y i = 0) : y = 0 := by
  let f : (ι → ℂ) →ₗ[ℂ] ({p : Fin N × Fin N // sg p.1 ≠ sg p.2} → ℂ) :=
    { toFun := fun y p => (∑ i, y i • B.Y i) p.1.1 p.1.2
      map_add' := fun y y' => by ext p; simp [add_smul, Finset.sum_add_distrib, Matrix.add_apply]
      map_smul' := fun c y => by ext p; simp [Finset.smul_sum, smul_smul, Matrix.sum_apply, mul_assoc, Finset.mul_sum] }
  have sur : Function.Surjective f := fun g => by
    choose yp hyp using fun p : {p : Fin N × Fin N // sg p.1 ≠ sg p.2} => B.spanY p.1.1 p.1.2 p.2
    refine ⟨∑ p, g p • yp p, ?_⟩
    rw [map_sum]
    ext q
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have e : ∀ p, f (yp p) q = if p = q then 1 else 0 := fun p => by
      show (∑ i, yp p i • B.Y i) q.1.1 q.1.2 = _
      rw [← hyp p, single_apply]
      simp only [← Prod.ext_iff, Subtype.ext_iff]
    simp [e]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp only [Module.finrank_fintype_fun_eq_card]; exact B.card)).2 sur
  refine inj ((map_zero f).symm ▸ ?_)
  ext p
  show (∑ i, y i • B.Y i) p.1.1 p.1.2 = 0
  rw [h]; rfl
theorem one_comb (B : PB sg ι κ) : ∃ y : κ → ℂ, (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ t, y t • B.X t := by
  choose x hx using fun a => B.spanX a a rfl
  refine ⟨fun t => ∑ a, x a t, ?_⟩
  rw [one_eq]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => hx a
theorem c_zero {y : κ → ℂ} (h : (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ t, y t • B.X t) (i j) : ∑ t, y t * (B.c t i j : ℂ) = 0 := by
  refine congrFun (Y_inj B (fun i => ∑ t, y t * (B.c t i j : ℂ)) ?_) i
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← B.brXY]
  have : ∑ t, y t • (B.X t * B.Y j - B.Y j * B.X t) = (∑ t, y t • B.X t) * B.Y j - B.Y j * ∑ t, y t • B.X t := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [this, ← h]; simp
theorem dLam_zero {y : κ → ℂ} (h : (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ t, y t • B.X t) :
    ∑ t, y t • dLam ((B.c t).map Complex.ofReal) = 0 := by
  simp only [dLam, Finset.smul_sum, smul_smul, map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, c_zero h, zero_smul]
theorem central {V : Type} [AddCommGroup V] [Module ℂ V] (M : UnitaryGKModule sg V) {c : Finset ι × δ → V} (h : IsCompactInvariantCochain M B C c) (p) :
    M.L 1 (c p) = UnitaryWhittaker.pp lam 1 • c p := by
  obtain ⟨y, hy⟩ := one_comb B
  have h0 := (inv_iff _ _).1 h
  have h1 : ∑ t, y t • (PP _ δ (M.L (B.X t)) c + WW _ _ (C.ξ (B.X t)) c + LeftKroneckerOperator δ _ (dLam ((B.c t).map Complex.ofReal)) c) = 0 := by
    simp [h0]
  have e : ∑ t, y t • (PP _ δ (M.L (B.X t)) c + WW _ _ (C.ξ (B.X t)) c + LeftKroneckerOperator δ _ (dLam ((B.c t).map Complex.ofReal)) c) =
      PP _ δ (M.L 1) c + WW _ _ (C.ξ 1) c + LeftKroneckerOperator δ _ (∑ t, y t • dLam ((B.c t).map Complex.ofReal)) c := by
    rw [hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_add, Finset.sum_add_distrib]
  rw [e, dLam_zero hy, map_zero, LinearMap.zero_apply, add_zero, xi1, map_smul, WW_map_one₂] at h1
  have := congrFun h1 p
  simp only [Pi.add_apply, PP_apply₂, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, Pi.zero_apply, neg_smul] at this
  exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ}
theorem inK_I_smul_one : InCompactLieAlgebra (sgM s) (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) := ⟨by simp, by simp⟩
theorem cen_all {Y : SymplecticTransfer.URep (UC (sgM s))} (d : Diff (ur Y)) {z : ℂ} (v0 : d.D) (h0 : v0 ≠ 0) (e : d.L 1 v0 = z • v0) (v : d.D) :
    d.L 1 v = z • v := by
  obtain ⟨γ, hγ⟩ := exists_isOneParameterSubgroup (hS s) (inK_I_smul_one (s := s)).inG
  have e' : d.L (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) v0 = (Complex.I * z) • v0 := by
    rw [map_smul, LinearMap.smul_apply, e, smul_smul]
  have hc : ∀ t g, γ t * g = g * γ t := fun t g => mat_inj (by
    rw [mat_mul, mat_mul, hγ]
    exact (((Commute.one_left (mat g)).smul_left Complex.I).smul_left t).exp_left.eq)
  let W : Submodule ℂ Y.E :=
    { carrier := {x | ∀ t : ℝ, Y.ρ (γ t) x = Complex.exp (Complex.I * z * t) • x}
      zero_mem' := fun t => by simp
      add_mem' := fun {a b} h h' t => by simp only [map_add, h t, h' t, smul_add]
      smul_mem' := fun c x h t => by simp only [map_smul, h t, smul_comm c] }
  have W1 : IsClosed (W : Set Y.E) := by
    show IsClosed {x | ∀ t : ℝ, Y.ρ (γ t) x = Complex.exp (Complex.I * z * t) • x}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_eq (Y.ρ _).continuous (by fun_prop)
  have W2 : ∀ g, ∀ x ∈ W, Y.ρ g x ∈ W := fun g x hx t => by
    have := (ur Y).mul (γ t) g x
    rw [hc, (ur Y).mul] at this
    show Y.ρ (γ t) (Y.ρ g x) = _
    exact this.symm.trans (by show Y.ρ g (Y.ρ (γ t) x) = _; rw [hx t, map_smul])
  rcases Y.irr W W1 W2 with h | h
  · exfalso
    have : v0.1 ∈ W := fun t => eig_exp d hγ v0 e' t
    rw [h, Submodule.mem_bot] at this
    exact h0 (Subtype.ext this)
  · have hv : v.1 ∈ W := h ▸ Submodule.mem_top
    have d1 := d.der _ _ hγ v
    have d2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * z * t) • v.1) ((Complex.I * z) • v.1) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * z * t)) (Complex.exp (Complex.I * z * (0 : ℝ)) * (Complex.I * z * 1)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (Complex.I * z)).congr_deriv (by simp)).cexp
      exact (h2.smul_const v.1).congr_deriv (by simp)
    have := d1.unique (d2.congr_of_eventuallyEq (.of_forall hv))
    rw [map_smul, LinearMap.smul_apply] at this
    apply Subtype.ext
    have i0 : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [Submodule.coe_smul, mul_smul] at this
    exact smul_right_injective _ i0 this
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
theorem V1_of (hV : StV) (N : ℕ) : ∃ k0 : ℕ, ∀ k ≥ k0, V1 N k := by
  obtain ⟨k0, h⟩ := hV N
  refine ⟨k0, fun k hk s ι κ δ _ _ _ _ _ _ sg lam S w B C hc ap Y hC c hcc p hp => ?_⟩
  obtain ⟨d, hd⟩ := UnitaryWhittaker.exDiff (hS s) Y
  obtain ⟨c', e, hI⟩ := inv_of_co hc d hd hcc
  by_cases hz : c' = 0
  · rw [← e, hz]; rfl
  obtain ⟨p0, hp0⟩ := Function.ne_iff.1 hz
  have g1 := cen_all d (c' p0) hp0 (central (unitaryModuleOfDiff d sg hc.sg_eq) hI p0)
  have := h k hk (Fin N) sg d.D ι κ δ lam (Fintype.card_fin N) ap (unitaryModuleOfDiff d sg hc.sg_eq) B C (fun v m hm => by
    rcases hm with rfl | hm
    · exact (congrArg (· v) (EM_tr1 d.L)).trans (g1 v)
    · rw [Set.mem_singleton_iff.1 hm]; exact gelfand_invariant_two_eq_smul hc d hC v) c' hI p hp
  rw [← e, this]; rfl
section
variable {H : Type} [Group H] [TopologicalSpace H]
theorem adj_hom {Y : SymplecticTransfer.URep H} {π : UnitaryContinuousRep H} {T : Y.E →L[ℂ] π.E} (hT : T ∈ BoundedIntertwiners Y π (MonoidHom.id _)) (g : H) (x : π.E) :
    ContinuousLinearMap.adjoint T (π.ρ g x) = Y.ρ g (ContinuousLinearMap.adjoint T x) := ext_inner_left ℂ fun y => by
  have e : ⟪T ((ur Y).ρ g⁻¹ y), x⟫_ℂ = ⟪π.ρ g⁻¹ (T y), x⟫_ℂ := congrArg (⟪·, x⟫_ℂ) (hT g⁻¹ y)
  have a1 := π.adj g⁻¹ (T y) x
  rw [inv_inv] at a1
  have a2 := (ur Y).adj g⁻¹ y (ContinuousLinearMap.adjoint T x)
  rw [inv_inv] at a2
  rw [ContinuousLinearMap.adjoint_inner_right, ← a1, ← e]
  exact (ContinuousLinearMap.adjoint_inner_right T _ x).symm.trans a2
end
theorem V2_of {N k : ℕ} (h : V1 N k) : V2 N k := by
  refine fun s ι κ δ _ _ _ _ _ _ sg lam S w B C hc ap Y π hC hT c hcc p hp => ?_
  have h0 : ∀ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), ContinuousLinearMap.adjoint T (c p) = 0 := fun T hTm => by
    refine h s ι κ δ sg lam S w B C hc ap Y hC (fun p => ContinuousLinearMap.adjoint T (c p)) ?_ p hp
    refine (mem_Co w).2 fun k hk => funext fun p => ?_
    have e := congrFun ((mem_Co w).1 hcc k hk) p
    simp only [matrixTensorOperator_apply, rE_apply₂] at e ⊢
    conv_rhs => rw [← e]
    simp only [map_sum, map_smul, adj_hom hTm]
    rfl
  have h1 : (⨆ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), LinearMap.range T.toLinearMap) ≤ (ℂ ∙ c p)ᗮ :=
    iSup₂_le fun T hTm => by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      show ⟪T v, c p⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, h0 T hTm, inner_zero_right]
  have h2 := Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal _)
  rw [hT] at h2
  have h3 : c p ∈ (ℂ ∙ c p)ᗮ := h2 Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at h3
  exact inner_self_eq_zero.1 h3
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ δ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {sg : Fin N → Bool} {lam : Fin N → ℂ}
  {S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ} {w : S.CoefficientSystem δ} {B : PB sg ι κ} {C : Coef δ lam}
  {π : UnitaryContinuousRep (UC (sgM s))}
theorem hasDerivAt_adp_ex {Z : S.g} {y : κ → ℝ} (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hK : ∀ t, S.ex Z t ∈ S.K) (i j) :
    HasDerivAt (fun t => S.adp (S.ex Z t) i j) ((∑ a, y a • S.c a) i j) 0 := by
  obtain ⟨l, hl⟩ := ex_lam S
  have e0 : ∀ (y : ι → ℝ) i, l (∑ i, y i • (S.Y i).1) i = y i := fun y i => by simp [hl, Pi.single_apply]
  have e : ∀ k ∈ S.K, ∀ i j, S.adp k i j = l (adL S k⁻¹ (S.Y j)) i := fun k hk i j => by
    rw [adY S (inv_mem hk), inv_inv, e0]
  have f : (fun t => S.adp (S.ex Z t) i j) = fun t => l (adL S (S.ex (-Z) t) (S.Y j)) i := funext fun t => by
    rw [e _ (hK t), S.toLG.ex_neg]
  rw [f]
  have := hasDerivAt_pi.1 (l.hasFDerivAt.comp_hasDerivAt 0 (ad_d S (-Z) (S.Y j) 0)) i
  refine this.congr_deriv ?_
  have b : Z.1 * (S.Y j).1 - (S.Y j).1 * Z.1 = ∑ i, (∑ a, y a • S.c a) i j • (S.Y i).1 := by
    have : ∀ i, (∑ a, y a • S.c a) i j • (S.Y i).1 = ∑ a, y a • (S.c a i j • (S.Y i).1) := fun i => by
      simp [Matrix.sum_apply, Finset.sum_smul, mul_smul]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← S.brXY, hZ, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [← e0 (fun i => (∑ a, y a • S.c a) i j) i, ← b]
  simp only [adL_apply, S.toLG.ex_zero, inv_one, map_one, one_mul, mul_one, Submodule.coe_neg]
  noncomm_ring
theorem dLam_lin (y : κ → ℝ) (c : κ → Matrix ι ι ℝ) :
    dLam ((∑ a, y a • c a).map Complex.ofReal) = ∑ a, (y a : ℂ) • dLam ((c a).map Complex.ofReal) := by
  have e : ∀ i j, (((∑ a, y a • c a) i j : ℝ) : ℂ) • (eps ℂ i * (eps ℂ j)ᵀ) = ∑ a, ((y a : ℂ) * (c a i j : ℂ)) • (eps ℂ i * (eps ℂ j)ᵀ) := fun i j => by
    simp [Matrix.sum_apply, Finset.sum_smul]
  simp only [dLam, map_apply, e, Finset.smul_sum, smul_smul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
variable (w) in
def TT (π : UnitaryContinuousRep (UC (sgM s))) (k : UC (sgM s)) : Module.End ℂ (Finset ι × δ → π.E) := matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k)
theorem TT_mul {k k'} (hk : k ∈ S.K) (hk' : k' ∈ S.K) : TT w π (k * k') = TT w π k * TT w π k' := by
  simp only [TT, matrixTensorOperator_mul₂, ← mul_kronecker_mul, LC_mul hk hk', map_mul, rE_mul]
theorem TT_one : TT w π 1 = 1 := by
  simp only [TT, LC_one, map_one, rE_one, one_kronecker_one, matrixTensorOperator_one₂]
theorem TT_ap (k x p) : TT w π k x p = ∑ q, (LC S k p.1 q.1 * w.W k p.2 q.2) • π.ρ k (x q) := rfl
theorem inv_comb {V : Type} [AddCommGroup V] [Module ℂ V] (M : UnitaryGKModule sg V) {c : Finset ι × δ → V} (h : IsCompactInvariantCochain M B C c) (y : κ → ℂ) :
    PP _ δ (M.L (∑ t, y t • B.X t)) c + WW _ _ (C.ξ (∑ t, y t • B.X t)) c + LeftKroneckerOperator δ _ (∑ t, y t • dLam ((B.c t).map Complex.ofReal)) c = 0 := by
  have h0 := (inv_iff _ _).1 h
  have h1 : ∑ t, y t • (PP _ δ (M.L (B.X t)) c + WW _ _ (C.ξ (B.X t)) c + LeftKroneckerOperator δ _ (dLam ((B.c t).map Complex.ofReal)) c) = 0 := by
    simp [h0]
  rw [← h1]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_add, Finset.sum_add_distrib]
theorem TT_d0 (hc : Compat S w B C) (d : Diff π) {c' : Finset ι × δ → d.D} (h : IsCompactInvariantCochain (unitaryModuleOfDiff d sg hc.sg_eq) B C c') {Z : S.g} {y : κ → ℝ}
    (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hK : ∀ t, S.ex Z t ∈ S.K) (p) :
    HasDerivAt (fun t => TT w π (S.ex Z t) (fun q => (c' q).1) p) 0 0 := by
  have h1 : ∀ P Q, HasDerivAt (fun t => LC S (S.ex Z t) P Q) (dLam ((∑ a, y a • S.c a).map Complex.ofReal) P Q) 0 := fun P Q => by
    have := (hasDerivAt_Lam (fun t => S.adp (S.ex Z t)) (∑ a, y a • S.c a) 0 (fun i j => by
      simpa [S.toLG.ex_zero, adp_one_mul_hasDerivAt.2.1] using hasDerivAt_adp_ex hZ hK i j) P Q).ofReal_comp
    refine this.congr_deriv ?_
    rw [S.toLG.ex_zero, adp_one_mul_hasDerivAt.2.1, Lam_one, mul_one]
    simp [dLam, Matrix.sum_apply, mul_apply, ← eps_map Complex.ofRealHom]
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => ((h1 p.1 q.1).fun_mul (w.hasDerivAtCoefficient Z p.2 q.2)).fun_smul
    (d.der _ _ (oneP_exp hc.r_eq Z) (c' q))
  refine h2.congr_deriv ?_
  have e : Z.1 = ∑ a, (y a : ℂ) • B.X a := by rw [hZ]; simp only [hc.X_eq, Complex.coe_smul]
  have h3 := inv_comb (unitaryModuleOfDiff d sg hc.sg_eq) h (fun a => (y a : ℂ))
  rw [← e, ← hc.derivativeEqAction] at h3
  simp only [← hc.c_eq] at h3
  rw [← dLam_lin] at h3
  have h3' := congrArg (fun f => (f p).1) h3
  simp only [leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_eq_matrixTensorOperator, LinearMap.add_apply, matrixTensorOperator_apply, ← one_kronecker_one (m := Finset ι) (n := δ), kroneckerMap_apply,
    Pi.add_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Module.End.one_apply, Pi.zero_apply, Submodule.coe_zero] at h3'
  have e2 : ∀ x, (unitaryModuleOfDiff d sg hc.sg_eq).L Z.1 (c' x) = d.L Z.1 (c' x) := fun _ => rfl
  simp only [e2] at h3'
  simp only [S.toLG.ex_zero, π.one]
  simp only [LC_one, map_one, add_smul, Finset.sum_add_distrib]
  rw [← h3']
  abel
theorem TT_d (hc : Compat S w B C) (d : Diff π) {c' : Finset ι × δ → d.D} (h : IsCompactInvariantCochain (unitaryModuleOfDiff d sg hc.sg_eq) B C c') {Z : S.g} {y : κ → ℝ}
    (hZ : Z.1 = ∑ a, y a • (S.X a).1) (hK : ∀ t, S.ex Z t ∈ S.K) (p) (τ : ℝ) :
    HasDerivAt (fun t => TT w π (S.ex Z t) (fun q => (c' q).1) p) 0 τ := by
  have h0 : ∀ q, HasDerivAt (fun t => TT w π (S.ex Z (t - τ)) (fun q => (c' q).1) q) 0 τ := fun q => by
    have := TT_d0 hc d h hZ hK q
    rw [← sub_self τ] at this
    exact this.comp_sub_const τ τ
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
    (((π.L (S.ex Z τ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (h0 q)).const_smul (LC S (S.ex Z τ) p.1 q.1 * w.W (S.ex Z τ) p.2 q.2)
  refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  have e : S.ex Z t = S.ex Z τ * S.ex Z (t - τ) := by rw [← S.toLG.ex_add]; congr 1; ring
  have := congrFun (congrArg (fun T : Module.End ℂ (Finset ι × δ → π.E) => T fun q => (c' q).1)
    (TT_mul (w := w) (π := π) (hK τ) (hK (t - τ)))) p
  rw [← e] at this
  exact this
theorem co_of_inv (hc : Compat S w B C) (d : Diff π) {c' : Finset ι × δ → d.D} (h : IsCompactInvariantCochain (unitaryModuleOfDiff d sg hc.sg_eq) B C c') :
    (fun q => (c' q).1) ∈ w.RelativeLieCochains π := by
  have hX : ∀ {Z : S.g} {y : κ → ℝ}, Z.1 = ∑ a, y a • (S.X a).1 → ∀ t, S.ex Z t ∈ S.K := fun {Z y} hZ t => by
    have hs : Z.1ᴴ = -Z.1 := by
      rw [hZ, conjTranspose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [conjTranspose_smul, star_trivial, hc.X_eq, B.X_skew, smul_neg]
    refine hc.KC_le_K_of_compat _ (mem_realUnitaryMaximalCompact.2 ?_)
    rw [oneP_exp hc.r_eq Z t, ← Matrix.exp_conjTranspose, conjTranspose_smul, hs, star_trivial, smul_neg,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Z.1)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  refine (mem_Co w).2 fun k hk => ?_
  have : k ∈ S.K ∧ TT w π k (fun q => (c' q).1) = fun q => (c' q).1 := by
    have hk' := S.genK k hk
    clear hk
    induction hk' using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨Z, t, y, hZ, rfl⟩ := hx
      refine ⟨hX hZ t, funext fun p => ?_⟩
      have := is_const_of_deriv_eq_zero (fun τ => (TT_d hc d h hZ (hX hZ) p τ).differentiableAt)
        (fun τ => (TT_d hc d h hZ (hX hZ) p τ).deriv) t 0
      rw [this, S.toLG.ex_zero, TT_one]; rfl
    | one => exact ⟨one_mem _, by rw [TT_one]; rfl⟩
    | mul x y _ _ hx hy =>
      refine ⟨mul_mem hx.1 hy.1, ?_⟩
      rw [TT_mul hx.1 hy.1, Module.End.mul_apply, hy.2, hx.2]
    | inv x _ hx =>
      refine ⟨inv_mem hx.1, ?_⟩
      conv_lhs => rw [← hx.2]
      rw [← Module.End.mul_apply, ← TT_mul (inv_mem hx.1) hx.1, inv_mul_cancel, TT_one]; rfl
  exact this.2
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
section
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ}
theorem casSc_of_vec {Y : SymplecticTransfer.URep (UC (sgM s))} (x : SmoothVectors₄ S (ur Y)) (h0 : x ≠ 0) (c : ℝ)
    (e : (CasimirOnSmoothVectors S (ur Y) x).1 = (c : ℂ) • x.1) : S.CasimirActsByScalar (ur Y) c := by
  have hz : x.1 ∈ WeakCasimirEigenspace S (ur Y) c := fun u => by
    have := Cas_sym u x
    refine this.trans ?_
    show ⟪u.1, (CasimirOnSmoothVectors S (ur Y) x).1⟫_ℂ = _
    rw [e]
  have hci := CI_Zc (S := S) (π := ur Y) c
  rcases Y.irr _ hci.1 hci.2 with h | h
  · rw [h, Submodule.mem_bot] at hz
    exact absurd (Subtype.ext hz) h0
  · intro v hv
    have hv' : (⟨v, hv⟩ : SmoothVectors₄ S (ur Y)).1 ∈ WeakCasimirEigenspace S (ur Y) c := h ▸ Submodule.mem_top
    exact (Cas_coe ⟨v, hv⟩).symm.trans (casimir_eq_smul_of_mem_Zc (mu s) hv')
theorem exists_kf (Y : SymplecticTransfer.URep (UC (sgM s))) : ∃ u, IsKFiniteVector₃ (ur Y) u ∧ u ≠ 0 := by
  have := Y.nontriv
  have hd := WhittakerFunctionals.dense_kFinite_vectors Y (RealUnitaryMaximalCompact (sgM s)) (UnitaryWhittaker.stVol _ _ (hS s)).1
  obtain ⟨u, h1, h2⟩ := hd.inter_open_nonempty {0}ᶜ isOpen_compl_singleton (by
    obtain ⟨a, ha⟩ := exists_ne (0 : Y.E)
    exact ⟨a, ha⟩)
  exact ⟨u, h2, h1⟩
end
theorem eventually_nonvanishingOneFactor (hN : ExistsInvariantCochain) (N : ℕ) : ∃ k0 : ℕ, ∀ k ≥ k0, NonvanishingOneFactor N k := by
  obtain ⟨k0, h⟩ := hN N
  refine ⟨k0, fun k hk s ι κ δ _ _ _ _ _ _ sg lam S w B C hc ap Y ⟨d, hd, hinf⟩ => ?_⟩
  obtain ⟨u, hu, hu0⟩ := exists_kf Y
  have u0 : (⟨u, hd u hu⟩ : d.D) ≠ 0 := fun e => hu0 (congrArg Subtype.val e)
  have nt : Nontrivial d.D := ⟨_, _, u0⟩
  obtain ⟨c', hI, hne⟩ := h k hk (Fin N) sg d.D ι κ δ lam (Fintype.card_fin N) ap (unitaryModuleOfDiff d sg hc.sg_eq) B C nt
    fun v m => by
      show (ElementaryImageMatrix d.L ^ m).trace v = _
      rw [hinf m]; rfl
  refine ⟨fun hb => hne (funext fun p => Subtype.ext ?_), ?_⟩
  · have := co_of_inv hc d hI
    rw [hb, Submodule.mem_bot] at this
    exact congrFun this p
  · obtain ⟨r, r0, e, key⟩ := tensor_key hc
    refine casSc_of_vec (S := S) ⟨u, smooth_of_kFinite hc.r_eq Y hu⟩ (fun e => hu0 (congrArg Subtype.val e)) _ ?_
    have h1 := congrArg (fun T : Module.End ℂ d.D => (T ⟨u, hd u hu⟩).1) (key d.L)
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum, diff_L_eq_DL hc.r_eq d,
      hinf 2] at h1
    rw [Cas_coe]
    refine h1.trans ?_
    rw [e, mul_smul]; rfl
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
open Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator InnerProductSpace Kronecker
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryWhittaker UnitaryWhittaker.Adm UnitaryBaseChange.SmoothVectorEstimates
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.UnitaryFactorCohomology
variable {N : ℕ} {s : Fin N → ℤˣ} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ}
def FT (S : Sym (UC (sgM s)) (Matrix (Fin N) (Fin N) ℂ) ι κ) (Y : SymplecticTransfer.URep (UC (sgM s))) (T : Submodule ℂ (RealUnitaryMaximalCompact (sgM s) → ℂ)) : Submodule ℂ (SmoothVectors₄ S (ur Y)) where
  carrier := {v | ∀ y, (fun k : RealUnitaryMaximalCompact (sgM s) => Y.co v.1 y k) ∈ T}
  zero_mem' y := by
    have := T.zero_mem
    convert this using 1
    ext k; simp [SymplecticTransfer.URep.co]
  add_mem' {a b} h h' y := by
    have := T.add_mem (h y) (h' y)
    convert this using 1
    ext k; simp [SymplecticTransfer.URep.co, inner_add_right]
  smul_mem' c v h y := by
    have := T.smul_mem c (h y)
    convert this using 1
    ext k; simp [SymplecticTransfer.URep.co, inner_smul_right]
theorem casimir_mem_FT (Y : SymplecticTransfer.URep (UC (sgM s))) (T : Submodule ℂ (RealUnitaryMaximalCompact (sgM s) → ℂ)) [FiniteDimensional ℂ T] (v) (hv : v ∈ FT S Y T) :
    CasimirOnSmoothVectors S (ur Y) v ∈ FT S Y T := fun y => by
  have hcl : IsClosed (T : Set (RealUnitaryMaximalCompact (sgM s) → ℂ)) := T.closed_of_finiteDimensional
  have hc : Continuous fun y : Y.E => (fun k : RealUnitaryMaximalCompact (sgM s) => Y.co (CasimirOnSmoothVectors S (ur Y) v).1 y k) :=
    continuous_pi fun k => by unfold SymplecticTransfer.URep.co; fun_prop
  refine closure_minimal (s := {u | u ∈ (⊤ : Submodule ℂ Y.E) ∧ u ∈ SmoothVectors₄ S (ur Y)}) (t := (fun y : Y.E => (fun k : RealUnitaryMaximalCompact (sgM s) => Y.co (CasimirOnSmoothVectors S (ur Y) v).1 y k)) ⁻¹' T)
    ?_ (hcl.preimage hc) (mem_closure_smooth_vectors (π := ur Y) S (mu s) (W := ⊤) ⟨isClosed_univ, fun _ _ _ => trivial⟩ (Submodule.mem_top (x := y)))
  rintro y ⟨-, hy⟩
  have := hv (CasimirOnSmoothVectors S (ur Y) ⟨y, hy⟩).1
  have e : (fun k : RealUnitaryMaximalCompact (sgM s) => Y.co (CasimirOnSmoothVectors S (ur Y) v).1 y k) = fun k : RealUnitaryMaximalCompact (sgM s) => Y.co v.1 (CasimirOnSmoothVectors S (ur Y) ⟨y, hy⟩).1 k := funext fun k => by
    have h1 := Cas_rho v k.1
    have h2 := Cas_sym ⟨y, hy⟩ ⟨(ur Y).ρ k.1 v.1, rho_mem v.2 k.1⟩
    show ⟪y, Y.ρ k.1 (CasimirOnSmoothVectors S (ur Y) v).1⟫_ℂ = ⟪(CasimirOnSmoothVectors S (ur Y) ⟨y, hy⟩).1, Y.ρ k.1 v.1⟫_ℂ
    refine Eq.trans ?_ h2.symm
    show _ = ⟪y, (CasimirOnSmoothVectors S (ur Y) _).1⟫_ℂ
    rw [h1]
  show (fun k : RealUnitaryMaximalCompact (sgM s) => Y.co (CasimirOnSmoothVectors S (ur Y) v).1 y k) ∈ T
  rw [e]; exact this
theorem casimirScalarOnIrreducible_holds : CasimirScalarOnIrreducible := by
  intro N s ι κ _ _ _ _ S hr hK Y
  obtain ⟨u, hu, u0⟩ := exists_kf Y
  have hA := (UnitaryWhittaker.unitaryGroup_admissible (hS s)) Y
  have hF : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => (ur Y).ρ k u) '' (RealUnitaryMaximalCompact (sgM s) : Set (UC (sgM s))))) := hu
  let Φ : Module.Dual ℂ (Submodule.span ℂ ((fun k => (ur Y).ρ k u) '' (RealUnitaryMaximalCompact (sgM s) : Set (UC (sgM s))))) →ₗ[ℂ] (RealUnitaryMaximalCompact (sgM s) → ℂ) :=
    { toFun := fun ℓ k => ℓ ⟨Y.ρ k.1 u, Submodule.subset_span ⟨k.1, k.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨W, hW, hWv⟩ := hA.2.1 (LinearMap.range Φ) inferInstance
  have fin : FiniteDimensional ℂ (FT S Y (LinearMap.range Φ)) :=
    FiniteDimensional.of_injective (V₂ := W)
      { toFun := fun v => ⟨v.1.1, hWv _ v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e))
  have hx : (⟨u, smooth_of_kFinite hr Y hu⟩ : SmoothVectors₄ S (ur Y)) ∈ FT S Y (LinearMap.range Φ) := fun y =>
    ⟨(innerₛₗ ℂ y).comp (Submodule.subtype _), rfl⟩
  have nt : Nontrivial (FT S Y (LinearMap.range Φ)) :=
    ⟨⟨_, hx⟩, 0, fun e => u0 (congrArg (fun v => v.1.1) e)⟩
  let Ce : Module.End ℂ (FT S Y (LinearMap.range Φ)) := (CasimirOnSmoothVectors S (ur Y)).restrict fun v hv => casimir_mem_FT Y _ v hv
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue Ce
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have e : (CasimirOnSmoothVectors S (ur Y) v.1).1 = z • v.1.1 := congrArg (fun v => v.1.1) hv.apply_eq_smul
  have v0 : v.1.1 ≠ 0 := fun h => hv.2 (Subtype.ext (Subtype.ext h))
  have hsym := Cas_sym v.1 v.1
  have hsym' : ⟪(CasimirOnSmoothVectors S (ur Y) v.1).1, v.1.1⟫_ℂ = ⟪v.1.1, (CasimirOnSmoothVectors S (ur Y) v.1).1⟫_ℂ := hsym
  rw [e, inner_smul_left, inner_smul_right] at hsym'
  have hn : ⟪v.1.1, v.1.1⟫_ℂ ≠ 0 := inner_self_ne_zero.2 v0
  have hr' := Complex.conj_eq_iff_real.1 (mul_right_cancel₀ hn hsym')
  obtain ⟨c, rfl⟩ := hr'
  exact ⟨c, casSc_of_vec v.1 (fun h => v0 (congrArg Subtype.val h)) c e⟩
end UnitaryBaseChange.UnitaryFactorCohomology
end
end
section
end
