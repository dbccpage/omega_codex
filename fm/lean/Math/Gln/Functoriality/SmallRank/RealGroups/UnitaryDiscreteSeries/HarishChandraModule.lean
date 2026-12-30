import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Basic
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.KFiniteCuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.CasimirOperator
section
open Matrix Set Filter
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : IsHermitianInvolution S) (σ : URep (UC S))
theorem inUnitaryLieAlgebra_of_oneParameter {X : Matrix ι ι ℂ} {γ : ℝ → UC S} (h : IsOneParameterSubgroup₂ X γ) : InUnitaryLieAlgebra S X := Matrix.ext fun i j => by
  have a := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (h.deriv 0 i a).mul_const (S a b)).fun_mul (h.deriv 0 j b).star
  have := a.unique ((hasDerivAt_const (0 : ℝ) (S i j)).congr_of_eventuallyEq (.of_forall fun t =>
    congrFun (congrFun (mat_mem (γ t)) i) j))
  simpa [h.zero, one_apply, Finset.sum_add_distrib, mul_apply, apply_ite star] using this
theorem inUnitaryLieAlgebra_commutator (hS : IsHermitianInvolution S) {X Y : Matrix ι ι ℂ} (hX : InUnitaryLieAlgebra S X) (hY : InUnitaryLieAlgebra S Y) : InUnitaryLieAlgebra S (X * Y - Y * X) := by
  have m : ∀ A B, stS S (A * B) = stS S B * stS S A := fun A B => by
    simp only [stS, conjTranspose_mul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S, hS.2, Matrix.one_mul]
  rw [inUnitaryLieAlgebra_iff hS] at *
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, stS_add, stS_smul, m, m, hX, hY]; simp [add_comm]
abbrev UnitaryKFiniteVectors : Submodule ℂ σ.E := LocalHarmonicAnalysis.GlobalFlathSymplectic.KFiniteSubmodule (ur σ) (RealUnitaryMaximalCompact S : Set _)
include hS in
theorem ex_D (u : UnitaryKFiniteVectors σ) : ∃ D : Matrix ι ι ℂ →ₗ[ℝ] UnitaryKFiniteVectors σ,
    ∀ X γ, IsOneParameterSubgroup₂ X γ → HasDerivAt (fun t => σ.ρ (γ t) u.1) (D X).1 0 := by
  obtain ⟨D, h1, h2⟩ := derivK (unitaryGroupIwasawaData hS) σ (u := u.1) u.2
  obtain ⟨L, hL⟩ := unitaryGroupIwasawaData_real_linear hS
  refine ⟨LinearMap.codRestrict ((UnitaryKFiniteVectors σ).restrictScalars ℝ) (D.comp L.toLinearMap) fun X => h1 _,
    fun X γ h => h2 _ _ h.zero ?_⟩
  have := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h.deriv 0 i j)
  simp only [h.zero, mat_one, Matrix.one_mul] at this
  exact this.congr_of_eventuallyEq (.of_forall fun t => (hL _).symm)
def D0 (u : UnitaryKFiniteVectors σ) : Matrix ι ι ℂ →ₗ[ℝ] UnitaryKFiniteVectors σ := (ex_D hS σ u).choose
theorem D0_d (u : UnitaryKFiniteVectors σ) {X γ} (h : IsOneParameterSubgroup₂ X γ) : HasDerivAt (fun t => σ.ρ (γ t) u.1) (D0 hS σ u X).1 0 :=
  (ex_D hS σ u).choose_spec X γ h
theorem D0_add {X} (hX : InUnitaryLieAlgebra S X) (a b) : D0 hS σ (a + b) X = D0 hS σ a X + D0 hS σ b X :=
  let ⟨_, h⟩ := exists_isOneParameterSubgroup hS hX
  Subtype.ext ((D0_d hS σ _ h).unique (by simpa using (D0_d hS σ a h).fun_add (D0_d hS σ b h)))
theorem D0_smul {X} (hX : InUnitaryLieAlgebra S X) (c : ℂ) (a) : D0 hS σ (c • a) X = c • D0 hS σ a X :=
  let ⟨_, h⟩ := exists_isOneParameterSubgroup hS hX
  Subtype.ext ((D0_d hS σ _ h).unique (by simpa using (D0_d hS σ a h).fun_const_smul c))
def reU (S X : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (X + (-1 : ℂ) • stS S X)
def unitaryImaginaryPart (S X : Matrix ι ι ℂ) : Matrix ι ι ℂ := (-Complex.I / 2) • (X + stS S X)
theorem inUnitaryLieAlgebra_realPart (hS : IsHermitianInvolution S) (X) : InUnitaryLieAlgebra S (reU S X) := by
  rw [inUnitaryLieAlgebra_iff hS, reU, stS_smul, stS_add, stS_smul, stS_stS hS]; simp
theorem inUnitaryLieAlgebra_imaginaryPart (hS : IsHermitianInvolution S) (X) : InUnitaryLieAlgebra S (unitaryImaginaryPart S X) := by
  rw [inUnitaryLieAlgebra_iff hS, unitaryImaginaryPart, stS_smul, stS_add, stS_stS hS]; simp; module
theorem unitaryRealPart_smul (c : ℂ) (X) : reU S (c • X) = c.re • reU S X - c.im • unitaryImaginaryPart S X := by
  ext i j
  simp only [reU, unitaryImaginaryPart, stS_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring
theorem unitaryImaginaryPart_smul (c : ℂ) (X) : unitaryImaginaryPart S (c • X) = c.re • unitaryImaginaryPart S X + c.im • reU S X := by
  ext i j
  simp only [reU, unitaryImaginaryPart, stS_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring
def DL : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ (UnitaryKFiniteVectors σ) :=
  LinearMap.mk₂ ℂ (fun X u => D0 hS σ u (reU S X) + Complex.I • D0 hS σ u (unitaryImaginaryPart S X))
    (fun X Y u => by
      rw [show reU S (X + Y) = reU S X + reU S Y by simp only [reU, stS_add]; module,
        show unitaryImaginaryPart S (X + Y) = unitaryImaginaryPart S X + unitaryImaginaryPart S Y by simp only [unitaryImaginaryPart, stS_add]; module, map_add, map_add]; module)
    (fun c X u => by
      rw [unitaryRealPart_smul, unitaryImaginaryPart_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [← Complex.coe_smul]
      match_scalars <;> apply Complex.ext <;> simp)
    (fun X a b => by rw [D0_add hS σ (inUnitaryLieAlgebra_realPart hS X), D0_add hS σ (inUnitaryLieAlgebra_imaginaryPart hS X)]; module)
    fun c X a => by rw [D0_smul hS σ (inUnitaryLieAlgebra_realPart hS X), D0_smul hS σ (inUnitaryLieAlgebra_imaginaryPart hS X)]; module
theorem hasDerivAt_oneParameter_kFinite {X γ} (h : IsOneParameterSubgroup₂ X γ) (u : UnitaryKFiniteVectors σ) : HasDerivAt (fun t => σ.ρ (γ t) u.1) (DL hS σ X u).1 0 := by
  have e := (inUnitaryLieAlgebra_iff hS).1 (inUnitaryLieAlgebra_of_oneParameter h)
  have : DL hS σ X u = D0 hS σ u X := by
    show D0 hS σ u (reU S X) + Complex.I • D0 hS σ u (unitaryImaginaryPart S X) = _
    rw [show reU S X = X by rw [reU, e]; module, unitaryImaginaryPart, e]; simp
  rw [this]; exact D0_d hS σ u h
theorem oneParameter_inv {X : Matrix ι ι ℂ} {γ : ℝ → UC S} (h : IsOneParameterSubgroup₂ X γ) (t) : (γ t)⁻¹ = γ (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← h.add, add_neg_cancel, h.zero])
theorem D_conj (g) {X} (hX : InUnitaryLieAlgebra S X) (u v : UnitaryKFiniteVectors σ) :
    ⟪(DL hS σ (mat g * X * mat g⁻¹) v).1, σ.ρ g u.1⟫_ℂ = -⟪v.1, σ.ρ g (DL hS σ X u).1⟫_ℂ := by
  obtain ⟨γ, hγ⟩ := exists_isOneParameterSubgroup hS hX
  have h1 := (hasDerivAt_oneParameter_kFinite hS σ (isOneParameterSubgroup_conj hγ g) v).inner ℂ (hasDerivAt_const (0 : ℝ) (σ.ρ g u.1))
  have h := hasDerivAt_oneParameter_kFinite hS σ hγ u
  rw [← neg_zero] at h
  have h2 := (hasDerivAt_const (0 : ℝ) v.1).inner ℂ ((((ur σ).L g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (h.scomp 0 (hasDerivAt_neg 0)))
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    show ⟪σ.ρ (g * γ t * g⁻¹) _, _⟫_ℂ = ⟪_, σ.ρ g (σ.ρ _ _)⟫_ℂ
    rw [(ur σ).adj, ← (ur σ).mul, ← (ur σ).mul, ← oneParameter_inv hγ]; congr 3; group))
  simpa [UnitaryContinuousRep.L] using this
theorem D_skew {X} (hX : InUnitaryLieAlgebra S X) (u v : UnitaryKFiniteVectors σ) : ⟪DL hS σ X v, u⟫_ℂ = -⟪v, DL hS σ X u⟫_ℂ := by
  simpa [(ur σ).one] using D_conj hS σ 1 hX u v
theorem derivedAction_commutator {X Y} (hX : InUnitaryLieAlgebra S X) (hY : InUnitaryLieAlgebra S Y) (u : UnitaryKFiniteVectors σ) :
    DL hS σ Y (DL hS σ X u) = DL hS σ (Y * X - X * Y) u + DL hS σ X (DL hS σ Y u) := by
  refine ext_inner_left ℂ fun v => ?_
  obtain ⟨γ, hγ⟩ := exists_isOneParameterSubgroup hS hY
  let L := (LinearMap.toContinuousLinearMap ((UnitaryKFiniteVectors σ).subtype ∘ₗ (LinearMap.flip (DL hS σ) v))).restrictScalars ℝ
  have a : HasDerivAt (fun t => mat (γ t) * X * mat (γ t)⁻¹) (Y * X - X * Y) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
      have e : ∀ a b, HasDerivAt (fun t => mat (γ t)⁻¹ a b) (-Y a b) 0 := fun a b => by
        have h := hγ.deriv 0 a b
        rw [← neg_zero] at h
        simpa [hγ.zero, oneParameter_inv hγ, Function.comp_def] using h.scomp 0 (hasDerivAt_neg 0)
      simp only [mul_apply]
      refine (HasDerivAt.fun_sum fun b _ => (HasDerivAt.fun_sum fun a _ => (hγ.deriv 0 i a).mul_const _).fun_mul
        (e b j)).congr_deriv ?_
      simp [hγ.zero, one_apply, Finset.sum_add_distrib, mul_apply, sub_eq_add_neg]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt 0 a).inner ℂ (hasDerivAt_oneParameter_kFinite hS σ hγ u)
  have h2 := ((hasDerivAt_const (0 : ℝ) v.1).inner ℂ (hasDerivAt_oneParameter_kFinite hS σ hγ (DL hS σ X u))).neg
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => D_conj hS σ _ hX u v))
  simp only [Function.comp, hγ.zero, inv_one, mat_one, Matrix.one_mul, Matrix.mul_one, (ur σ).one, inner_zero_left,
    add_zero] at this
  have b1 := D_skew hS σ hX (DL hS σ Y u) v
  have b2 := D_skew hS σ (inUnitaryLieAlgebra_commutator hS hY hX) u v
  rw [inner_add_right]
  exact neg_injective (this.symm.trans ((congrArg₂ (· + ·) b1 b2).trans (by ring)))
theorem map_commutator_of_unitaryLieAlgebra (hS : IsHermitianInvolution S) {A : Type} [Ring A] [Algebra ℂ A] (L : Matrix ι ι ℂ →ₗ[ℂ] A)
    (h : ∀ X Y, InUnitaryLieAlgebra S X → InUnitaryLieAlgebra S Y → L (X * Y - Y * X) = L X * L Y - L Y * L X) (X Y) :
    L (X * Y - Y * X) = L X * L Y - L Y * L X := by
  induction X using gl_ind hS with
  | h X hX =>
    induction Y using gl_ind hS with
    | h Y hY => exact h X Y hX hY
    | a A B _ _ a b =>
      rw [show X * (A + Complex.I • B) - (A + Complex.I • B) * X = X * A - A * X + Complex.I • (X * B - B * X) by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module, map_add, map_smul, a, b, map_add, map_smul]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
  | a A B _ _ a b =>
    rw [show (A + Complex.I • B) * Y - Y * (A + Complex.I • B) = A * Y - Y * A + Complex.I • (B * Y - Y * B) by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module, map_add, map_smul, a, b, map_add, map_smul]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
end UnitaryWhittaker.Adm
open UnitaryWhittaker.Adm SymplecticTransfer LocalHarmonicAnalysis in
theorem UnitaryWhittaker.exDiff {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : IsHermitianInvolution S) (σ : URep (UC S)) :
    ∃ d : Diff (ur σ), ∀ u, IsKFiniteVector₃ (ur σ) u → u ∈ d.D :=
  ⟨{ D := UnitaryKFiniteVectors σ
     L := DL hS σ
     br := map_commutator_of_unitaryLieAlgebra hS _ fun _ _ hX hY => LinearMap.ext fun u => eq_sub_of_add_eq (derivedAction_commutator hS σ hY hX u).symm
     der := fun _ _ h u => hasDerivAt_oneParameter_kFinite hS σ h u
     compact_stable := fun k hk u hu =>
      have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k u) '' (RealUnitaryMaximalCompact S : Set (UC S)))) := hu
      Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => σ.ρ k u) '' (RealUnitaryMaximalCompact S : Set (UC S))))
        (Submodule.span_mono (by rintro _ ⟨k', h, rfl⟩; exact ⟨k' * k, mul_mem h hk, (ur σ).mul _ _ _⟩))
     kf := fun _ h => h }, fun _ h => h⟩
end
end
section
open Matrix Set
open scoped InnerProductSpace Nat Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Adm
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {π : UnitaryContinuousRep (UC S)} (d : Diff π)
theorem fd_bd (u : d.D) : ∃ C, 0 ≤ C ∧ ∀ X, ∀ w ∈ sp d u, ‖d.L X w‖ ≤ C * ‖X‖ * ‖w‖ := by
  choose A a0 a1 using fun p => lin_bd (MatrixUnitOperator₃ d p ∘ₗ (sp d u).subtype)
  choose B b0 b1 using fun p : ι × ι => lin_bd (Matrix.entryLinearMap ℂ ℂ p.1 p.2)
  refine ⟨∑ j, B j * A j, Finset.sum_nonneg fun j _ => mul_nonneg (b0 j) (a0 j), fun X w hw => ?_⟩
  rw [L_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact (mul_le_mul (b1 j X) (a1 j ⟨w, hw⟩) (norm_nonneg _) (mul_nonneg (b0 j) (norm_nonneg _))).trans_eq (by
    show _ * (_ * ‖w‖) = _; ring)
def HasExponentialDerivativeGrowth (N : ℝ) (w : d.D) : Prop := ∀ Y, InCompactLieAlgebra S Y → ‖Y‖ ≤ 1 → ∃ C, ∀ m, ‖(d.L Y ^ m) w‖ ≤ C * N ^ m
theorem gr_ex (hS : IsHermitianInvolution S) (u : d.D) : ∃ N, 0 < N ∧ HasExponentialDerivativeGrowth d N u := by
  obtain ⟨C, C0, h⟩ := fd_bd d u
  refine ⟨C + 1, by positivity, fun Y hY Y1 => ⟨‖u‖, fun m => ?_⟩⟩
  have : (d.L Y ^ m) u ∈ sp d u ∧ ‖(d.L Y ^ m) u‖ ≤ ‖u‖ * (C + 1) ^ m := by
    induction m with
    | zero => exact ⟨self_mem_sp₂ d _, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨k_st d hS (rK_mem_sp d u) hY.2 _ ih.1, (h _ _ ih.1).trans ?_⟩
      calc _ ≤ (C + 1) * (‖u‖ * (C + 1) ^ m) := by gcongr; exacts [by nlinarith, ih.2]
        _ = _ := by ring
  exact this.2
theorem gr_step (hS : IsHermitianInvolution S) {N} (hN : 0 < N) {u} (hu : HasExponentialDerivativeGrowth d N u) (X) : HasExponentialDerivativeGrowth d (N + 2) (d.L X u) := fun Y hY Y1 => by
  obtain ⟨C, C0, h⟩ := fd_bd d u
  have k : ∀ m X, ∀ w ∈ sp d u, (∃ C, ∀ m, ‖(d.L Y ^ m) w‖ ≤ C * N ^ m) →
      ‖(d.L Y ^ m) (d.L X w)‖ ≤ C * ‖X‖ * ‖w‖ * (N + 2) ^ m := fun m => by
    induction m with
    | zero => exact fun X w a _ => by simpa using h X w a
    | succ m ih =>
      rintro X w a ⟨C', b⟩
      have b1 := skew_bd _ (L_skew d hS hY.inG) hN b
      have b2 : ‖Y * X - X * Y‖ ≤ 2 * ‖X‖ := by
        nlinarith [norm_sub_le (Y * X) (X * Y), norm_mul_le Y X, norm_mul_le X Y, norm_nonneg X]
      rw [pow_succ, Module.End.mul_apply, show d.L Y (d.L X w) = d.L (Y * X - X * Y) w + d.L X (d.L Y w) by
        rw [d.br]; simp, map_add]
      refine (norm_add_le _ _).trans ((add_le_add (ih _ w a ⟨C', b⟩) (ih X _ (k_st d hS (rK_mem_sp d u) hY.2 _ a)
        ⟨C' * N, fun m => by simpa [pow_succ, mul_assoc, mul_comm N] using b (m + 1)⟩)).trans ?_)
      calc _ ≤ C * (2 * ‖X‖) * ‖w‖ * (N + 2) ^ m + C * ‖X‖ * (N * ‖w‖) * (N + 2) ^ m := by gcongr
        _ = _ := by ring
  exact ⟨_, fun m => k m X u (self_mem_sp₂ d _) (hu Y hY Y1)⟩
theorem gr_K (hS : IsHermitianInvolution S) {Y} (hY : S * Y = Y * S) :
    ∃ c, 0 ≤ c ∧ ∀ N, 0 < N → ∀ u, HasExponentialDerivativeGrowth d N u → ‖d.L Y u‖ ≤ c * (N * ‖u‖) := by
  have k : ∀ A, InCompactLieAlgebra S A → ∀ N, 0 < N → ∀ u, HasExponentialDerivativeGrowth d N u → ‖d.L A u‖ ≤ (‖A‖ + 1) * (N * ‖u‖) := fun A hA N hN u hu => by
    have p : 0 < ‖A‖ + 1 := by positivity
    have h' : InCompactLieAlgebra S ((((‖A‖ + 1)⁻¹ : ℝ) : ℂ) • A) :=
      ⟨by rw [conjTranspose_smul, hA.1, smul_neg, Complex.star_def, Complex.conj_ofReal],
        by rw [Matrix.mul_smul, Matrix.smul_mul, hA.2]⟩
    obtain ⟨C, h⟩ := hu _ h' (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p]; linarith)
    have := skew_bd _ (L_skew d hS h'.inG) hN h
    rwa [map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ p] at this
  obtain ⟨A, B, a, b, rfl⟩ := k_dec hS hY
  refine ⟨‖A‖ + 1 + (‖B‖ + 1), by positivity, fun N hN u hu => ?_⟩
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (k A a N hN u hu) ?_)
  rw [norm_smul, Complex.norm_I, one_mul]; exact k B b N hN u hu
theorem gr_bd (hS : IsHermitianInvolution S) {c : ℂ} (hc : (ElementaryImageMatrix d.L ^ 2).trace = algebraMap ℂ _ c) (X) :
    ∃ R : ℝ, 0 < R ∧ ∀ N, 0 < N → ∀ u, HasExponentialDerivativeGrowth d N u → ‖d.L X u‖ ≤ R * (1 + N) * ‖u‖ := by
  let E : ι × ι → Matrix ι ι ℂ := fun p => single p.1 p.2 1
  let y : ι × ι → Matrix ι ι ℂ := fun p => (1 / 2 : ℂ) • (E p + S * E p * S)
  choose a a0 ha using fun p => gr_K d hS (Y := y p) (by
    simp only [y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hS.2,
      Matrix.one_mul]
    rw [Matrix.mul_assoc _ S S, hS.2, Matrix.mul_one, add_comm])
  set B := ∑ p, a p ^ 2
  have B0 : 0 ≤ B := by positivity
  set A : ℝ := B + ‖c‖ + 1
  have R0 : 0 ≤ ∑ p : ι × ι, ‖X p.1 p.2‖ * (a p + A) := Finset.sum_nonneg fun p _ => by have := a0 p; positivity
  refine ⟨(∑ p : ι × ι, ‖X p.1 p.2‖ * (a p + A)) + 1, by positivity, fun N hN u hu => ?_⟩
  let q : ι × ι → d.D := fun i => d.L (E i - y i) u
  have e1 : ∀ i, d.L (E i) u = d.L (y i) u + q i := fun i => by simp [q]
  have e2 : ∀ i, d.L (S * E i * S) u = d.L (y i) u - q i := fun i => by
    rw [show S * E i * S = y i - (E i - y i) by simp only [y]; module, map_sub]; rfl
  have s : ∑ i, ‖q i‖ ^ 2 ≤ ∑ i, ‖d.L (y i) u‖ ^ 2 + ‖c‖ * ‖u‖ ^ 2 := by
    have h1 : RCLike.re ⟪(ElementaryImageMatrix d.L ^ 2).trace u, u⟫_ℂ = ∑ i, (‖d.L (y i) u‖ ^ 2 - ‖q i‖ ^ 2) := by
      rw [Fintype.sum_prod_type_right]
      simp only [sq (ElementaryImageMatrix d.L), trace, diag_apply, mul_apply, LinearMap.sum_apply, sum_inner, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      show RCLike.re ⟪d.L _ (d.L (E (j, i)) u), u⟫_ℂ = _
      rw [L_adj d hS, stS, conjTranspose_single, star_one, e1, e2 (j, i), inner_add_left, inner_sub_right, inner_sub_right]
      simp only [map_sub, map_add, inner_self_eq_norm_sq, inner_re_symm (q _)]; ring
    have h2 : -RCLike.re ⟪(ElementaryImageMatrix d.L ^ 2).trace u, u⟫_ℂ ≤ ‖c‖ * ‖u‖ ^ 2 := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (by rw [hc, Module.algebraMap_end_apply, norm_smul]; ring)))
    rw [h1, Finset.sum_sub_distrib] at h2; linarith
  have pb : ∀ i, ‖q i‖ ≤ A * (1 + N) * ‖u‖ := fun i => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      ((Finset.single_le_sum (f := fun i => ‖q i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (s.trans ?_))
    have : ∑ i, ‖d.L (y i) u‖ ^ 2 ≤ B * (N * ‖u‖) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ha i N hN u hu) 2
    have a1 : B * N ^ 2 + ‖c‖ ≤ (A * (1 + N)) ^ 2 := by
      have h3 : A * (1 + N) ^ 2 ≤ (A * (1 + N)) ^ 2 := by
        rw [mul_pow]; gcongr; nlinarith [norm_nonneg c, show A = B + ‖c‖ + 1 from rfl]
      refine le_trans ?_ h3
      simp only [A]; nlinarith [norm_nonneg c, mul_nonneg B0 hN.le, mul_nonneg (norm_nonneg c) hN.le,
        mul_nonneg (norm_nonneg c) (sq_nonneg N)]
    nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖u‖)]
  rw [L_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j => ‖X j.1 j.2‖ * (a j + A) * ((1 + N) * ‖u‖))
    fun j _ => ?_).trans ?_)
  · rw [norm_smul, mul_assoc, show MatrixUnitOperator₃ d j u = _ from e1 j]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    nlinarith [pb j, ha j N hN u hu, mul_nonneg (a0 j) (norm_nonneg u)]
  · rw [← Finset.sum_mul]; nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + N) (norm_nonneg u)]
theorem exp_orth (hS : IsHermitianInvolution S) {c : ℂ} (hc : (ElementaryImageMatrix d.L ^ 2).trace = algebraMap ℂ _ c) {X γ} (hγ : IsOneParameterSubgroup₂ X γ) (u : d.D)
    (v : π.E) (h : ∀ m, ⟪v, ((d.L X ^ m) u).1⟫_ℂ = 0) : ⟪v, π.ρ (γ 1) u.1⟫_ℂ = 0 := by
  obtain ⟨N, hN, hu⟩ := gr_ex d hS u
  obtain ⟨R, hR, hb⟩ := gr_bd d hS hc X
  have k : ∀ m : ℕ, HasExponentialDerivativeGrowth d (N + m * 2) ((d.L X ^ m) u) ∧ ‖(d.L X ^ m) u‖ ≤ ‖u‖ * (R * (1 + N + 2)) ^ m * m ! := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨by simpa [add_mul, add_assoc] using gr_step d hS (by positivity) ih.1 X, (hb _ (by positivity) _ ih.1).trans ?_⟩
      have : 1 + (N + m * 2) ≤ (1 + N + 2) * (m + 1) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc _ ≤ R * ((1 + N + 2) * (m + 1)) * (‖u‖ * (R * (1 + N + 2)) ^ m * m !) := by gcongr; exact ih.2
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  refine eq_zero_of_factorial_deriv_bound (f := fun m t => ⟪v, π.ρ (γ t) ((d.L X ^ m) u).1⟫_ℂ) (C := ‖v‖ * ‖u‖) (R := R * (1 + N + 2))
    (fun m t => ?_) (by positivity) (fun m t => (norm_inner_le_norm _ _).trans ?_) fun m => by
      simpa [hγ.zero] using h m
  · simpa [pow_succ'] using (hasDerivAt_const t v).inner ℂ (L_der d hγ ((d.L X ^ m) u) t)
  · rw [LinearIsometryEquiv.norm_map, mul_assoc, mul_assoc, ← mul_assoc ‖u‖]
    exact mul_le_mul_of_nonneg_left (k m).2 (norm_nonneg _)
theorem orth_CI (hS : IsHermitianInvolution S) {c : ℂ} (hc : (ElementaryImageMatrix d.L ^ 2).trace = algebraMap ℂ _ c) {Q : Submodule ℂ d.D}
    (hK : ∀ k, ∀ x ∈ Q, rK d k x ∈ Q) (hL : ∀ X, ∀ x ∈ Q, d.L X x ∈ Q) : π.IsClosedInvariant (Q.map d.D.subtype)ᗮ :=
  ⟨Submodule.isClosed_orthogonal _, fun g v hv => (Submodule.mem_orthogonal _ _).2 (by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨X, γ, -, hγ, k, hk, e⟩ := polar hS g⁻¹
    rw [← inv_inv g, ← π.adj, e, π.mul, inner_eq_zero_symm]
    refine exp_orth d hS hc hγ (rK d ⟨k, hk⟩ u) v fun m => inner_eq_zero_symm.1 (hv _ ⟨_, ?_, rfl⟩)
    induction m with
    | zero => exact hK _ _ hu
    | succ m ih => rw [pow_succ']; exact hL _ _ ih)⟩
variable (π) in
def Iso (T : Submodule ℂ (RealUnitaryMaximalCompact S → ℂ)) : Submodule ℂ π.E where
  carrier := {x | ∀ z, (fun k : RealUnitaryMaximalCompact S => ⟪z, π.ρ k.1⁻¹ x⟫_ℂ) ∈ T}
  zero_mem' := fun z => by simp only [map_zero, inner_zero_right]; exact T.zero_mem
  add_mem' := fun a b z => by simp only [map_add, inner_add_right]; exact T.add_mem (a z) (b z)
  smul_mem' := fun c _ a z => by simp only [map_smul, inner_smul_right]; exact T.smul_mem c (a z)
theorem LT_ex {w : π.E} (h : IsKFiniteVector₃ π w) : ∃ T : Submodule ℂ (RealUnitaryMaximalCompact S → ℂ), FiniteDimensional ℂ T ∧ w ∈ Iso π T :=
  have : FiniteDimensional ℂ _ := h
  @coef_fd _ _ _ _ (fun k : RealUnitaryMaximalCompact S => π.ρ k.1⁻¹ w) (Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ ((fun k => π.ρ k w) '' (RealUnitaryMaximalCompact S : Set (UC S))))
    (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, inv_mem k.2, rfl⟩)))
theorem LT_proj {T} {U : Submodule ℂ π.E} [U.HasOrthogonalProjection] (hU : ∀ k ∈ RealUnitaryMaximalCompact S, ∀ x ∈ U, π.ρ k x ∈ U) {x}
    (hx : x ∈ Iso π T) : U.starProjection x ∈ Iso π T := fun z => by
  have : ∀ k : RealUnitaryMaximalCompact S, π.ρ k.1⁻¹ (U.starProjection x) = U.starProjection (π.ρ k.1⁻¹ x) := fun k =>
    (proj_comm U (π.L k.1⁻¹) (hU _ (inv_mem k.2)) (π.orth_inv (hU _ (inv_mem (inv_mem k.2)))) x).symm
  simp only [this, ← Submodule.inner_starProjection_left_eq_right]
  exact hx _
theorem back {Q : Submodule ℂ d.D} (hK : ∀ k, ∀ x ∈ Q, rK d k x ∈ Q) {T}
    [FiniteDimensional ℂ ↥(Q.map d.D.subtype ⊓ Iso π T)] {w} (h1 : w ∈ (Q.map d.D.subtype)ᗮᗮ) (h2 : w ∈ Iso π T) :
    w ∈ Q.map d.D.subtype := by
  set A := Q.map d.D.subtype ⊓ Iso π T
  have m := A.starProjection_apply_mem w
  have zL : w - A.starProjection w ∈ Iso π T := sub_mem h2 m.2
  have z : w - A.starProjection w ∈ (Q.map d.D.subtype)ᗮ := (Submodule.mem_orthogonal _ _).2 (by
    rintro _ ⟨q, hq, rfl⟩
    let U := (sp d q).map d.D.subtype
    have le : U ≤ Q.map d.D.subtype := Submodule.map_mono (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hK k _ hq))
    have m : U.starProjection (w - A.starProjection w) ∈ A := ⟨le (U.starProjection_apply_mem _), LT_proj (by
      rintro k hk _ ⟨x, hx, rfl⟩; exact ⟨_, rK_mem_sp d q ⟨k, hk⟩ x hx, rfl⟩) zL⟩
    have e := A.sub_starProjection_mem_orthogonal w _ m
    set y := w - A.starProjection w
    have e2 := U.sub_starProjection_mem_orthogonal y
    have p0 : U.starProjection y = 0 := by
      have := e2 _ (U.starProjection_apply_mem y)
      rw [inner_sub_right, e, zero_sub, neg_eq_zero] at this
      exact inner_self_eq_zero.1 this
    simpa [p0] using e2 _ ⟨q, self_mem_sp₂ d q, rfl⟩)
  rw [sub_eq_zero.1 (inner_self_eq_zero.1 (sub_mem h1 (Submodule.le_orthogonal_orthogonal _ m.1) _ z))]
  exact m.1
end UnitaryWhittaker.Adm
theorem UnitaryWhittaker.stAdm : UnitaryWhittaker.StAdm := fun ι _ _ S hS π d tr ℓ hℓ => by
  open UnitaryWhittaker.Adm in
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hℓ
  let Q := ⨆ m, WordLengthFiltration₂ d (sp d v) m
  have mQ : ∀ x, x ∈ Q ↔ ∃ m, x ∈ WordLengthFiltration₂ d (sp d v) m := fun x =>
    Submodule.mem_iSup_of_directed _ (monotone_nat_of_le_succ (Vf_le_succ d)).directed_le
  have QK : ∀ k, ∀ x ∈ Q, rK d k x ∈ Q := fun k x hx =>
    let ⟨m, h⟩ := (mQ x).1 hx; (mQ _).2 ⟨m, rK_mem_Vf d hS (rK_mem_sp d v) m k x h⟩
  have QL : ∀ X, ∀ x ∈ Q, d.L X x ∈ Q := fun X x hx => let ⟨m, h⟩ := (mQ x).1 hx; (mQ _).2 ⟨_, L_mem_Vf_succ d X m x h⟩
  have fd : ∀ T : Submodule ℂ (RealUnitaryMaximalCompact S → ℂ), FiniteDimensional ℂ T → FiniteDimensional ℂ ↥(Q.map d.D.subtype ⊓ Iso π T) :=
    fun T _ => by
      obtain ⟨m, h⟩ := adm d hS tr (rK_mem_sp d v) T
      refine Submodule.finiteDimensional_of_le (S₂ := (WordLengthFiltration₂ d (sp d v) m).map d.D.subtype) ?_
      rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
      obtain ⟨n, hn⟩ := (mQ x).1 hx
      exact ⟨x, h n x hn fun z => h2 z.1, rfl⟩
  obtain ⟨c, hc⟩ := tr 2
  have H0 := (orth_CI d hS hc QK QL).orth
  obtain ⟨T, fT, hT⟩ := LT_ex (d.kf _ v.2)
  have := fd T fT
  let 𝒲 := {W : Submodule ℂ π.E // π.IsClosedInvariant W ∧ W ≤ (Q.map d.D.subtype)ᗮᗮ ∧ ∃ x : d.D, x.1 ∈ W ⊓ Iso π T ∧ ℓ x ≠ 0}
  have : Nonempty 𝒲 := ⟨_, H0, le_rfl, v, ⟨Submodule.le_orthogonal_orthogonal _
    ⟨v, (mQ v).2 ⟨1, act_mem_wordLengthFiltration d (l := []) one_pos (self_mem_sp₂ d v)⟩, rfl⟩, hT⟩, hv⟩
  obtain ⟨⟨W, w1, w2, x, ⟨x1, x2⟩, x3⟩, mn⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : 𝒲 => True)
    (fun W => Module.finrank ℂ ↥(W.1 ⊓ Iso π T)) ⟨Classical.arbitrary _, trivial⟩
  have fW : FiniteDimensional ℂ ↥(W ⊓ Iso π T) := Submodule.finiteDimensional_of_le (S₂ := Q.map d.D.subtype ⊓ Iso π T)
    fun y hy => ⟨back d QK (w2 hy.1) hy.2, hy.2⟩
  let G := Submodule.span ℂ (range fun g => π.ρ g x.1)
  have le : ∀ W', π.IsClosedInvariant W' → x.1 ∈ W' → Gᗮᗮ ≤ W' := fun W' a b => by
    have := a.hop
    rw [← W'.orthogonal_orthogonal]
    exact Submodule.orthogonal_le (Submodule.orthogonal_le (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact a.2 g _ b)))
  have G1 : π.IsClosedInvariant Gᗮᗮ := LocalHarmonicAnalysis.UnitaryContinuousRep.IsClosedInvariant.orth ⟨Submodule.isClosed_orthogonal _, fun g => π.orth_inv
    ((Submodule.span_le (p := G.comap (π.L g⁻¹).toLinearMap)).2 (by
      rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g⁻¹ * h, π.mul _ _ _⟩))⟩
  have xG : x.1 ∈ Gᗮᗮ := Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span ⟨1, π.one _⟩)
  have GW := le W w1 x1
  have key : ∀ W', π.IsClosedInvariant W' → W' ≤ Gᗮᗮ → ∀ y : d.D, y.1 ∈ W' ⊓ Iso π T → ℓ y ≠ 0 → Gᗮᗮ ≤ W' := fun W' a b y c e => by
    have l : W' ⊓ Iso π T ≤ W ⊓ Iso π T := inf_le_inf_right _ (b.trans GW)
    have := Submodule.eq_of_le_of_finrank_le l
      (mn.2 (j := ⟨W', a, (b.trans GW).trans w2, y, c, e⟩) trivial (Submodule.finrank_mono l))
    exact le W' a (this.ge ⟨x1, x2⟩).1
  refine ⟨Gᗮᗮ, ⟨G1, fun e => x3 ?_, fun W' a b => ?_⟩, fun y hy h => ?_, x, xG, x3⟩
  · rw [show x = 0 from Subtype.ext (e.le xG), map_zero]
  · have := b.hop
    have m := W'.starProjection_apply_mem x.1
    have mL := LT_proj (U := W') (fun k _ => b.2 k) x2
    obtain ⟨y, -, hy⟩ := back d QK (w2 (GW (a m))) mL
    replace hy : y.1 = W'.starProjection x.1 := hy
    by_cases e : ℓ y = 0
    · have := key _ (G1.inf b.orth) inf_le_left (x - y) (by
        rw [Submodule.coe_sub, hy]
        exact ⟨⟨sub_mem xG (a m), W'.sub_starProjection_mem_orthogonal _⟩, sub_mem x2 mL⟩) (by rwa [map_sub, e, sub_zero])
      exact .inl (eq_bot_iff.2 fun z hz => inner_self_eq_zero.1 ((this (a hz)).2 z hz))
    · exact .inr (le_antisymm a (key _ b a y (hy ▸ ⟨m, mL⟩) e))
  · obtain ⟨T', f', h'⟩ := LT_ex h
    have := fd T' f'
    obtain ⟨z, -, rfl⟩ := back d QK (w2 (GW hy)) h'
    exact z.2
end
end
section
end
