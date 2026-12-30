import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreOrbits
import Gln.Functoriality.Statements.AutomorphicForms.Growth.CasimirEstimates
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SmoothKFinite
section
open NumberField Matrix Submodule
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.LeviCentreFiniteness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open RamanujanSelberg.CapelliOperatorCalculus (dd)
open SymplecticTransfer (rt)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc dlt)
open Cen
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
section cir
variable {n : ℕ}
def Cir (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (GLFin n 𝕜) := {k | ∃ s : 𝕜, k.val = s • 1 ∧ ‖s‖ = 1}
theorem mem_unitary_of_mem_circle {k : GLFin n 𝕜} (h : k ∈ Cir n 𝕜) : k ∈ UnitaryMaximalCompact 𝕜 (Fin n) := by
  obtain ⟨s, hx, hs⟩ := h
  exact mem_unitaryMaximalCompact.2 (by rw [hx, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, RCLike.star_def, RCLike.conj_mul, hs]; simp)
theorem circle_mul_mem {a b : GLFin n 𝕜} (ha : a ∈ Cir n 𝕜) (hb : b ∈ Cir n 𝕜) : a * b ∈ Cir n 𝕜 := by
  obtain ⟨s, hx, hs⟩ := ha
  obtain ⟨t, hy, ht⟩ := hb
  exact ⟨s * t, by rw [Units.val_mul, hx, hy, smul_mul_smul_comm, one_mul], by rw [norm_mul, hs, ht, one_mul]⟩
theorem one_mem_circle_subgroup : (1 : GLFin n 𝕜) ∈ Cir n 𝕜 := ⟨1, by simp, by simp⟩
theorem expG_I_mem_circle (t : ℝ) : matrixExpGL ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ n 𝕜)) t ∈ Cir n 𝕜 := ⟨_, exp_sc _ t, by
  have : star ((t : 𝕜) * RCLike.I) = -((t : 𝕜) * RCLike.I) := by simp
  exact CStarRing.norm_of_mem_unitary (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint this)⟩
theorem exp_one (t : ℝ) : (matrixExpGL (1 : SquareMatrix₇ n 𝕜) t).val = ((Real.exp t : ℝ) : 𝕜) • 1 := by
  have := exp_sc (n := n) (1 : 𝕜) t
  rw [one_smul, mul_one] at this
  rw [this, Real.exp_eq_exp_ℝ]
  congr 1
  exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal t).symm
theorem Dz_rt_comm_of_ctr (j : GLFin n 𝕜 →* GK K n) {h : GK K n} (c : IsCentralElement h) (φ : Fa K n) : HolomorphicCentralDerivative j (rt h φ) = rt h (HolomorphicCentralDerivative j φ) := by
  unfold HolomorphicCentralDerivative
  rw [← rt_lieD_of_isCentralElement _ _ c, ← rt_lieD_of_isCentralElement _ _ c]
  rfl
theorem centralDeriv_add {j : GLFin n 𝕜 →* GK K n} {φ ψ : Fa K n} (s : SmoothAt j φ) (s' : SmoothAt j ψ) :
    HolomorphicCentralDerivative j (φ + ψ) = HolomorphicCentralDerivative j φ + HolomorphicCentralDerivative j ψ := funext fun g => by
  simp only [HolomorphicCentralDerivative, lie_add s s', Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
theorem centralDeriv_smul (j : GLFin n 𝕜 →* GK K n) (c : ℂ) (φ : Fa K n) : HolomorphicCentralDerivative j (c • φ) = c • HolomorphicCentralDerivative j φ := funext fun g => by
  simp only [HolomorphicCentralDerivative, Cen.lie_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
end cir
variable {r : ℕ} {m : Fin r → ℕ} {i : Fin r} (j : GLFin (m i) 𝕜 →* GK K (m i))
def cmM (k : GLFin (m i) 𝕜) : AdelicLevi K m := Pi.mulSingle i (j k)
theorem cm_mul (a b : GLFin (m i) 𝕜) : cmM j (a * b) = cmM j a * cmM j b := by simp only [cmM, map_mul, Pi.mulSingle_mul]
theorem cm_one : cmM j (1 : GLFin (m i) 𝕜) = 1 := by simp [cmM]
theorem rightTranslate_blockInclusion_mul (a b : GLFin (m i) 𝕜) (Ψ : AdelicLeviFunction K m) : rt (cmM j a) (rt (cmM j b) Ψ) = rt (cmM j (a * b)) Ψ := funext fun y => by
  show Ψ (y * cmM j a * cmM j b) = Ψ (y * cmM j (a * b))
  rw [cm_mul, mul_assoc]
theorem cm_val (Ψ : AdelicLeviFunction K m) (y : AdelicLevi K m) (k : GLFin (m i) 𝕜) : rt (cmM j k) Ψ y = vr Ψ i y (y i * j k) := congrArg Ψ (mul_mulSingle_eq_update y i _)
theorem cm_at (y : AdelicLevi K m) (k : GLFin (m i) 𝕜) : (y * cmM j k) i = y i * j k := by simp [cmM]
variable {j}
theorem cm_K (kj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), j k ∈ StandardMaximalCompactAdelic K (m i)) {c} (h : c ∈ Cir (m i) 𝕜) (l : Fin r) : cmM j c l ∈ StandardMaximalCompactAdelic K _ := by
  by_cases e : l = i
  · subst e; simpa [cmM] using kj c (mem_unitary_of_mem_circle h)
  · simp only [cmM, Pi.mulSingle_eq_of_ne e]; exact one_mem _
variable (j)
def RcM (R : Submodule ℂ (AdelicLeviFunction K m)) : Submodule ℂ (AdelicLeviFunction K m) :=
  span ℂ (⋃ c : Cir (m i) 𝕜, rtM (cmM j c.1) '' (R : Set (AdelicLeviFunction K m)))
variable {j} {R : Submodule ℂ (AdelicLeviFunction K m)}
theorem slc_rt_levG_cmM (kj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), j k ∈ StandardMaximalCompactAdelic K (m i)) {c} (h : c ∈ Cir (m i) 𝕜) (φ : Fa K (∑ i, m i)) :
    slc (rt (adelicBlockDiagonal₂ (cmM j c)) φ) = rtM (cmM j c) (slc φ) := by
  rw [slc_rt_levG, leviModulus_eq_one_of_maximalCompact (cm_K kj h), leviRightTranslate_apply]
  exact one_smul ℂ _
theorem orb_fd (kj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), j k ∈ StandardMaximalCompactAdelic K (m i)) {φ : Fa K (∑ i, m i)} (hφ : Fin' φ) :
    FiniteDimensional ℂ (span ℂ (Set.range fun c : Cir (m i) 𝕜 => rtM (cmM j c.1) (slc φ))) := by
  let N : Submodule ℂ (Fa K (∑ i, m i)) := span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set (GK K (∑ i, m i))))
  have : FiniteDimensional ℂ N := finiteUnder_of_finiteVector hφ
  have le : span ℂ (Set.range fun c : Cir (m i) 𝕜 => rtM (cmM j c.1) (slc φ)) ≤ Submodule.map (slc (K := K) (m := m)) N := by
    refine span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    exact Submodule.mem_map.2 ⟨rt (adelicBlockDiagonal₂ (cmM j c.1)) φ, subset_span ⟨_, leviEmbedding_mem_maximalCompact₂ (cm_K kj c.2), rfl⟩, slc_rt_levG_cmM kj c.2 φ⟩
  exact finiteDimensional_of_le le
theorem rc_fd [FiniteDimensional ℂ R] (kj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), j k ∈ StandardMaximalCompactAdelic K (m i))
    (hR : ∀ Φ ∈ R, ∃ φ, Fin' φ ∧ slc φ = Φ) : FiniteDimensional ℂ (RcM j R) :=
  fd_orbit (fun c : Cir (m i) 𝕜 => rtM (cmM j c.1)) R fun Φ hΦ => by
    obtain ⟨φ, hφ, rfl⟩ := hR Φ hΦ
    exact orb_fd kj hφ
theorem rc_gen {c} (h : c ∈ Cir (m i) 𝕜) {Φ} (hΦ : Φ ∈ R) : rt (cmM j c) Φ ∈ RcM j R :=
  subset_span (Set.mem_iUnion.2 ⟨⟨c, h⟩, Φ, hΦ, rfl⟩)
theorem rc_le : R ≤ RcM j R := fun Φ hΦ => by
  have := rc_gen (j := j) one_mem_circle_subgroup hΦ
  rwa [cm_one, show rt (1 : AdelicLevi K m) Φ = Φ from funext fun y => congrArg Φ (mul_one y)] at this
theorem rc_st {c} (h : c ∈ Cir (m i) 𝕜) {Ψ} (hΨ : Ψ ∈ RcM j R) : rt (cmM j c) Ψ ∈ RcM j R := by
  show rtM (cmM j c) Ψ ∈ RcM j R
  induction hΨ using span_induction with
  | mem x a =>
    obtain ⟨c', Φ, hΦ, rfl⟩ := Set.mem_iUnion.1 a
    rw [leviRightTranslate_apply, leviRightTranslate_apply, rightTranslate_blockInclusion_mul]
    exact rc_gen (circle_mul_mem h c'.2) hΦ
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | smul a x _ p => rw [map_smul]; exact smul_mem _ _ p
theorem rc_sl (kj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), j k ∈ StandardMaximalCompactAdelic K (m i)) (hR : ∀ Φ ∈ R, ∀ y, Fin' (vr Φ i y)) {Ψ} (hΨ : Ψ ∈ RcM j R) :
    ∀ y, Fin' (vr Ψ i y) := by
  induction hΨ using span_induction with
  | mem x a =>
    obtain ⟨c, Φ, hΦ, rfl⟩ := Set.mem_iUnion.1 a
    intro y
    rw [leviRightTranslate_apply, cmM, inVariable_rightTranslate_mulSingle]
    exact finiteVector_rightTranslate_maximalCompact (hR Φ hΦ y) (kj _ (mem_unitary_of_mem_circle c.2))
  | zero => exact fun y => fin_zero
  | add x y _ _ p q => exact fun l => fin_add (p l) (q l)
  | smul a x _ p => exact fun l => fin_smul a (p l)
theorem holomorphicCentralDeriv_mem_circleSpan (ct : ∀ (x : GLFin (m i) 𝕜) (s : 𝕜), x.val = s • 1 → IsCentralElement (j x)) (hd : ∀ Φ ∈ R, holomorphicCentralDerivInVariable i j Φ ∈ R)
    (sR : ∀ Ψ ∈ RcM j R, ∀ y, SmoothAt j (vr Ψ i y)) {Ψ} (hΨ : Ψ ∈ RcM j R) : holomorphicCentralDerivInVariable i j Ψ ∈ RcM j R := by
  induction hΨ using span_induction with
  | mem x a =>
    obtain ⟨c, Φ, hΦ, rfl⟩ := Set.mem_iUnion.1 a
    have e : holomorphicCentralDerivInVariable i j (rtM (cmM j c.1) Φ) = rt (cmM j c.1) (holomorphicCentralDerivInVariable i j Φ) := funext fun y => by
      show HolomorphicCentralDerivative j (vr (rt (cmM j c.1) Φ) i y) (y i) = HolomorphicCentralDerivative j (vr Φ i (y * cmM j c.1)) ((y * cmM j c.1) i)
      obtain ⟨s, hs, -⟩ := c.2
      rw [cmM, inVariable_rightTranslate_mulSingle, Dz_rt_comm_of_ctr j (ct _ _ hs), vr_mul_mulSingle, ← cmM, cm_at]
      rfl
    rw [e]
    exact rc_gen c.2 (hd Φ hΦ)
  | zero =>
    have e : holomorphicCentralDerivInVariable i j (0 : AdelicLeviFunction K m) = 0 := funext fun y => by
      have := congrFun (centralDeriv_smul j 0 (0 : Fa K (m i))) (y i)
      show HolomorphicCentralDerivative j (0 : Fa K (m i)) (y i) = 0
      simpa using this
    rw [e]; exact zero_mem _
  | add x y hx hy p q =>
    have e : holomorphicCentralDerivInVariable i j (x + y) = holomorphicCentralDerivInVariable i j x + holomorphicCentralDerivInVariable i j y := funext fun l => congrFun (centralDeriv_add (sR x hx l) (sR y hy l)) (l i)
    rw [e]; exact add_mem p q
  | smul a x _ p =>
    have e : holomorphicCentralDerivInVariable i j (a • x) = a • holomorphicCentralDerivInVariable i j x := funext fun l => congrFun (centralDeriv_smul j a (vr x i l)) (l i)
    rw [e]; exact smul_mem _ _ p
theorem lieDeriv_I_mem_circleSpan [FiniteDimensional ℂ (RcM j R)] (sR : ∀ Ψ ∈ RcM j R, ∀ y, SmoothAt j (vr Ψ i y)) {Ψ} (hΨ : Ψ ∈ RcM j R) :
    lfM i j ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ (m i) 𝕜)) Ψ ∈ RcM j R :=
  CasimirEstimates.der_mem (RcM j R) (f := fun t => rt (cmM j (matrixExpGL ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ (m i) 𝕜)) t)) Ψ)
    (fun t => rc_st (expG_I_mem_circle t) hΨ) fun y => by
    have a := hasDerivAt_lieD_zero (sR Ψ hΨ y) ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ (m i) 𝕜)) (y i)
    have e : (fun t => rt (cmM j (matrixExpGL ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ (m i) 𝕜)) t)) Ψ y) =
        fun t => vr Ψ i y (y i * j (matrixExpGL ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ (m i) 𝕜)) t)) := funext fun t => cm_val j _ _ _
    rw [e]
    exact a
theorem lieDerivInVariable_one_eq {Ψ : AdelicLeviFunction K m} : lfM i j (1 : SquareMatrix₇ (m i) 𝕜) Ψ =
    (dd 𝕜)⁻¹ • holomorphicCentralDerivInVariable i j Ψ + Complex.I • lfM i j ((RCLike.I : 𝕜) • (1 : SquareMatrix₇ (m i) 𝕜)) Ψ := funext fun y => by
  have d0 : dd 𝕜 ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  simp only [lfM, holomorphicCentralDerivInVariable, HolomorphicCentralDerivative, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [inv_mul_cancel_left₀ d0]; ring
theorem rightTranslate_exp_one_mem_circleSpan [FiniteDimensional ℂ (RcM j R)] (sR : ∀ Ψ ∈ RcM j R, ∀ y, SmoothAt j (vr Ψ i y))
    (l1 : ∀ Ψ ∈ RcM j R, lfM i j (1 : SquareMatrix₇ (m i) 𝕜) Ψ ∈ RcM j R) (t : ℝ) {Ψ} (hΨ : Ψ ∈ RcM j R) :
    rt (cmM j (matrixExpGL (1 : SquareMatrix₇ (m i) 𝕜) t)) Ψ ∈ RcM j R :=
  flow_gen (RcM j R) (fun t y => y * cmM j (matrixExpGL (1 : SquareMatrix₇ (m i) 𝕜) t)) (fun y => by rw [expG_zero, cm_one, mul_one]) (lfM i j 1) l1
    (fun φ hφ x t => by
      have a := ScalarSubquotient.der_t (sR φ hφ x) 1 (x i) t
      have e : lfM i j 1 φ (x * cmM j (matrixExpGL (1 : SquareMatrix₇ (m i) 𝕜) t)) = lieDerivativeAlong j 1 (vr φ i x) (x i * j (matrixExpGL 1 t)) := by
        show lieDerivativeAlong j 1 (vr φ i (x * cmM j _)) ((x * cmM j _) i) = _
        rw [cm_at, cmM, vr_mul_mulSingle]
      rw [e]
      have e2 : (fun t => φ (x * cmM j (matrixExpGL (1 : SquareMatrix₇ (m i) 𝕜) t))) = fun t => vr φ i x (x i * j (matrixExpGL 1 t)) :=
        funext fun t => cm_val j φ x _
      rw [e2]
      exact a) t Ψ hΨ
theorem rc_all (fl : ∀ t : ℝ, ∀ Ψ ∈ RcM j R, rt (cmM j (matrixExpGL (1 : SquareMatrix₇ (m i) 𝕜) t)) Ψ ∈ RcM j R) (s : 𝕜ˣ) {Ψ}
    (hΨ : Ψ ∈ RcM j R) : rt (cmM j (GeneralLinearGroup.scalar (Fin (m i)) s)) Ψ ∈ RcM j R := by
  have n0 : 0 < ‖s.val‖ := norm_pos_iff.2 s.ne_zero
  have hb : matrixExpGL (1 : SquareMatrix₇ (m i) 𝕜) (-Real.log ‖s.val‖) * GeneralLinearGroup.scalar (Fin (m i)) s ∈ Cir (m i) 𝕜 :=
    ⟨((‖s.val‖⁻¹ : ℝ) : 𝕜) * s, by rw [Units.val_mul, exp_one, sc_val, Real.exp_neg, Real.exp_log n0, smul_mul_smul_comm, one_mul],
      by rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 n0), inv_mul_cancel₀ n0.ne']⟩
  have := fl (Real.log ‖s.val‖) _ (rc_st hb hΨ)
  rwa [rightTranslate_blockInclusion_mul, ← mul_assoc, ← expG_add, add_neg_cancel, expG_zero, one_mul] at this
theorem place (J : ∀ n, GLFin n 𝕜 →* GK K n) (hn : 0 < m i)
    (sm : ∀ ψ : Fa K (m i), Fin' ψ → SmoothAt (J (m i)) ψ)
    (kj : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i)), J (m i) k ∈ StandardMaximalCompactAdelic K (m i))
    (ct : ∀ (x : GLFin (m i) 𝕜) (s : 𝕜), x.val = s • 1 → IsCentralElement (J (m i) x))
    (sl : ∀ φ : Fa K (∑ i, m i), Fin' φ → ∀ y, Fin' (vr (slc φ) i y))
    (R : Submodule ℂ (AdelicLeviFunction K m)) [FiniteDimensional ℂ R]
    (hR : ∀ Φ ∈ R, ∃ φ, Fin' φ ∧ slc φ = Φ) (cap : ∀ u, ∀ Φ ∈ R, blockCapelliOperator J i u Φ ∈ R) :
    ∃ R' : Submodule ℂ (AdelicLeviFunction K m), FiniteDimensional ℂ R' ∧ R ≤ R' ∧
      ∀ s : 𝕜ˣ, ∀ Ψ ∈ R', rt (cmM (J (m i)) (GeneralLinearGroup.scalar (Fin (m i)) s)) Ψ ∈ R' := by
  have fd := rc_fd (j := J (m i)) kj hR
  have sl' : ∀ Φ ∈ R, ∀ y, Fin' (vr Φ i y) := fun Φ h => by
    obtain ⟨φ, a, rfl⟩ := hR Φ h
    exact sl φ a
  have sR : ∀ Ψ ∈ RcM (J (m i)) R, ∀ y, SmoothAt (J (m i)) (vr Ψ i y) := fun Ψ h y => sm _ (rc_sl kj sl' h y)
  have dz : ∀ Ψ ∈ RcM (J (m i)) R, holomorphicCentralDerivInVariable i (J (m i)) Ψ ∈ RcM (J (m i)) R := fun Ψ h =>
    holomorphicCentralDeriv_mem_circleSpan ct (fun Φ hΦ => holomorphicCentralDerivInVariable_mem J hn (fun y => sR Φ (rc_le hΦ) y) hΦ fun u => cap u Φ hΦ) sR h
  exact ⟨_, fd, rc_le, fun s Ψ h => rc_all (fun t Ψ h => rightTranslate_exp_one_mem_circleSpan sR (fun Ψ h => by
    rw [lieDerivInVariable_one_eq]
    exact add_mem (smul_mem _ _ (dz Ψ h)) (smul_mem _ _ (lieDeriv_I_mem_circleSpan sR h))) t h) s h⟩
end AutomorphicRepComparison.V.LeviCentreFiniteness
end
end
section
open NumberField Matrix Submodule
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.LeviCentreFiniteness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open SymplecticTransfer (rt)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc dlt)
open IsobaricSumTheory (SmoothKFiniteActionAlgebra SmoothKFiniteSpan)
open Cen
variable {K : Type} [Field K] [NumberField K]
theorem fin_of_zfS {n : ℕ} {φ : Fa K n} (h : ZfS φ) : Fin' φ := let ⟨U, _, a, b, _⟩ := h; b φ a
theorem zfS_rt_of_mem_KA {n : ℕ} {φ : Fa K n} (h : ZfS φ) {k} (hk : k ∈ StandardMaximalCompactAdelic K n) : ZfS (rt k φ) := by
  obtain ⟨U, fd, hU, F, c⟩ := h
  obtain ⟨a, -, -, -, -, l⟩ := IsobaricSumTheory.smoothKFinite_statement_holds K n
  have cc := IsobaricSumTheory.capelliInActionAlgebra_holds IsobaricSumTheory.smoothKFinite_statement_holds K n
  obtain ⟨d, dA, d1⟩ := l k hk
  have hlp : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n),
      (∀ u, ∃ z ∈ SmoothKFiniteActionAlgebra K n, (∀ φ, (z φ).1 = capelli j u φ.1) ∧ ∀ b ∈ SmoothKFiniteActionAlgebra K n, z * b = b * z) →
      (∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U) → ∀ u, ∀ ψ ∈ U.map (rtL k), capelli j u ψ ∈ U.map (rtL k) := by
    rintro 𝕜 _ j hc hu u _ ⟨ψ, h, rfl⟩
    obtain ⟨z, -, z1, z2⟩ := hc u
    let ψ' : SmoothKFiniteSpan K n := ⟨ψ, (a ψ).2 (F ψ h)⟩
    have e := congrArg Subtype.val (LinearMap.congr_fun (z2 d dA) ψ')
    simp only [Module.End.mul_apply, z1, d1] at e
    exact ⟨_, hu u ψ h, e.symm⟩
  refine ⟨U.map (rtL k), inferInstance, ⟨φ, hU, rfl⟩, ?_, fun w => hlp _ _ (cc.1 w) (c.1 w),
    fun w => ⟨hlp _ _ (cc.2 w).1 (c.2 w).1, hlp _ _ (cc.2 w).2 (c.2 w).2⟩⟩
  rintro _ ⟨ψ, h, rfl⟩
  exact finiteVector_rightTranslate_maximalCompact (F ψ h) hk
variable {r : ℕ} {m : Fin r → ℕ}
abbrev BlockIdeles (K : Type) [Field K] [NumberField K] (r : ℕ) := Fin r → IdeleGroup₃ K
def leviCentreElement (z : BlockIdeles K r) : AdelicLevi K m := fun i => scA (z i)
theorem leviCentreElement_mul (a b : BlockIdeles K r) : leviCentreElement (m := m) (a * b) = leviCentreElement a * leviCentreElement b := funext fun i => adelicScalar_mul _ _
theorem leviCentreElement_one : leviCentreElement (m := m) (1 : BlockIdeles K r) = 1 := funext fun i => adelicScalar_one
theorem leviCentreElement_comm (z : BlockIdeles K r) (y : AdelicLevi K m) : leviCentreElement z * y = y * leviCentreElement z := funext fun i => adelicScalar_comm (z i) (y i)
theorem leviRightTranslate_mul (a b : AdelicLevi K m) : rtM (a * b) = rtM a * rtM b :=
  LinearMap.ext fun Φ => funext fun y => congrArg Φ (mul_assoc y a b).symm
variable (K m) in
def LeviCentreTranslation : BlockIdeles K r →* Module.End ℂ (AdelicLeviFunction K m) where
  toFun z := rtM (leviCentreElement z)
  map_one' := by
    rw [leviCentreElement_one]
    exact LinearMap.ext fun Φ => funext fun y => congrArg Φ (mul_one y)
  map_mul' a b := by rw [leviCentreElement_mul, leviRightTranslate_mul]
theorem TH_ap (z : BlockIdeles K r) (Φ : AdelicLeviFunction K m) : LeviCentreTranslation K m z Φ = rt (leviCentreElement z) Φ := rfl
theorem slc_lZ_eq (z : BlockIdeles K r) (φ : Fa K (∑ i, m i)) : slc (leviCentreLeftTranslation z φ) = dlt (leviCentreElement (m := m) z) • LeviCentreTranslation K m z (slc φ) := by
  rw [TH_ap, ← slc_rt_levG]
  refine funext fun y => ?_
  show (dlt y)⁻¹ * φ (adelicBlockDiagonal₂ (leviCentreElement z) * adelicBlockDiagonal₂ y) = (dlt y)⁻¹ * φ (adelicBlockDiagonal₂ y * adelicBlockDiagonal₂ (leviCentreElement z))
  rw [← leviEmbedding_mul₄, ← leviEmbedding_mul₄, leviCentreElement_comm]
variable (K m) in
def AutomorphicLeviSlices : Set (AdelicLeviFunction K m) := {Φ | ∃ φ, IsUnipotentRadicalInvariant₃ φ ∧ IsLeviRationalInvariant₂ φ ∧ ZfS φ ∧ slc φ = Φ}
def iR (i : Fin r) (w : RP K) : ℝˣ →* BlockIdeles K r :=
  (MonoidHom.mulSingle (fun _ => IdeleGroup₃ K) i).comp ((MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => ℝˣ) w)))
def iC (i : Fin r) (w : CP K) : ℂˣ →* BlockIdeles K r :=
  (MonoidHom.mulSingle (fun _ => IdeleGroup₃ K) i).comp ((MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => ℂˣ) w)))
theorem leviCentreElement_realPlace (i : Fin r) (w : RP K) (x : ℝˣ) :
    leviCentreElement (m := m) (iR i w x) = cmM (jR w) (GeneralLinearGroup.scalar (Fin (m i)) x) := funext fun l => by
  by_cases e : l = i
  · subst e
    simp only [leviCentreElement, iR, cmM, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, MonoidHom.inl_apply]
    exact Prod.ext (Prod.ext (scalar_mulSingle w x) (funext fun _ => map_one _)) (map_one _)
  · simp only [leviCentreElement, iR, cmM, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne e, adelicScalar_one]
theorem leviCentreElement_complexPlace (i : Fin r) (w : CP K) (x : ℂˣ) :
    leviCentreElement (m := m) (iC i w x) = cmM (jC w) (GeneralLinearGroup.scalar (Fin (m i)) x) := funext fun l => by
  by_cases e : l = i
  · subst e
    simp only [leviCentreElement, iC, cmM, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, MonoidHom.inl_apply,
      MonoidHom.inr_apply]
    exact Prod.ext (Prod.ext (funext fun _ => map_one _) (scalar_mulSingle w x)) (map_one _)
  · simp only [leviCentreElement, iC, cmM, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne e, adelicScalar_one]
theorem fd_R (hZ : LeviCentreFinitenessStatement) (hS : SlF) (hm : ∀ i, 0 < m i) (i : Fin r) (w : RP K) :
    ∀ a ∈ AutomorphicLeviSlices K m, HasFiniteDimensionalOrbit (LeviCentreTranslation K m) ((iR i w).range : Set (BlockIdeles K r)) a := by
  rintro _ ⟨φ, ni, mi, zf, rfl⟩
  obtain ⟨R, fd, h1, h2, h3⟩ := (hZ K r m hm φ ni zf).1 w
  obtain ⟨R', fd', le, st⟩ := place (𝕜 := ℝ) (i := i) (fun _ => jR w) (hm i) (fun ψ h => smoothAt_jR h.sm w)
    (((InducedModule.placeStructure_holds K).1.1 w).kJ (m i)) (fun x s h g => Prod.ext (Prod.ext (mulSingle_comm_of_scalar w h _) ((one_mul _).trans (mul_one _).symm))
      ((one_mul _).trans (mul_one _).symm)) (fun φ h => (hS K r m hm φ i h).1) R
    (fun Φ h => let ⟨φ, a, b, c⟩ := h2 Φ h; ⟨φ, a, c⟩) (fun u Φ h => h3 i u Φ h)
  refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ R')
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have : LeviCentreTranslation K m (iR i w x) (slc φ) ∈ R' := by
    rw [TH_ap, leviCentreElement_realPlace]
    exact st x _ (le h1)
  exact this
theorem fd_C (hZ : LeviCentreFinitenessStatement) (hS : SlF) (hm : ∀ i, 0 < m i) (i : Fin r) (w : CP K) :
    ∀ a ∈ AutomorphicLeviSlices K m, HasFiniteDimensionalOrbit (LeviCentreTranslation K m) ((iC i w).range : Set (BlockIdeles K r)) a := by
  rintro _ ⟨φ, ni, mi, zf, rfl⟩
  obtain ⟨R, fd, h1, h2, h3⟩ := ((hZ K r m hm φ ni zf).2 w).1
  obtain ⟨R', fd', le, st⟩ := place (𝕜 := ℂ) (i := i) (fun _ => jC w) (hm i) (fun ψ h => smoothAt_jC h.sm w)
    (((InducedModule.placeStructure_holds K).1.2 w).kJ (m i)) (fun x s h g => Prod.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (mulSingle_comm_of_scalar w h _))
      ((one_mul _).trans (mul_one _).symm)) (fun φ h => (hS K r m hm φ i h).1) R
    (fun Φ h => let ⟨φ, a, b, c⟩ := h2 Φ h; ⟨φ, a, c⟩) (fun u Φ h => h3 i u Φ h)
  refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ R')
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have : LeviCentreTranslation K m (iC i w x) (slc φ) ∈ R' := by
    rw [TH_ap, leviCentreElement_complexPlace]
    exact st x _ (le h1)
  exact this
def ArchimedeanIdeleSubgroups : Fin r × (RP K ⊕ CP K) → Subgroup (BlockIdeles K r)
  | (i, .inl w) => (iR i w).range
  | (i, .inr w) => (iC i w).range
variable (K r) in
def LeviCentreSupSubgroup : Subgroup (BlockIdeles K r) := Finset.univ.sup ArchimedeanIdeleSubgroups
theorem hasFiniteDimensionalOrbit_leviCentreSup (hZ : LeviCentreFinitenessStatement) (hS : SlF) (hm : ∀ i, 0 < m i) : ∀ x ∈ OrbitSpan₄ (LeviCentreTranslation K m) (AutomorphicLeviSlices K m), HasFiniteDimensionalOrbit (LeviCentreTranslation K m) (LeviCentreSupSubgroup K r : Set (BlockIdeles K r)) x :=
  fd_fin _ _ fun p => by
    obtain ⟨i, w | w⟩ := p
    · exact fd_gen _ (fd_R hZ hS hm i w)
    · exact fd_gen _ (fd_C hZ hS hm i w)
theorem hom_pi {ι G H' : Type} [Finite ι] [DecidableEq ι] [CommGroup G] [CommGroup H'] (e : (ι → G) →* H') (B : Subgroup H')
    (h : ∀ w x, e (Pi.mulSingle w x) ∈ B) (a : ι → G) : e a ∈ B := by
  induction a using Pi.mulSingle_induction with
  | one => rw [map_one]; exact one_mem _
  | mul f g p q => rw [map_mul]; exact mul_mem p q
  | mulSingle w x => exact h w x
abbrev ArchimedeanUnits₂ (K : Type) [Field K] [NumberField K] := (RP K → ℝˣ) × (CP K → ℂˣ)
def eO : (Fin r → ArchimedeanUnits₂ K) →* BlockIdeles K r := (MonoidHom.inl (ArchimedeanUnits₂ K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).compLeft (Fin r)
theorem eO_apply (a : Fin r → ArchimedeanUnits₂ K) (i) : eO a i = (a i, 1) := rfl
theorem eO_mem_BA (a : Fin r → ArchimedeanUnits₂ K) : eO a ∈ LeviCentreSupSubgroup K r := by
  refine hom_pi eO _ (fun i x => ?_) a
  have e : eO (Pi.mulSingle i x) = Pi.mulSingle i ((x, 1) : IdeleGroup₃ K) := funext fun l => by
    by_cases e : l = i
    · subst e; rw [eO_apply]; simp
    · rw [eO_apply]; simp [e]
  rw [e]
  let eA : ArchimedeanUnits₂ K →* BlockIdeles K r := (MonoidHom.mulSingle (fun _ => IdeleGroup₃ K) i).comp (MonoidHom.inl _ _)
  have e2 : x = (x.1, 1) * (1, x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
  show eA x ∈ _
  rw [e2, map_mul]
  refine mul_mem (hom_pi (eA.comp (MonoidHom.inl _ _)) _ (fun w t => ?_) x.1) (hom_pi (eA.comp (MonoidHom.inr _ _)) _ (fun w t => ?_) x.2)
  · have h : iR i w t ∈ ArchimedeanIdeleSubgroups (K := K) (r := r) (i, Sum.inl w) := MonoidHom.mem_range.2 ⟨t, rfl⟩
    exact (Finset.le_sup (f := ArchimedeanIdeleSubgroups) (Finset.mem_univ (i, Sum.inl w))) h
  · have h : iC i w t ∈ ArchimedeanIdeleSubgroups (K := K) (r := r) (i, Sum.inr w) := MonoidHom.mem_range.2 ⟨t, rfl⟩
    exact (Finset.le_sup (f := ArchimedeanIdeleSubgroups) (Finset.mem_univ (i, Sum.inr w))) h
end AutomorphicRepComparison.V.LeviCentreFiniteness
end
end
section
open NumberField Matrix Submodule Set Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V
namespace LeviCentreFiniteness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open SymplecticTransfer (rt)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc dlt)
open Cen
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def FxS (Φ : AdelicLeviFunction K m) : Subgroup (BlockIdeles K r) where
  carrier := {z | ∃ c : ℂ, c ≠ 0 ∧ LeviCentreTranslation K m z Φ = c • Φ}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, c0, p⟩ ⟨d, d0, q⟩
    exact ⟨c * d, mul_ne_zero c0 d0, by rw [map_mul, Module.End.mul_apply, q, map_smul, p, smul_smul, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨c, c0, p⟩
    refine ⟨c⁻¹, inv_ne_zero c0, ?_⟩
    have e : LeviCentreTranslation K m a⁻¹ (LeviCentreTranslation K m a Φ) = Φ := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [p, map_smul] at e
    rw [← e, smul_smul, inv_mul_cancel₀ c0, one_smul, e]
theorem eq_translate_of_slice_eq_leviCentre {φ : Fa K (∑ i, m i)} {z : BlockIdeles K r} (h : slc φ = dlt (leviCentreElement (m := m) z) • LeviCentreTranslation K m z (slc φ)) : z ∈ FxS (slc φ) := by
  refine ⟨(dlt (leviCentreElement (m := m) z))⁻¹, inv_ne_zero (leviModulus_ne_zero₃ _), ?_⟩
  conv_rhs => rw [h]
  rw [smul_smul, inv_mul_cancel₀ (leviModulus_ne_zero₃ _), one_smul]
theorem leviEmbedding_fst_eq_one {y : AdelicLevi K m} (h : ∀ i, (y i).1 = 1) : (adelicBlockDiagonal₂ y).1 = 1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show InducedModule.leviBlockDiagonalHom (fun i => (y i).1.1 w) = 1
    rw [show (fun i => (y i).1.1 w) = 1 from funext fun i => by rw [h]; rfl, map_one]
  · show InducedModule.leviBlockDiagonalHom (fun i => (y i).1.2 w) = 1
    rw [show (fun i => (y i).1.2 w) = 1 from funext fun i => by rw [h]; rfl, map_one]
theorem leviEmbedding_snd_eq_one {y : AdelicLevi K m} (h : ∀ i, (y i).2 = 1) : (adelicBlockDiagonal₂ y).2 = 1 := by
  show InducedModule.leviBlockDiagonalHom (fun i => (y i).2) = 1
  rw [show (fun i => (y i).2) = 1 from funext h, map_one]
def blockIdelesFinitePart (z : BlockIdeles K r) : BlockIdeles K r := fun i => (1, (z i).2)
theorem z_split (z : BlockIdeles K r) : z = eO (fun i => (z i).1) * blockIdelesFinitePart z :=
  funext fun i => Prod.ext (mul_one _).symm (one_mul _).symm
theorem exists_nhds_one_finitePart_mem_FxS_slc {φ : Fa K (∑ i, m i)} (F : Fin' φ) : ∃ W ∈ 𝓝 (1 : BlockIdeles K r), ∀ z ∈ W, blockIdelesFinitePart z ∈ FxS (slc φ : AdelicLeviFunction K m) := by
  obtain ⟨U, o, f⟩ := F.lev
  have ct : Continuous fun z : BlockIdeles K r => (adelicBlockDiagonal₂ (leviCentreElement (m := m) z)).2 :=
    continuous_snd.comp ((InducedModule.grp K r m).2.2.2.2.1.comp (continuous_pi fun i => continuous_adelicScalar.comp (continuous_apply i)))
  refine ⟨_, (o.preimage ct).mem_nhds (by
    show (adelicBlockDiagonal₂ (leviCentreElement (m := m) 1)).2 ∈ U
    rw [leviCentreElement_one, leviEmbedding_one₂]; exact one_mem _), fun z hz => ?_⟩
  have h1 : (adelicBlockDiagonal₂ (leviCentreElement (m := m) (blockIdelesFinitePart z))).1 = 1 := leviEmbedding_fst_eq_one fun i => by
    show (scA (1, (z i).2) : GK K (m i)).1 = 1
    rw [sc_fin]
  have h2 : (adelicBlockDiagonal₂ (leviCentreElement (m := m) (eO fun i => (z i).1))).2 = 1 := leviEmbedding_snd_eq_one fun i => by
    show (scA ((z i).1, 1) : GK K (m i)).2 = 1
    exact map_one _
  have h3 : (adelicBlockDiagonal₂ (leviCentreElement (m := m) (blockIdelesFinitePart z))).2 ∈ U := by
    have e := congrArg (fun q => (adelicBlockDiagonal₂ (leviCentreElement (m := m) q)).2) (z_split z)
    simp only [leviCentreElement_mul, leviEmbedding_mul₄, Prod.snd_mul, h2, one_mul] at e
    rw [← e]
    exact hz
  refine eq_translate_of_slice_eq_leviCentre ?_
  rw [TH_ap, ← slc_rt_levG]
  congr 1
  funext g
  have : adelicBlockDiagonal₂ (leviCentreElement (m := m) (blockIdelesFinitePart z)) = (1, (adelicBlockDiagonal₂ (leviCentreElement (m := m) (blockIdelesFinitePart z))).2) := Prod.ext h1 rfl
  rw [SymplecticTransfer.rt, this]
  exact (f _ h3 g).symm
theorem rat_fix {φ : Fa K (∑ i, m i)} (mi : IsLeviRationalInvariant₂ φ) (q : Fin r → Kˣ) : (fun i => principalIdele₂ K (q i)) ∈ FxS (slc φ : AdelicLeviFunction K m) := by
  refine eq_translate_of_slice_eq_leviCentre ?_
  rw [← slc_lZ_eq]
  congr 1
  funext g
  have : adelicBlockDiagonal₂ (leviCentreElement (m := m) fun i => principalIdele₂ K (q i)) = adelicBlockDiagonal₂ (fun i => rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin (m i)) (q i))) :=
    congrArg adelicBlockDiagonal₂ (funext fun i => adelicScalar_principalIdele _)
  show φ g = φ (adelicBlockDiagonal₂ (leviCentreElement (m := m) fun i => principalIdele₂ K (q i)) * g)
  rw [this]
  exact (mi _ g).symm
theorem quot_fin {φ : Fa K (∑ i, m i)} (F : Fin' φ) (mi : IsLeviRationalInvariant₂ φ) :
    Finite (BlockIdeles K r ⧸ (LeviCentreSupSubgroup K r ⊔ FxS (slc φ : AdelicLeviFunction K m))) := by
  set B := LeviCentreSupSubgroup K r ⊔ FxS (slc φ : AdelicLeviFunction K m) with hB
  have op : IsOpen (B : Set (BlockIdeles K r)) := by
    obtain ⟨W, hW, h⟩ := exists_nhds_one_finitePart_mem_FxS_slc (r := r) (m := m) F
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset hW fun z hz => ?_)
    rw [z_split z]
    exact mul_mem (Subgroup.mem_sup_left (eO_mem_BA _)) (Subgroup.mem_sup_right (h z hz))
  have : DiscreteTopology (BlockIdeles K r ⧸ B) := QuotientGroup.discreteTopology op
  obtain ⟨C, hC, h⟩ := idele_cpt (K := K)
  have hP : IsCompact (Set.pi univ fun _ : Fin r => C) := isCompact_univ_pi fun _ => hC
  refine Set.finite_univ_iff.1 ((hP.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun c _ => ?_)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  choose q t e using fun i => h (x i)
  have rb : (fun i => principalIdele₂ K (q i)) * eO (fun i => (aI (t i) : IdeleGroup₃ K).1) ∈ B :=
    mul_mem (Subgroup.mem_sup_right (rat_fix mi q)) (Subgroup.mem_sup_left (eO_mem_BA _))
  refine ⟨(fun i => principalIdele₂ K (q i)) * eO (fun i => (aI (t i) : IdeleGroup₃ K).1) * x, fun i _ => e i, QuotientGroup.eq.2 ?_⟩
  rw [mul_inv, inv_mul_cancel_right]
  exact inv_mem rb
theorem all_fd (hZ : LeviCentreFinitenessStatement) (hS : SlF) (hm : ∀ i, 0 < m i) : ∀ x ∈ OrbitSpan₄ (LeviCentreTranslation K m) (AutomorphicLeviSlices K m), HasFiniteDimensionalOrbit (LeviCentreTranslation K m) (univ : Set (BlockIdeles K r)) x := by
  refine fd_gen _ ?_
  rintro _ ⟨φ, ni, mi, zf, rfl⟩
  have fA : FiniteDimensional ℂ (span ℂ ((fun s => LeviCentreTranslation K m s (slc φ)) '' (LeviCentreSupSubgroup K r : Set (BlockIdeles K r)))) :=
    hasFiniteDimensionalOrbit_leviCentreSup hZ hS hm (slc φ) (Xz_mem ⟨φ, ni, mi, zf, rfl⟩)
  have := quot_fin (r := r) (fin_of_zfS zf) mi
  refine fd_index (LeviCentreSupSubgroup K r ⊔ FxS (slc φ : AdelicLeviFunction K m)) _ ?_ (subset_span ⟨1, one_mem _, by simp⟩ :
    slc φ ∈ span ℂ ((fun s => LeviCentreTranslation K m s (slc φ)) '' (LeviCentreSupSubgroup K r : Set (BlockIdeles K r))))
  intro b hb y hy
  obtain ⟨s, hs, u, ⟨c, c0, hu⟩, rfl⟩ := Subgroup.mem_sup.1 hb
  induction hy using span_induction with
  | mem x a =>
    obtain ⟨z, hz, rfl⟩ := a
    have e : LeviCentreTranslation K m (s * u) (LeviCentreTranslation K m z (slc φ)) = c • LeviCentreTranslation K m (s * z) (slc φ) := by
      rw [map_mul, Module.End.mul_apply, T_comm u z, hu, map_smul, map_smul, map_mul, Module.End.mul_apply]
    rw [e]
    exact smul_mem _ _ (subset_span ⟨s * z, mul_mem hs hz, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | smul a x _ p => rw [map_smul]; exact smul_mem _ _ p
theorem unipotentInvariant_rightTranslate_levi {f : Fa K (∑ i, m i)} (ni : IsUnipotentRadicalInvariant₃ (m := m) f) (k) : IsUnipotentRadicalInvariant₃ (m := m) (rt k f) := fun u h g => by
  show f (u * g * k) = f (g * k)
  rw [mul_assoc]; exact ni u h _
theorem isLeviRationalInvariant_rightTranslate {f : Fa K (∑ i, m i)} (mi : IsLeviRationalInvariant₂ (m := m) f) (k) : IsLeviRationalInvariant₂ (m := m) (rt k f) := fun γ g => by
  show f (_ * g * k) = f (g * k)
  rw [mul_assoc]; exact mi γ _
theorem NI_lZ_of_NI {f : Fa K (∑ i, m i)} (ni : IsUnipotentRadicalInvariant₃ (m := m) f) (z : BlockIdeles K r) : IsUnipotentRadicalInvariant₃ (m := m) (leviCentreLeftTranslation z f) := fun u h g => by
  show f (adelicBlockDiagonal₂ (leviCentreElement z) * (u * g)) = f (adelicBlockDiagonal₂ (leviCentreElement z) * g)
  have a := (InducedModule.grp K r m).2.2.2.2.2.2.1 _ _ _ _ (hasAdelicLeviComponent_leviEmbedding (leviCentreElement (m := m) z)) h
  have b := (InducedModule.grp K r m).2.2.2.2.2.2.1 _ _ _ _ a ((InducedModule.grp K r m).2.2.2.2.2.2.2.1 _ _ (hasAdelicLeviComponent_leviEmbedding (leviCentreElement (m := m) z))).1
  rw [mul_one, mul_inv_cancel] at b
  have := ni _ b (adelicBlockDiagonal₂ (leviCentreElement z) * g)
  rwa [mul_assoc, mul_assoc, inv_mul_cancel_left] at this
theorem zero_criterion_of_NI {x : Fa K (∑ i, m i)} (ni : IsUnipotentRadicalInvariant₃ (m := m) x) (h : ∀ k ∈ StandardMaximalCompactAdelic K (∑ i, m i), slc (m := m) (rt k x) = 0) : x = 0 := by
  funext g
  obtain ⟨p, y, k, hk, hl, rfl⟩ := (InducedModule.grp K r m).2.2.2.2.2.2.2.2.2.1 g
  have b := (InducedModule.grp K r m).2.2.2.2.2.2.1 _ _ _ _ hl ((InducedModule.grp K r m).2.2.2.2.2.2.2.1 _ _ (hasAdelicLeviComponent_leviEmbedding y)).1
  rw [mul_inv_cancel] at b
  have e := ni _ b (adelicBlockDiagonal₂ y * k)
  rw [mul_assoc, inv_mul_cancel_left] at e
  rw [e]
  have := congrFun (h k hk) y
  exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (leviModulus_ne_zero₃ y))
theorem fd_pull {A Y I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup Y] [Module ℂ Y] (N : Submodule ℂ A)
    [FiniteDimensional ℂ N] (F : Submodule ℂ Y) [FiniteDimensional ℂ F] (e : I → N) (S : Set A) (Ψ : I → A →ₗ[ℂ] Y)
    (hin : ∀ x ∈ span ℂ S, (∀ k, Ψ k x = 0) → x = 0)
    (hs : ∀ v ∈ S, ∃ Q : A →ₗ[ℂ] Y, (∀ n ∈ N, Q n ∈ F) ∧ ∀ k, Ψ k v = Q (e k)) : FiniteDimensional ℂ (span ℂ S) := by
  let P : A →ₗ[ℂ] (I → Y) := LinearMap.pi Ψ
  let E : (N →ₗ[ℂ] F) →ₗ[ℂ] (I → Y) := LinearMap.pi fun k => F.subtype ∘ₗ LinearMap.applyₗ (e k)
  have l : Submodule.map P (span ℂ S) ≤ LinearMap.range E := map_le_iff_le_comap.2 (span_le.2 (by
    intro v hv
    obtain ⟨Q, a, b⟩ := hs v hv
    exact ⟨(Q.domRestrict N).codRestrict F fun n => a n.1 n.2, funext fun k => (b k).symm⟩))
  let P' := (P.domRestrict (span ℂ S)).codRestrict (LinearMap.range E) fun x => l (mem_map_of_mem x.2)
  refine FiniteDimensional.of_injective P' ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hin x.1 x.2 fun k => ?_))
  exact congrFun (congrArg Subtype.val hx) k
theorem rt_lZ_eq_lZ_rt (z : BlockIdeles K r) (k) (f : Fa K (∑ i, m i)) : rt k (leviCentreLeftTranslation z f) = leviCentreLeftTranslation z (rt k f) :=
  funext fun g => congrArg f (mul_assoc _ _ _).symm
theorem cen_aux (hZ : LeviCentreFinitenessStatement) (hS : SlF) (hm : ∀ i, 0 < m i) {f : Fa K (∑ i, m i)} (ni : IsUnipotentRadicalInvariant₃ f) (mi : IsLeviRationalInvariant₂ f) (zf : ZfS f) :
    FiniteDimensional ℂ (span ℂ (range fun z => leviCentreLeftTranslation (m := m) z f)) := by
  let N : Submodule ℂ (Fa K (∑ i, m i)) := span ℂ ((fun k => rt k f) '' (StandardMaximalCompactAdelic K (∑ i, m i) : Set (GK K (∑ i, m i))))
  have fN : FiniteDimensional ℂ N := finiteUnder_of_finiteVector (fin_of_zfS zf)
  have le : Submodule.map (slc (K := K) (m := m)) N ≤ OrbitSpan₄ (LeviCentreTranslation K m) (AutomorphicLeviSlices K m) := map_le_iff_le_comap.2 (span_le.2 (by
    rintro _ ⟨k, hk, rfl⟩
    exact Xz_mem ⟨rt k f, unipotentInvariant_rightTranslate_levi ni k, isLeviRationalInvariant_rightTranslate mi k, zfS_rt_of_mem_KA zf hk, rfl⟩))
  have fF : FiniteDimensional ℂ (span ℂ (⋃ z : BlockIdeles K r, (LeviCentreTranslation K m z) '' (Submodule.map (slc (K := K) (m := m)) N : Set (AdelicLeviFunction K m)))) :=
    fd_orbit (fun z : BlockIdeles K r => LeviCentreTranslation K m z) (Submodule.map (slc (K := K) (m := m)) N) fun x hx => by
    have := all_fd hZ hS hm x (le hx)
    unfold HasFiniteDimensionalOrbit at this
    rwa [image_univ] at this
  have hV : ∀ x ∈ span ℂ (range fun z => leviCentreLeftTranslation (m := m) z f), IsUnipotentRadicalInvariant₃ (m := m) x := fun x hx => by
    induction hx using span_induction with
    | mem x a =>
      obtain ⟨z, rfl⟩ := a
      exact NI_lZ_of_NI ni z
    | zero => exact fun u h g => rfl
    | add x y _ _ p q => exact fun u h g => congrArg₂ (· + ·) (p u h g) (q u h g)
    | smul a x _ p => exact fun u h g => congrArg (a * ·) (p u h g)
  refine fd_pull N (span ℂ (⋃ z : BlockIdeles K r, (LeviCentreTranslation K m z) '' (Submodule.map (slc (K := K) (m := m)) N : Set (AdelicLeviFunction K m)))) (fun k : StandardMaximalCompactAdelic K (∑ i, m i) => (⟨rt k.1 f, subset_span ⟨k.1, k.2, rfl⟩⟩ : N)) _
    (fun k => slc ∘ₗ rtL k.1) (fun x hx h => zero_criterion_of_NI (hV x hx) fun k hk => h ⟨k, hk⟩) ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨dlt (leviCentreElement (m := m) z) • (LeviCentreTranslation K m z ∘ₗ slc), fun n hn => ?_, fun k => ?_⟩
  · exact smul_mem _ _ (subset_span (mem_iUnion.2 ⟨z, _, Submodule.mem_map_of_mem hn, rfl⟩))
  · show slc (rt k.1 (leviCentreLeftTranslation z f)) = dlt (leviCentreElement (m := m) z) • LeviCentreTranslation K m z (slc (rt k.1 f))
    rw [← slc_lZ_eq, rt_lZ_eq_lZ_rt]
end LeviCentreFiniteness
theorem leviCentre_finite : LeviCentreOrbitFiniteReduction := fun hZ hS K _ _ r m hm f ni mi zf => LeviCentreFiniteness.cen_aux hZ hS hm ni mi zf
end AutomorphicRepComparison.V
end
end
