import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}
variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {p : ℕ} [Fact p.Prime] {κ : ℕ} {W₀ P : Finset (Pl k)} {w₁ : Pl k} {dξ : ℕ}
  {ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)} {Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))}
  {g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}

namespace PGroupSetting

variable (A : PGroupSetting Z p κ W₀ P w₁ ξ Δ g₀) (C : Cls Z A.hS w₁)

def T0 (b : HeckeOperatorIndex₄ Z p W₀ w₁) : (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p) → FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p :=
  PadicHeckeOperator₂ Z κ W₀ A.M.ξ0 (b.w, b.i) (A.hS b.w) b.J

include A in
theorem top_form (η : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (hTE : TopEq Z κ W₀ η)
    (b : HeckeOperatorIndex₄ Z p W₀ w₁) {f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p} (hf : IsPadicFormOfLevel Z w₁ (A.hS w₁) η f) :
    IsPadicFormOfLevel Z w₁ (A.hS w₁) η (PadicHeckeOperator₂ Z κ W₀ η (b.w, b.i) (A.hS b.w) b.J f) := by
  refine ⟨fun γ g => ?_, fun u hu g => ?_⟩
  · simp only [PadicHeckeOperator₂, mul_assoc, hf.1]
  · obtain ⟨hcc, h1, h2, -, -⟩ := A.operator_place_conditions b
    refine hTE (b.w, b.i) (A.hS b.w) b.J hcc b.reps (CongruenceLevelSubgroup₃ Z A.hS w₁) f (fun x hx => ⟨A.dec.unitaryElementAtSplitPlace_mem_integralAdelicSubgroup A.hS hcc hx, ?_⟩)
      (fun u hu => hu.1 b.w) (fun u hu => hf.2 u ((level_iff_mem_congruenceLevelSubgroup A.hS).2 hu)) u ((level_iff_mem_congruenceLevelSubgroup A.hS).1 hu) g
    show cmp Z A.hS w₁ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) x) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2
    rw [A.dec.cmp_off hcc _ (Ne.symm h1) (Ne.symm h2)]
    exact one_mem _

theorem mat_int (b : HeckeOperatorIndex₄ Z p W₀ w₁) : ∀ i j, ‖C.mat A.M.ξ0 b κ i j‖ ≤ 1 := by
  intro i j
  refine sum_le_one _ _ fun c hc => ?_
  split
  · exact norm_mul_le' _ _ (A.term_int b hc) (A.M.intK _ (level_KA_le_KP (inv_mem (C.u_mem _).1))) _ _
  · simp

theorem mat_comm (hTE : TopEq Z κ W₀ A.M.ξ0) (hTC : TopComm Z w₁ (A.hS w₁) κ W₀ A.M.ξ0) (a b : HeckeOperatorIndex₄ Z p W₀ w₁) :
    C.mat A.M.ξ0 a κ * C.mat A.M.ξ0 b κ = C.mat A.M.ξ0 b κ * C.mat A.M.ξ0 a κ := by
  have h2 : ∀ (a b : HeckeOperatorIndex₄ Z p W₀ w₁) (v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p) (x : C.R) (r : Fin dξ),
      ((C.mat A.M.ξ0 a κ * C.mat A.M.ξ0 b κ) *ᵥ v) (x, r) = A.T0 a (A.T0 b (C.ext A.M.ξ0 v)) x.1 r := by
    intro a b v x r
    rw [← Matrix.mulVec_mulVec, Cls.mat_spec]
    show A.T0 a _ _ _ = _
    congr 3
    have e : C.mat A.M.ξ0 b κ *ᵥ v = fun i => A.T0 b (C.ext A.M.ξ0 v) i.1.1 i.2 := funext fun i => C.mat_spec _ b v i.1 i.2
    rw [e]
    exact C.ext_coord _ (A.top_form _ hTE b (C.ext_form _ v))
  refine Matrix.ext_of_mulVec_single fun j => funext fun ⟨x, r⟩ => ?_
  rw [h2, h2]
  exact congrFun (hTC (a.w, a.i) (b.w, b.i) (A.hS _) (A.hS _) a.J b.J a.ok b.ok a.reps b.reps _ (C.ext_form _ _) x.1) r

theorem residue_extension {v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p} (hv : ∀ i, ‖v i‖ ≤ 1) {F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p}
    (hF : F ∈ A.ResidualForms) (he : ∀ (x : C.R) r, rd (v (x, r)) = F x.1 r) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    (∀ r, ‖C.ext A.M.ξ0 v g r‖ ≤ 1) ∧ rdV (C.ext A.M.ξ0 v g) = F g := by
  have hK := A.M.intK _ (level_KA_le_KP (inv_mem (C.u_mem g).1))
  refine ⟨norm_mulVec_le _ _ hK fun r => hv _, ?_⟩
  conv_rhs => rw [C.eq g, mul_assoc, hF.1, hF.2 _ (A.mem_integralLevelSubgroupInH_of_level ((level_iff_mem_congruenceLevelSubgroup A.hS).2 (C.u_mem g)))]
  show rdV (A.M.ξ0 _ *ᵥ _) = _
  rw [reduction_mulVec₂ _ _ hK fun r => hv _]
  congr 1
  exact funext fun r => he _ r

theorem residue_heckeOperator (b : HeckeOperatorIndex₄ Z p W₀ w₁) {f : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p} (hf : ∀ g r, ‖f g r‖ ≤ 1)
    (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : (∀ r, ‖A.T0 b f g r‖ ≤ 1) ∧ rdV (A.T0 b f g) = A.Tr b (fun g => rdV (f g)) g := by
  have e : A.T0 b f g = ∑ c ∈ b.J, A.term b (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) *ᵥ f (g * unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) := by
    simp only [T0, PadicHeckeOperator₂, term, Matrix.smul_mulVec, sc]
  rw [e]
  refine ⟨fun r => ?_, funext fun r => ?_⟩
  · rw [Finset.sum_apply]
    exact sum_le_one _ _ fun c hc => norm_mulVec_le _ _ (A.term_int b hc) (hf _) r
  · show rd _ = _
    rw [Finset.sum_apply, reduction_sum₂ _ _ (fun c hc => norm_mulVec_le _ _ (A.term_int b hc) (hf _) r), Tr, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c hc => congrFun (reduction_mulVec₂ _ _ (A.term_int b hc) (hf _)) r

theorem Tr_comm (hTC : TopComm Z w₁ (A.hS w₁) κ W₀ A.M.ξ0) (a b : HeckeOperatorIndex₄ Z p W₀ w₁)
    {F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p} (hF : F ∈ A.ResidualForms) (hC : Cls Z A.hS w₁) :
    A.Tr a (A.Tr b F) = A.Tr b (A.Tr a F) := by
  choose v hv hv' using fun i : hC.R × Fin dξ => exists_norm_le_one_reduction_eq (F i.1.1 i.2)
  set f := hC.ext A.M.ξ0 v
  have hf : ∀ g r, ‖f g r‖ ≤ 1 := fun g => (A.residue_extension hC hv hF (fun x r => hv' (x, r)) g).1
  have eF : (fun g => rdV (f g)) = F := funext fun g => (A.residue_extension hC hv hF (fun x r => hv' (x, r)) g).2
  have e2 : ∀ a b : HeckeOperatorIndex₄ Z p W₀ w₁, ∀ g, rdV (A.T0 a (A.T0 b f) g) = A.Tr a (A.Tr b F) g := by
    intro a b g
    rw [(A.residue_heckeOperator a (fun g => (A.residue_heckeOperator b hf g).1) g).2]
    congr 1
    rw [← eF]
    exact funext fun g => (A.residue_heckeOperator b hf g).2
  funext g
  rw [← e2, ← e2]
  congr 1
  exact hTC (a.w, a.i) (b.w, b.i) (A.hS _) (A.hS _) a.J b.J a.ok b.ok a.reps b.reps _ (hC.ext_form _ _) g

theorem exists_model_eigenform (hFin : HasFinitelyManyLevelClasses Z w₁ (A.hS w₁)) (hTE : TopEq Z κ W₀ A.M.ξ0) (hTC : TopComm Z w₁ (A.hS w₁) κ W₀ A.M.ξ0) :
    ∃ v : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p, v ≠ 0 ∧
      ∀ b : HeckeOperatorIndex₄ Z p W₀ w₁, ∃ μ, ‖μ‖ < 1 ∧ C.mat A.M.ξ0 b κ *ᵥ v = (A.cv b + μ) • v := by
  obtain ⟨F, hF, hF0, hFe⟩ := A.res_eig hFin (fun a b F hF => A.Tr_comm hTC a b hF C)
  choose u hu hu' using fun i : C.R × Fin dξ => exists_norm_le_one_reduction_eq (F i.1.1 i.2)
  have hext := fun g => A.residue_extension C hu hF (fun x r => hu' (x, r)) g
  have hu1 : ∃ i, ‖u i‖ = 1 := by
    by_contra! hall
    refine hF0 (funext fun g => ?_)
    rw [C.eq g, mul_assoc, hF.1, hF.2 _ (A.mem_integralLevelSubgroupInH_of_level ((level_iff_mem_congruenceLevelSubgroup A.hS).2 (C.u_mem g)))]
    have : F (C.x g).1 = 0 := funext fun r => by
      rw [← hu' (C.x g, r)]; exact (norm_lt_one_iff (hu _)).2 (lt_of_le_of_ne (hu _) (hall _))
    rw [this]; simp
  have hSi : ∀ b i j, ‖(C.mat A.M.ξ0 b κ - A.cv b • (1 : Matrix (C.R × Fin dξ) (C.R × Fin dξ) (AutomorphyLiftingStatement.Ql p))) i j‖ ≤ 1 := by
    intro b i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (sub_le_max' _ _).trans (max_le (A.mat_int C b i j) ?_)
    rw [Matrix.one_apply]; split <;> simp [A.norm_characterEigenvalue_le_one b]
  obtain ⟨v, hv0, hv⟩ := eig_lift (fun b => C.mat A.M.ξ0 b κ - A.cv b • 1) hSi (fun a b => by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, A.mat_comm C hTE hTC a b,
        smul_smul, mul_comm (A.cv a)]
      abel) u hu hu1 (fun b ⟨x, r⟩ => by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        C.mat_spec]
      obtain ⟨h1, h2⟩ := A.residue_heckeOperator b (fun g => (hext g).1) x.1
      have hle : ‖A.cv b * u (x, r)‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ (A.norm_characterEigenvalue_le_one b) (norm_nonneg _) (hu _)
      refine (reduction_eq_iff_norm_sub_lt_one (h1 r) hle).1 ?_
      rw [reduction_mul₅ (A.norm_characterEigenvalue_le_one b) (hu _), hu']
      refine (congrFun h2 r).trans ?_
      rw [funext fun g => (hext g).2, hFe b]
      rfl)
  refine ⟨v, hv0, fun b => ?_⟩
  obtain ⟨μ, hμ, e⟩ := hv b
  refine ⟨μ, hμ, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  rw [add_smul, ← e, add_sub_cancel]

theorem modEig (hFin : HasFinitelyManyLevelClasses Z w₁ (A.hS w₁)) (hTE : TopEq Z κ W₀ A.M.ξ0) (hTC : TopComm Z w₁ (A.hS w₁) κ W₀ A.M.ξ0)
    (hTE' : TopEq Z κ W₀ ξ) (E : LocalLiftingRing.Cf p) (hint : ∀ u ∈ EverywhereIntegralSubgroup Z, ∀ r s, ξ u r s ∈ LocalLiftingRing.OE E)
    (hterm : ∀ b : HeckeOperatorIndex₄ Z p W₀ w₁, ∀ c ∈ b.J, ∀ r s,
      sc (p := p) n κ W₀ b.w b.i * ξ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) r s ∈ LocalLiftingRing.OE E) :
    ∃ f, IsPadicFormOfLevel Z w₁ (A.hS w₁) ξ f ∧ (∀ g r, f g r ∈ LocalLiftingRing.OE E) ∧ (∃ g r, ‖f g r‖ = 1) ∧
      ∀ (b : Pl k × ℕ) (hb : b.1 ∉ Z.SB) (J : Finset (GLv (Fin (2 * n + 1)) b.1)), OkD (n := n) p W₀ w₁ b →
        IsHeckeCosetRepresentatives W₀ b.1 b.2 J → ∃ c : AutomorphyLiftingStatement.Ql p, (b.1 ∉ W₀ → c = (J.card : AutomorphyLiftingStatement.Ql p)) ∧ (b.1 ∈ W₀ → ‖c‖ = 1) ∧
          ∀ g r, ‖PadicHeckeOperator₂ Z κ W₀ ξ b hb J f g r - c * f g r‖ < 1 := by
  obtain ⟨C⟩ := cls_nonempty A.hS w₁ hFin A.free
  obtain ⟨v0, hv00, hv0⟩ := A.exists_model_eigenform C hFin hTE hTC
  set F0 := C.ext A.M.ξ0 v0 with hF0
  set f1 : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p := fun g => A.M.Zm.val *ᵥ F0 g with hf1d
  have hZi : (A.M.Zm⁻¹).val * A.M.Zm.val = 1 := A.M.Zm.inv_mul
  have hcancel : ∀ g (x : Fin dξ → AutomorphyLiftingStatement.Ql p), ξ g *ᵥ (A.M.Zm.val *ᵥ x) = A.M.Zm.val *ᵥ (A.M.ξ0 g *ᵥ x) := by
    intro g x
    rw [A.M.conj g, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hZi, mul_one]
  have hform0 := C.ext_form A.M.ξ0 v0
  have hform1 : IsPadicFormOfLevel Z w₁ (A.hS w₁) ξ f1 := ⟨fun γ g => by simp only [hf1d, hF0, hform0.1 γ g],
    fun u hu g => by simp only [hf1d, hF0, hform0.2 u hu g, hcancel]⟩
  set v1 : C.R × Fin dξ → AutomorphyLiftingStatement.Ql p := fun i => f1 i.1.1 i.2 with hv1d
  have hv1 : v1 ≠ 0 := by
    intro e
    apply hv00
    funext ⟨x, r⟩
    have h1 : f1 x.1 = 0 := funext fun r => congrFun e (x, r)
    have h2 : F0 x.1 = 0 := by
      have := congrArg ((A.M.Zm⁻¹).val *ᵥ ·) h1
      simpa only [hf1d, Matrix.mulVec_mulVec, hZi, Matrix.one_mulVec, Matrix.mulVec_zero] using this
    rw [← C.ext_at A.M.ξ0 v0 x r]
    exact congrFun h2 r
  have hN : ∀ b : HeckeOperatorIndex₄ Z p W₀ w₁, ∃ μ, ‖μ‖ < 1 ∧ C.mat ξ b κ *ᵥ v1 = (A.cv b + μ) • v1 := by
    intro b
    obtain ⟨μ, hμ, e⟩ := hv0 b
    refine ⟨μ, hμ, funext fun ⟨x, r⟩ => ?_⟩
    have he : A.T0 b F0 x.1 = (A.cv b + μ) • F0 x.1 := funext fun r => by
      rw [Pi.smul_apply, hF0, C.ext_at]
      exact (C.mat_spec A.M.ξ0 b v0 x r).symm.trans (congrFun e (x, r))
    rw [C.mat_spec, hv1d, C.ext_coord ξ hform1]
    have : PadicHeckeOperator₂ Z κ W₀ ξ (b.w, b.i) (A.hS b.w) b.J f1 x.1 = A.M.Zm.val *ᵥ A.T0 b F0 x.1 := by
      simp only [T0, PadicHeckeOperator₂, hf1d, hcancel, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [this, he, Matrix.mulVec_smul]
    rfl
  obtain ⟨c0, -, hw, r0, hr0⟩ := norm_scale hv1
  set w := c0 • v1
  have hME : ∀ (b : HeckeOperatorIndex₄ Z p W₀ w₁) i j, C.mat ξ b κ i j ∈ LocalLiftingRing.OE E := by
    intro b i j
    refine sum_mem fun c hc => ?_
    split
    · rw [Matrix.mul_apply]
      refine sum_mem fun s _ => mul_mem ?_ (hint _ (inv_mem (C.u_mem _).1) s _)
      rw [Matrix.smul_apply, smul_eq_mul]
      exact hterm b c hc _ s
    · exact zero_mem _
  have hcvE : ∀ b, A.cv b ∈ LocalLiftingRing.OE E := fun b => by
    obtain ⟨c, hc⟩ := A.exists_cv_eq_algebraMap_padic b
    exact ⟨hc ▸ E.algebraMap_mem c, (mem_padicIntegers_iff_norm_le_one₄ _).2 (A.norm_characterEigenvalue_le_one b)⟩
  let B : HeckeOperatorIndex₄ Z p W₀ w₁ → Matrix (C.R × Fin dξ) (C.R × Fin dξ) (resE E) := fun b i j =>
    ⟨rd (C.mat ξ b κ i j), _, hME b i j, rfl⟩
  let cB : HeckeOperatorIndex₄ Z p W₀ w₁ → resE E := fun b => ⟨rd (A.cv b), _, hcvE b, rfl⟩
  obtain ⟨z', hz0, hz⟩ := kernel_descent (resE E).subtype (fun b => B b - cB b • 1) (rdV w)
    (fun e => by
      have := congrFun e r0
      exact absurd hr0 ((norm_lt_one_iff (hw r0)).1 this).ne)
    (fun b => by
      obtain ⟨μ, hμ, e⟩ := hN b
      have e2 : ((B b - cB b • 1).map (resE E).subtype) = rdM (C.mat ξ b κ) - rd (A.cv b) • 1 := by
        ext i j
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, Matrix.one_apply, Matrix.one_apply, apply_ite (resE E).subtype, map_one,
          map_zero]
        rfl
      rw [e2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← reduction_mulVec₂ _ _ (fun i j => norm_le_one_of_mem_coefficientIntegers (hME b i j)) hw, Matrix.mulVec_smul, e]
      funext i
      have hμ1 : ‖A.cv b + μ‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (A.norm_characterEigenvalue_le_one b) hμ.le)
      show rd (c0 * ((A.cv b + μ) * v1 i)) - rd (A.cv b) * rd (c0 * v1 i) = 0
      have hwi : ‖c0 * v1 i‖ ≤ 1 := hw i
      rw [mul_left_comm, reduction_mul₅ hμ1 hwi, ← sub_mul, (reduction_eq_iff_norm_sub_lt_one hμ1 (A.norm_characterEigenvalue_le_one b)).2 (by simpa using hμ), sub_self,
        zero_mul])
  choose z hz1 hz2 using fun i => (z' i).2
  have hzn : ∀ i, ‖z i‖ ≤ 1 := fun i => norm_le_one_of_mem_coefficientIntegers (hz1 i)
  refine ⟨C.ext ξ z, C.ext_form ξ z, fun g r => sum_mem (t := Finset.univ) fun s _ =>
    mul_mem (hint _ (inv_mem (C.u_mem g).1) r s) (hz1 (C.x g, s)), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
    refine ⟨i.1.1, i.2, ?_⟩
    rw [C.ext_at]
    refine le_antisymm (hzn i) (not_lt.1 fun h => hi (Subtype.ext ?_))
    rw [← hz2 i]
    exact (norm_lt_one_iff (hzn i)).2 h
  · intro b hb J hok hrep
    let o : HeckeOperatorIndex₄ Z p W₀ w₁ := ⟨b.1, b.2, J, hok, hrep⟩
    refine ⟨A.cv o, fun hW => if_neg hW, fun hW => A.norm_characterEigenvalue_eq_one o hW, fun g r => ?_⟩
    set G := PadicHeckeOperator₂ Z κ W₀ ξ (o.w, o.i) (A.hS o.w) o.J (C.ext ξ z) with hG
    have hG' : IsPadicFormOfLevel Z w₁ (A.hS w₁) ξ G := A.top_form ξ hTE' o (C.ext_form ξ z)
    show ‖G g r - A.cv o * C.ext ξ z g r‖ < 1
    rw [C.form_eq ξ hG' g, C.form_eq ξ (C.ext_form ξ z) g]
    have e : A.cv o * (ξ (C.u g)⁻¹ *ᵥ C.ext ξ z (C.x g).1) r = (ξ (C.u g)⁻¹ *ᵥ (A.cv o • C.ext ξ z (C.x g).1)) r := by
      rw [Matrix.mulVec_smul]; rfl
    rw [e, ← Pi.sub_apply, ← Matrix.mulVec_sub]
    refine norm_mulVec_lt _ _ (fun i j => norm_le_one_of_mem_coefficientIntegers (hint _ (inv_mem (C.u_mem g).1) i j)) (fun s => ?_) r
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, C.ext_at, hG, ← C.mat_spec]
    have hi : ‖A.cv o * z (C.x g, s)‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ (A.norm_characterEigenvalue_le_one o) (norm_nonneg _) (hzn _)
    have hMi : ∀ i j, ‖C.mat ξ o κ i j‖ ≤ 1 := fun i j => norm_le_one_of_mem_coefficientIntegers (hME o i j)
    refine (reduction_eq_iff_norm_sub_lt_one (norm_mulVec_le _ _ hMi hzn _) hi).1 ?_
    rw [reduction_mul₅ (A.norm_characterEigenvalue_le_one o) (hzn _), show rd ((C.mat ξ o κ *ᵥ z) (C.x g, s)) = _ from congrFun (reduction_mulVec₂ _ _ hMi hzn) _]
    have h0 := congrArg Subtype.val (congrFun (hz o) (C.x g, s))
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    simp only [Matrix.mulVec, dotProduct, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum,
      MulMemClass.coe_mul, ZeroMemClass.coe_zero, Pi.zero_apply, B, cB] at h0
    simp only [Matrix.mulVec, dotProduct, rdM, rdV, Matrix.map_apply, hz2]
    exact sub_eq_zero.1 h0

end PGroupSetting
end ArtinAllFieldsProofs.ResidualEigenfunction
