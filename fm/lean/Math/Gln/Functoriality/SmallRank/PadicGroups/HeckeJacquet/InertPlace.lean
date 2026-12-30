import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.TwistedHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.IwahoriFactorisation
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def sw (n : ℕ) : OddUnitaryIndex n → OddUnitaryIndex n := Sum.map Sum.swap id
theorem indexSwap_swap (a : OddUnitaryIndex n) : sw n (sw n a) = a := by rcases a with (a | a) | a <;> rfl
theorem eq_indexSwap_comm (a b : OddUnitaryIndex n) : a = sw n b ↔ b = sw n a :=
  ⟨fun e => by rw [e, indexSwap_swap], fun e => by rw [e, indexSwap_swap]⟩
theorem indexEquiv_swap_val (a : OddUnitaryIndex n) : (ixE n (sw n a) : ℕ) = 2 * n - ixE n a := by
  rcases a with (a | a) | a <;> simp [UnitaryLift.ixE, sw] <;> omega
theorem gramMatrix_apply₂ {A : Type} [CommRing A] (a b : OddUnitaryIndex n) : OddFormMatrix n A a b = if b = sw n a then 1 else 0 := by
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp [UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, sw, Matrix.one_apply, eq_comm]
theorem star_apply (g : LocalInvolutionMatrixUnits n v) (a b : OddUnitaryIndex n) : (star g).val.m a b = star (g.val.m (sw n b) (sw n a)) := by
  show (OddFormMatrix n (SemilocalCompletion v) * g.val.mᴴ * OddFormMatrix n (SemilocalCompletion v)) a b = _
  simp only [Matrix.mul_apply, gramMatrix_apply₂, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, eq_indexSwap_comm b, Matrix.conjTranspose_apply]
def dH (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : LocalInvolutionMatrixUnits n v :=
  ⟨diagonal fun a => (τ a).val, diagonal fun a => (τ a)⁻¹.val,
    by
      have h : (diagonal (fun a => (τ a).val) * diagonal (fun a => (τ a)⁻¹.val) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) = 1 := by
        simp [diagonal_mul_diagonal]
      exact h,
    by
      have h : (diagonal (fun a => (τ a)⁻¹.val) * diagonal (fun a => (τ a).val) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) = 1 := by
        simp [diagonal_mul_diagonal]
      exact h⟩
theorem diagonalUnit_val₅ (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : (dH τ).val.m = diagonal fun a => (τ a).val := rfl
theorem eq_diagonalUnit_of_val {t : LocalInvolutionMatrixUnits n v} {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : t.val.m = diagonal fun a => (τ a).val) : t = dH τ :=
  Units.ext h
theorem diagonalUnit_mul₂ (τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : dH τ * dH τ' = dH (τ * τ') := Units.ext (by
  have h : (diagonal (fun a => (τ a).val) * diagonal (fun a => (τ' a).val) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) =
      diagonal fun a => ((τ * τ') a).val := by rw [diagonal_mul_diagonal]; rfl
  exact h)
theorem diagonalUnit_inv₃ (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : (dH τ)⁻¹ = dH τ⁻¹ := rfl
theorem diagonalUnit_one₂ : (dH (1 : OddUnitaryIndex n → (SemilocalCompletion v)ˣ)) = 1 := Units.ext (by
  show (diagonal _ : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) = 1; simp)
theorem star_diagonalUnit (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : star (dH τ) = dH (fun a => star (τ (sw n a))) := Units.ext (Matrix.ext fun a b => by
  show (star (dH τ)).val.m a b = (dH _).val.m a b
  rw [star_apply, diagonalUnit_val₅, diagonalUnit_val₅, diagonal_apply, diagonal_apply]
  by_cases h : a = b
  · subst h; simp [Units.coe_star]
  · rw [if_neg (fun e => h (by simpa [indexSwap_swap] using congrArg (sw n) e.symm)), if_neg h, star_zero])
theorem dH_mul_comm (τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : dH τ * dH τ' = dH τ' * dH τ := by rw [diagonalUnit_mul₂, diagonalUnit_mul₂, mul_comm]
theorem toGeneralLinear_diagonalUnit (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : toH (chosenPlaceAbove₂ v) (dH τ) =
    dgI (fun i => Units.map (evO (chosenPlaceAbove₂ v)).toMonoidHom (τ ((ixE n).symm i))) := Units.ext (Matrix.ext fun i j => by
  rw [toGeneralLinear_val_apply, diagonalUnit_val₅]
  simp only [dgI, diagonal_apply, Units.coe_map, Equiv.apply_eq_iff_eq]
  split_ifs <;> simp)
end UnitaryBaseChange.ContractingHeckeOperators
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem toGeneralLinear_sub_one_apply (g : LocalInvolutionMatrixUnits n v) (i k : Fin (2 * n + 1)) : ((toH (chosenPlaceAbove₂ v) g).val - 1) i k =
    evO (chosenPlaceAbove₂ v) (g.val.m ((ixE n).symm i) ((ixE n).symm k) - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) ((ixE n).symm i) ((ixE n).symm k)) := by
  rw [Matrix.sub_apply, toGeneralLinear_val_apply, map_sub]
  by_cases h : i = k
  · subst h; simp
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h ((ixE n).symm.injective e)), map_zero]
theorem toGeneralLinear_sub_one_apply_indexEquiv (g : LocalInvolutionMatrixUnits n v) (a b : OddUnitaryIndex n) : ((toH (chosenPlaceAbove₂ v) g).val - 1) (ixE n a) (ixE n b) =
    evO (chosenPlaceAbove₂ v) (g.val.m a b - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b) := by
  rw [Matrix.sub_apply, toGeneralLinear_val_apply, map_sub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h ((ixE n).injective e)), map_zero]
section ns
variable (hv : ¬ Split v)
include hv
theorem Kj_eq_comap_principalCongruenceSubgroup {j : ℕ} (hj : 1 ≤ j) : PrincipalLevelSubgroup n v j = (PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j).comap (toH (chosenPlaceAbove₂ v)) := by
  have hq : UnitaryLift.residueCardAbove v = SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 := rfl
  have key : ∀ g : LocalInvolutionMatrixUnits n v, (g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v ∧ ∀ a b, ‖(g.val.m - 1) a b‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ j) ↔
      toH (chosenPlaceAbove₂ v) g ∈ PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j := by
    intro g
    rw [mem_principalCongruenceSubgroupGL_iff, ← mem_integral_iff_toGeneralLinear_mem hv]
    refine and_congr_right fun _ => ?_
    unfold Cong
    constructor
    · intro h i k
      have := h ((ixE n).symm i) ((ixE n).symm k)
      change ‖g.val.m _ _ - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) _ _‖ ≤ _ at this
      rw [toGeneralLinear_sub_one_apply, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv, ← hq]; exact this
    · intro h a b
      have := h (ixE n a) (ixE n b)
      rw [toGeneralLinear_sub_one_apply_indexEquiv, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv, ← hq] at this
      exact this
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun g hg => (key g).1 hg
  · intro g hg; exact Subgroup.subset_closure ((key g).2 hg)
end ns
def Lvl (J : Subgroup (LocalInvolutionMatrixUnits n v)) : Prop := J = IwH n v ∨ ∃ j, 1 ≤ j ∧ J = PrincipalLevelSubgroup n v j
abbrev InertUnipotentRadical (n : ℕ) (v : V E) : Subgroup (LocalInvolutionMatrixUnits n v) := (unipotentRadicalGL (μ0 (2 * n + 1)) (Fv E (chosenPlaceAbove₂ v).1)).comap (toH (chosenPlaceAbove₂ v))
abbrev InertLeviSubgroup (n : ℕ) (v : V E) : Subgroup (LocalInvolutionMatrixUnits n v) := (weightLeviGL (chosenPlaceAbove₂ v).1 (μ0 (2 * n + 1))).comap (toH (chosenPlaceAbove₂ v))
abbrev NmH (n : ℕ) (v : V E) : Subgroup (LocalInvolutionMatrixUnits n v) := (unipotentRadicalGL (-μ0 (2 * n + 1)) (Fv E (chosenPlaceAbove₂ v).1)).comap (toH (chosenPlaceAbove₂ v))
def Mono (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : Prop := ∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖
section ns
variable (hv : ¬ Split v)
include hv
theorem lvl_data {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) : ∃ J' : Subgroup (GL (Fin (2 * n + 1)) (Fv E (chosenPlaceAbove₂ v).1)),
    J = J'.comap (toH (chosenPlaceAbove₂ v)) ∧ CjP J' ∧
    Fac J' (unipotentRadicalGL (μ0 _) (Fv E (chosenPlaceAbove₂ v).1)) (weightLeviGL (chosenPlaceAbove₂ v).1 (μ0 _)) (unipotentRadicalGL (-μ0 _) (Fv E (chosenPlaceAbove₂ v).1)) ∧
    IsOpen (J' : Set (GL (Fin (2 * n + 1)) (Fv E (chosenPlaceAbove₂ v).1))) ∧
      IsCompact (J' : Set (GL (Fin (2 * n + 1)) (Fv E (chosenPlaceAbove₂ v).1))) := by
  rcases hJ with rfl | ⟨j, hj, rfl⟩
  · exact ⟨_, iwahori_eq_comap_toGeneralLinear hv, diagonalConjStable_iwahori, fac_Iw', SimpleTraceFormula.Iw.I_open, SimpleTraceFormula.Iw.I_cpt⟩
  · exact ⟨_, Kj_eq_comap_principalCongruenceSubgroup hv hj, diagonalConjStable_principalCongruence hj, principalCongruenceSubgroup_iwahoriFactorisation hj, principalCongruenceSubgroupGL_open j, principalCongruenceSubgroupGL_compact j⟩
theorem mono_map {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : Mono τ) : ∀ i k : Fin (2 * n + 1), i ≤ k →
    ‖(Units.map (evO (chosenPlaceAbove₂ v)).toMonoidHom (τ ((ixE n).symm i))).val‖ ≤
      ‖(Units.map (evO (chosenPlaceAbove₂ v)).toMonoidHom (τ ((ixE n).symm k))).val‖ := fun i k hik => by
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv]
  exact h _ _ (by simpa using hik)
theorem posH {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : Mono τ) :
    Pos J (InertUnipotentRadical n v) (InertLeviSubgroup n v) (NmH n v) (dH τ) := by
  obtain ⟨J', rfl, hC, -, -, -⟩ := lvl_data hv hJ
  exact Pos.comap _ (by rw [toGeneralLinear_diagonalUnit]; exact contracting_diagonalGL_of_norm_mono hC (mono_map hv h))
theorem level_iwahoriFactorisation_inert {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) : Fac J (InertUnipotentRadical n v) (InertLeviSubgroup n v) (NmH n v) := by
  obtain ⟨J', rfl, -, hF, -, -⟩ := lvl_data hv hJ
  refine Fac.comap _ (toGeneralLinear_bijective hv).1 fun j hj _ => ?_
  obtain ⟨a, ha, b, hb, c, hc, e⟩ := hF j hj
  exact ⟨a, ha, b, hb, c, hc, e, (toGeneralLinear_bijective hv).2 a, (toGeneralLinear_bijective hv).2 b, (toGeneralLinear_bijective hv).2 c⟩
theorem finite_doubleCoset_of_level {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) (t : LocalInvolutionMatrixUnits n v) : (UnitaryTraceComparison.dc J t).Finite := by
  obtain ⟨J', rfl, -, -, hO, hK⟩ := lvl_data hv hJ
  exact finite_dc_comap _ t (UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact hO hK _)
theorem hkH {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) {τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : Mono τ) (h' : Mono τ')
    (ρ : Rp (LocalInvolutionMatrixUnits n v)) (y : ρ.Y) (hy : y ∈ fx ρ J) :
    hk ρ J (dH τ) (hk ρ J (dH τ') y) = hk ρ J (dH τ * dH τ') y :=
  hecke_mul_of_contracting ρ.π (level_iwahoriFactorisation_inert hv hJ) (posH hv hJ h) (posH hv hJ h') (finite_doubleCoset_of_level hv hJ)
    (fun j hj => (Representation.mem_invariants _ _).1 hy ⟨j, hj⟩)
end ns
end UnitaryBaseChange.ContractingHeckeOperators
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem nu_star (x : (SemilocalCompletion v)ˣ) : ‖(star x).val‖ = ‖x.val‖ := by rw [Units.coe_star, norm_star]
def τN (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : OddUnitaryIndex n → (SemilocalCompletion v)ˣ := fun a => (star (τ (sw n a)))⁻¹ * τ a
theorem twistedNorm_diagonalUnit (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : twistedNorm₂ (dH τ) = dH (τN τ) := by
  rw [twistedNorm₂, star_diagonalUnit, diagonalUnit_inv₃, diagonalUnit_mul₂]; rfl
theorem τN_mul (τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : τN (τ * τ') = τN τ * τN τ' := by
  funext a; simp only [τN, Pi.mul_apply, star_mul, _root_.mul_inv_rev]
  simp only [mul_comm, mul_left_comm, mul_assoc]
theorem τN_st (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : τN (fun a => (star (τ (sw n a)))⁻¹) = τN τ := by
  funext a; simp only [τN, star_inv, star_star, indexSwap_swap, inv_inv, mul_comm]
theorem τN_mem (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : dH (τN τ) ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) := by
  show star (dH (τN τ)) * dH (τN τ) = 1
  rw [star_diagonalUnit, diagonalUnit_mul₂, ← diagonalUnit_one₂]; congr 1
  funext a; simp only [τN, Pi.mul_apply, Pi.one_apply, star_mul, star_inv, star_star, indexSwap_swap]
  simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel]
  simp
theorem inG_nG_dH_eq_nrmT (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : inG (nG (dH τ)) = twistedNorm₂ (dH τ) := by
  have h : ∃ s, inG s = twistedNorm₂ (dH τ) := by rw [twistedNorm_diagonalUnit]; exact (mem_unitarySubgroup_iff_mem_range _).1 (τN_mem τ)
  exact Classical.epsilon_spec h
theorem unitaryInclusion_injective₃ : Function.Injective (inG (n := n) (v := v)) := Subtype.val_injective
theorem unitaryNorm_diagonalUnit_mul (τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : nG (dH τ * dH τ') = nG (dH τ) * nG (dH τ') := unitaryInclusion_injective₃ (by
  rw [map_mul, inG_nG_dH_eq_nrmT, inG_nG_dH_eq_nrmT, diagonalUnit_mul₂, inG_nG_dH_eq_nrmT, twistedNorm_diagonalUnit, twistedNorm_diagonalUnit, twistedNorm_diagonalUnit, τN_mul, diagonalUnit_mul₂])
theorem nG_inv_star_dH (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : nG (star (dH τ))⁻¹ = nG (dH τ) := by
  rw [star_diagonalUnit, diagonalUnit_inv₃]
  show nG (dH fun a => (star (τ (sw n a)))⁻¹) = _
  exact unitaryInclusion_injective₃ (by rw [inG_nG_dH_eq_nrmT, inG_nG_dH_eq_nrmT, twistedNorm_diagonalUnit, twistedNorm_diagonalUnit, τN_st])
section ns
variable (hv : ¬ Split v)
include hv
theorem nu_one : ‖(1 : SemilocalCompletion v)‖ = 1 := by rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v), map_one, norm_one]
theorem nu_mul (x y : (SemilocalCompletion v)ˣ) : ‖(x * y).val‖ = ‖x.val‖ * ‖y.val‖ := by rw [Units.val_mul, UnitaryLift.norm_mul_of_not_split hv]
theorem nu_inv (x : (SemilocalCompletion v)ˣ) : ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← nu_mul hv, mul_inv_cancel, Units.val_one, nu_one hv]
theorem nu_pos (x : (SemilocalCompletion v)ˣ) : 0 < ‖x.val‖ := by
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v)]
  exact norm_pos_iff.2 (x.map (evO (chosenPlaceAbove₂ v)).toMonoidHom).ne_zero
theorem indexEquiv_swap_le_swap {a b : OddUnitaryIndex n} (h : ixE n a ≤ ixE n b) : ixE n (sw n b) ≤ ixE n (sw n a) := by
  rw [Fin.le_def, indexEquiv_swap_val, indexEquiv_swap_val]; rw [Fin.le_def] at h; omega
theorem mono_τN {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : Mono τ) : Mono (τN τ) := fun a b hab => by
  simp only [τN, nu_mul hv, nu_inv hv, nu_star]
  exact mul_le_mul (inv_anti₀ (nu_pos hv _) (h _ _ (indexEquiv_swap_le_swap hv hab))) (h a b hab) (nu_pos hv _).le
    (inv_nonneg.2 (nu_pos hv _).le)
end ns
end UnitaryBaseChange.ContractingHeckeOperators
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem one_apply_indexEquiv (a b : OddUnitaryIndex n) : (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E (chosenPlaceAbove₂ v).1)) (ixE n a) (ixE n b) =
    evO (chosenPlaceAbove₂ v) ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h ((ixE n).injective e)), map_zero]
theorem star_one_apply_swap (a b : OddUnitaryIndex n) : star ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) (sw n b) (sw n a)) = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b := by
  by_cases h : a = b
  · subst h; simp
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (by simpa [indexSwap_swap] using congrArg (sw n) e.symm)), star_zero]
theorem indexSwap_ne {a b : OddUnitaryIndex n} (h : a ≠ b) : sw n b ≠ sw n a := fun e => h (by simpa [indexSwap_swap] using congrArg (sw n) e.symm)
section ns
variable (hv : ¬ Split v)
include hv
theorem toGeneralLinear_apply_indexEquiv (g : LocalInvolutionMatrixUnits n v) (a b : OddUnitaryIndex n) : (toH (chosenPlaceAbove₂ v) g).val (ixE n a) (ixE n b) = evO (chosenPlaceAbove₂ v) (g.val.m a b) := by
  rw [toGeneralLinear_val_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem mem_unipotent_iff_entries (g : LocalInvolutionMatrixUnits n v) : g ∈ InertUnipotentRadical n v ↔ ∀ a b, ixE n b ≤ ixE n a → g.val.m a b = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b := by
  rw [Subgroup.mem_comap, mem_unipotentRadicalGL]
  constructor
  · intro h a b hab
    have := h (ixE n a) (ixE n b) (by simp only [μ0, neg_le_neg_iff, Nat.cast_le, Fin.val_fin_le]; exact hab)
    rw [toGeneralLinear_apply_indexEquiv hv, one_apply_indexEquiv] at this; exact UnitaryLift.semilocalEval_injective_of_not_split hv _ this
  · intro h i k hik
    obtain ⟨a, rfl⟩ := (ixE n).surjective i
    obtain ⟨b, rfl⟩ := (ixE n).surjective k
    rw [toGeneralLinear_apply_indexEquiv hv, one_apply_indexEquiv, h a b (by simpa [μ0] using hik)]
theorem mem_lowerUnipotent_iff (g : LocalInvolutionMatrixUnits n v) : g ∈ NmH n v ↔ ∀ a b, ixE n a ≤ ixE n b → g.val.m a b = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b := by
  rw [Subgroup.mem_comap, mem_unipotentRadicalGL]
  constructor
  · intro h a b hab
    have := h (ixE n a) (ixE n b) (by simp only [Pi.neg_apply, μ0, neg_neg, Nat.cast_le, Fin.val_fin_le]; exact hab)
    rw [toGeneralLinear_apply_indexEquiv hv, one_apply_indexEquiv] at this; exact UnitaryLift.semilocalEval_injective_of_not_split hv _ this
  · intro h i k hik
    obtain ⟨a, rfl⟩ := (ixE n).surjective i
    obtain ⟨b, rfl⟩ := (ixE n).surjective k
    rw [toGeneralLinear_apply_indexEquiv hv, one_apply_indexEquiv, h a b (by simpa [μ0] using hik)]
theorem mem_diagonalTorus_iff (g : LocalInvolutionMatrixUnits n v) : g ∈ InertLeviSubgroup n v ↔ ∀ a b, a ≠ b → g.val.m a b = 0 := by
  rw [Subgroup.mem_comap, mem_weightLeviGL]
  constructor
  · intro h a b hab
    have := h (ixE n a) (ixE n b) (fun e => hab ((ixE n).injective (μ0_inj e)))
    rw [toGeneralLinear_apply_indexEquiv hv] at this; exact UnitaryLift.semilocalEval_injective_of_not_split hv _ (by rw [this, map_zero])
  · intro h i k hik
    obtain ⟨a, rfl⟩ := (ixE n).surjective i
    obtain ⟨b, rfl⟩ := (ixE n).surjective k
    rw [toGeneralLinear_apply_indexEquiv hv, h a b (fun e => hik (by rw [e])), map_zero]
theorem star_mem_upperUnipotent : ∀ g ∈ InertUnipotentRadical n v, star g ∈ InertUnipotentRadical n v := fun g hg => (mem_unipotent_iff_entries hv _).2 fun a b hab => by
  rw [star_apply, (mem_unipotent_iff_entries hv g).1 hg _ _ (indexEquiv_swap_le_swap hv hab), star_one_apply_swap]
theorem star_mem_lowerUnipotent : ∀ g ∈ NmH n v, star g ∈ NmH n v := fun g hg => (mem_lowerUnipotent_iff hv _).2 fun a b hab => by
  rw [star_apply, (mem_lowerUnipotent_iff hv g).1 hg _ _ (indexEquiv_swap_le_swap hv hab), star_one_apply_swap]
theorem star_mem_diagonalTorus : ∀ g ∈ InertLeviSubgroup n v, star g ∈ InertLeviSubgroup n v := fun g hg => (mem_diagonalTorus_iff hv _).2 fun a b hab => by
  rw [star_apply, (mem_diagonalTorus_iff hv g).1 hg _ _ (indexSwap_ne hab), star_zero]
theorem inert_iwahoriFactorisation_unique : ∀ a ∈ InertUnipotentRadical n v, ∀ a1 ∈ InertUnipotentRadical n v, ∀ b ∈ InertLeviSubgroup n v, ∀ b1 ∈ InertLeviSubgroup n v, ∀ c ∈ NmH n v, ∀ c1 ∈ NmH n v,
    a * b * c = a1 * b1 * c1 → a = a1 ∧ b = b1 ∧ c = c1 := fun a ha a1 ha1 b hb b1 hb1 c hc c1 hc1 e => by
  have := fac_uniq ha ha1 hb hb1 hc hc1 (by simpa using congrArg (toH (chosenPlaceAbove₂ v)) e)
  exact ⟨(toGeneralLinear_bijective hv).1 this.1, (toGeneralLinear_bijective hv).1 this.2.1, (toGeneralLinear_bijective hv).1 this.2.2⟩
theorem unitaryLevelPullback_iwahoriFactorisation {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) :
    Fac (UnitaryLevelPullback J) ((InertUnipotentRadical n v).comap inG) ((InertLeviSubgroup n v).comap inG) ((NmH n v).comap inG) :=
  Fac.comap inG unitaryInclusion_injective₃ fun j hj hr => by
    obtain ⟨a, ha, b, hb, c, hc, e, sa, sb, sc⟩ :=
      fac_U (level_iwahoriFactorisation_inert hv hJ) (star_mem_upperUnipotent hv) (star_mem_diagonalTorus hv) (star_mem_lowerUnipotent hv) (inert_iwahoriFactorisation_unique hv) hj ((mem_unitarySubgroup_iff_mem_range j).2 hr)
    exact ⟨a, ha, b, hb, c, hc, e, (mem_unitarySubgroup_iff_mem_range a).1 sa, (mem_unitarySubgroup_iff_mem_range b).1 sb, (mem_unitarySubgroup_iff_mem_range c).1 sc⟩
theorem contracting_unitaryNorm_of_mono {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : Mono τ) :
    Pos (UnitaryLevelPullback J) ((InertUnipotentRadical n v).comap inG) ((InertLeviSubgroup n v).comap inG) ((NmH n v).comap inG) (nG (dH τ)) :=
  Pos.comap inG (by rw [inG_nG_dH_eq_nrmT, twistedNorm_diagonalUnit]; exact posH hv hJ (mono_τN hv h))
theorem hkG {J : Subgroup (LocalInvolutionMatrixUnits n v)} (hJ : Lvl J) {τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : Mono τ) (h' : Mono τ')
    (ρ : Rp (LocalOddUnitary n v)) (y : ρ.Y) (hy : y ∈ fx ρ (UnitaryLevelPullback J)) :
    hk ρ (UnitaryLevelPullback J) (nG (dH τ)) (hk ρ (UnitaryLevelPullback J) (nG (dH τ')) y) = hk ρ (UnitaryLevelPullback J) (nG (dH τ * dH τ')) y := by
  rw [unitaryNorm_diagonalUnit_mul]
  exact hecke_mul_of_contracting ρ.π (unitaryLevelPullback_iwahoriFactorisation hv hJ) (contracting_unitaryNorm_of_mono hv hJ h) (contracting_unitaryNorm_of_mono hv hJ h') (fun s => finite_dc_comap _ s (finite_doubleCoset_of_level hv hJ _))
    (fun j hj => (Representation.mem_invariants _ _).1 hy ⟨j, hj⟩)
end ns
end UnitaryBaseChange.ContractingHeckeOperators
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def DiagonalKindCondition (J : Subgroup (LocalInvolutionMatrixUnits n v)) (τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ) : Prop :=
  (J = IwH n v ∧ ∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) ∨
  ((∃ j, 1 ≤ j ∧ J = PrincipalLevelSubgroup n v j) ∧ (∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) ∧
    (∀ a b, ‖(τ a).val‖ = ‖(τ b).val‖ → τ a = τ b) ∧ τ (.inr ()) = 1 ∧
    ∀ a b, τ a = τ b → τ (Sum.map Sum.swap id a) = τ (Sum.map Sum.swap id b))
theorem kind_iff {J : Subgroup (LocalInvolutionMatrixUnits n v)} {t : LocalInvolutionMatrixUnits n v} : Kind J t ↔ (J = IntegralLevelSubgroup n v ∧ t = 1) ∨ ∃ τ, t = dH τ ∧ DiagonalKindCondition J τ :=
  or_congr_right (exists_congr fun τ => and_congr_left' ⟨eq_diagonalUnit_of_val, fun h => h ▸ diagonalUnit_val₅ τ⟩)
theorem level_and_mono_of_diagonalKindCondition {J : Subgroup (LocalInvolutionMatrixUnits n v)} {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : DiagonalKindCondition J τ) : Lvl J ∧ Mono τ := by
  rcases h with ⟨rfl, s⟩ | ⟨⟨j, hj, rfl⟩, m, -⟩
  · refine ⟨Or.inl rfl, fun a b hab => ?_⟩
    rcases lt_or_eq_of_le hab with h | h
    · exact (s a b h).le
    · rw [(ixE n).injective h]
  · exact ⟨Or.inr ⟨j, hj, rfl⟩, m⟩
theorem eq_of_mul {x x' y y' : ℝ} (hx : 0 < x) (hx' : 0 < x') (h1 : x ≤ y) (h2 : x' ≤ y') (e : x * x' = y * y') :
    x = y ∧ x' = y' := by
  constructor
  · by_contra h
    exact (mul_lt_mul (lt_of_le_of_ne h1 h) h2 hx' (hx.trans_le h1).le).ne e
  · by_contra h
    exact (mul_lt_mul' h1 (lt_of_le_of_ne h2 h) hx'.le (hx.trans_le h1)).ne e
section ns
variable (hv : ¬ Split v)
include hv
theorem diagonalKindCondition_mul {J : Subgroup (LocalInvolutionMatrixUnits n v)} {τ τ' : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h1 : DiagonalKindCondition J τ) (h2 : DiagonalKindCondition J τ') : DiagonalKindCondition J (τ * τ') := by
  have p := nu_pos hv
  rcases h1 with ⟨rfl, s1⟩ | ⟨hj1, m1, e1, o1, w1⟩ <;> rcases h2 with ⟨hJ2, s2⟩ | ⟨hj2, m2, e2, o2, w2⟩
  · exact Or.inl ⟨rfl, fun a b h => by
      rw [Pi.mul_apply, Pi.mul_apply, nu_mul hv, nu_mul hv]; exact mul_lt_mul (s1 a b h) (s2 a b h).le (p _) (p _).le⟩
  · exact Or.inl ⟨rfl, fun a b h => by
      rw [Pi.mul_apply, Pi.mul_apply, nu_mul hv, nu_mul hv]; exact mul_lt_mul (s1 a b h) (m2 a b h.le) (p _) (p _).le⟩
  · exact Or.inl ⟨hJ2, fun a b h => by
      rw [Pi.mul_apply, Pi.mul_apply, nu_mul hv, nu_mul hv]; exact mul_lt_mul' (m1 a b h.le) (s2 a b h) (p _).le (p _)⟩
  · have both : ∀ a b, ‖((τ * τ') a).val‖ = ‖((τ * τ') b).val‖ → τ a = τ b ∧ τ' a = τ' b := fun a b h => by
      rw [Pi.mul_apply, Pi.mul_apply, nu_mul hv, nu_mul hv] at h
      rcases le_total (ixE n a) (ixE n b) with hab | hab
      · obtain ⟨x, y⟩ := eq_of_mul (p _) (p _) (m1 a b hab) (m2 a b hab) h
        exact ⟨e1 a b x, e2 a b y⟩
      · obtain ⟨x, y⟩ := eq_of_mul (p _) (p _) (m1 b a hab) (m2 b a hab) h.symm
        exact ⟨(e1 b a x).symm, (e2 b a y).symm⟩
    refine Or.inr ⟨hj1, fun a b h => ?_, fun a b h => ?_, by simp [o1, o2], fun a b h => ?_⟩
    · rw [Pi.mul_apply, Pi.mul_apply, nu_mul hv, nu_mul hv]
      exact mul_le_mul (m1 a b h) (m2 a b h) (p _).le (p _).le
    · obtain ⟨x, y⟩ := both a b h; rw [Pi.mul_apply, Pi.mul_apply, x, y]
    · obtain ⟨x, y⟩ := both a b (by rw [h])
      rw [Pi.mul_apply, Pi.mul_apply, w1 a b x, w2 a b y]
theorem indexEquiv_swap_lt_swap {a b : OddUnitaryIndex n} (h : ixE n a < ixE n b) : ixE n (sw n b) < ixE n (sw n a) := by
  rw [Fin.lt_def, indexEquiv_swap_val, indexEquiv_swap_val]; rw [Fin.lt_def] at h; have := (ixE n b).2; omega
theorem diagonalKindCondition_star_swap_inv {J : Subgroup (LocalInvolutionMatrixUnits n v)} {τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (h : DiagonalKindCondition J τ) : DiagonalKindCondition J (fun a => (star (τ (sw n a)))⁻¹) := by
  have p := nu_pos hv
  have nm : ∀ a, ‖((star (τ (sw n a)))⁻¹).val‖ = ‖(τ (sw n a)).val‖⁻¹ := fun a => by rw [nu_inv hv, nu_star]
  rcases h with ⟨rfl, s⟩ | ⟨hj, m, e, o, w⟩
  · exact Or.inl ⟨rfl, fun a b h => by rw [nm, nm]; exact inv_strictAnti₀ (p _) (s _ _ (indexEquiv_swap_lt_swap hv h))⟩
  · refine Or.inr ⟨hj, fun a b h => ?_, fun a b h => ?_, ?_, fun a b h => ?_⟩
    · rw [nm, nm]; exact inv_anti₀ (p _) (m _ _ (indexEquiv_swap_le_swap hv h))
    · rw [nm, nm, _root_.inv_inj] at h; simp only [e _ _ h]
    · show (star (τ (.inr ())))⁻¹ = 1; rw [o, star_one, inv_one]
    · have h' : τ (sw n a) = τ (sw n b) := star_injective (inv_injective h)
      have := w _ _ h'
      change τ (sw n (sw n a)) = τ (sw n (sw n b)) at this
      rw [indexSwap_swap, indexSwap_swap] at this
      change (star (τ (sw n (sw n a))))⁻¹ = (star (τ (sw n (sw n b))))⁻¹
      rw [indexSwap_swap, indexSwap_swap, this]
theorem kind_mul {J : Subgroup (LocalInvolutionMatrixUnits n v)} {t t' : LocalInvolutionMatrixUnits n v} (h1 : Kind J t) (h2 : Kind J t') : Kind J (t * t') := by
  rcases kind_iff.1 h1 with ⟨-, rfl⟩ | ⟨σ1, rfl, k1⟩
  · rwa [one_mul]
  rcases kind_iff.1 h2 with ⟨-, rfl⟩ | ⟨σ2, rfl, k2⟩
  · rwa [mul_one]
  rw [diagonalUnit_mul₂]; exact kind_iff.2 (Or.inr ⟨_, rfl, diagonalKindCondition_mul hv k1 k2⟩)
theorem kind_st {J : Subgroup (LocalInvolutionMatrixUnits n v)} {t : LocalInvolutionMatrixUnits n v} (h : Kind J t) : Kind J (star t)⁻¹ := by
  rcases kind_iff.1 h with ⟨hJ, rfl⟩ | ⟨σ, rfl, k⟩
  · exact kind_iff.2 (Or.inl ⟨hJ, by simp⟩)
  · rw [star_diagonalUnit, diagonalUnit_inv₃]; exact kind_iff.2 (Or.inr ⟨fun a => (star (σ (sw n a)))⁻¹, rfl, diagonalKindCondition_star_swap_inv hv k⟩)
end ns
end UnitaryBaseChange.ContractingHeckeOperators
end
end
