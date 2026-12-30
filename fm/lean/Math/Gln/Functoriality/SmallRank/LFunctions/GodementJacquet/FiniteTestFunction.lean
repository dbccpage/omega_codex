import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi finiteAdeleAddChar)
open RankinSelbergTheory.D (pf IsLocalBruhatFamily bO lv rd mem_integralBox_iff msf)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev MatrixEntryIndex₂ (n : ℕ) := Fin n × Fin n
def cE (v : Pl K) : E5.LocalMatrix₄ K v n ≃ₜ+ (MatrixEntryIndex₂ n → Fv K v) where
  toFun x i := x i.1 i.2
  invFun y a b := y (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem rdI : L1.IsRestrictedProduct (lv (K := K) (ι := MatrixEntryIndex₂ n)) (bO (MatrixEntryIndex₂ n)) := rd
theorem nrm_le {v : Pl K} {y : MatrixEntryIndex₂ n → Fv K v} (h : ∀ a b, ‖y (a, b)‖ ≤ 1) : ‖y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ⟨a, b⟩ => h a b
theorem B_eq (v : Pl K) : {x : E5.LocalMatrix₄ K v n | ∀ a b, ‖x a b‖ ≤ 1} = Set.pi univ fun _ => Set.pi univ fun _ => {x : Fv K v | ‖x‖ ≤ 1} := by
  ext; simp
theorem matrixVolume_isAddHaarMeasure_and_unitBox_eq_one (v : Pl K) : (E5.localMatrixHaarMeasure v n).IsAddHaarMeasure ∧ E5.localMatrixHaarMeasure v n {x | ∀ a b, ‖x a b‖ ≤ 1} = 1 :=
  SymplecticTransfer.normalizedAddHaar_spec (by rw [B_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int v) le_rfl (by
    have o : IsOpen {x : E5.LocalMatrix₄ K v n | ∀ a b, ‖x a b‖ ≤ 1} := by
      rw [B_eq]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_set_pi finite_univ fun _ _ => SymplecticTransfer.isOpen_int v
    rw [o.interior_eq]; exact ⟨0, by simp⟩)
instance (v : Pl K) : (E5.localMatrixHaarMeasure v n).IsAddHaarMeasure := (matrixVolume_isAddHaarMeasure_and_unitBox_eq_one v).1
def nu (n : ℕ) (v : Pl K) : Measure (MatrixEntryIndex₂ n → Fv K v) := (E5.localMatrixHaarMeasure v n).map (cE v)
instance (v : Pl K) : (nu n v).IsAddHaarMeasure := (cE v).isAddHaarMeasure_map _
theorem int_nu (v : Pl K) (f : (MatrixEntryIndex₂ n → Fv K v) → ℂ) : ∫ x, f x ∂nu n v = ∫ x, f (cE v x) ∂E5.localMatrixHaarMeasure v n :=
  (cE v).toHomeomorph.measurableEmbedding.integral_map f
theorem nu_O (v : Pl K) : nu n v {x | ‖x‖ ≤ 1} = 1 := by
  have m : MeasurableSet {x : MatrixEntryIndex₂ n → Fv K v | ‖x‖ ≤ 1} := (rdI.Bo v).measurableSet
  have ms : Measurable (cE (n := n) v : E5.LocalMatrix₄ K v n → (MatrixEntryIndex₂ n → Fv K v)) := (cE v).continuous.measurable
  rw [nu, Measure.map_apply ms m, ← (matrixVolume_isAddHaarMeasure_and_unitBox_eq_one v).2]
  congr 1; ext x
  exact ⟨fun h a b => (norm_le_pi_norm ((cE v) x) (a, b)).trans h,
    fun h => nrm_le h⟩
def Pt (S : Finset (Pl K)) (Φ : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ) (v : Pl K) (x : MatrixEntryIndex₂ n → Fv K v) : ℂ :=
  if v ∈ S then Φ v ((cE v).symm x) else if ‖x‖ ≤ 1 then 1 else 0
variable {S : Finset (Pl K)} {Φ : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ}
theorem Pt_fin (S : Finset (Pl K)) (Φ : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ) (x : MatrixEntryIndex₂ n → FiniteAdeles₄ K) :
    (Function.mulSupport fun v => Pt S Φ v fun i => ev v (x i)).Finite :=
  msf ((S.finite_toSet.eventually_cofinite_notMem.and (rd.fin x)).mono fun v e => by
    rw [Pt, if_neg (by simpa using e.1), if_pos (show ‖fun i => ev v (x i)‖ ≤ 1 from e.2)])
theorem product_localMatrixFactor_eq (S : Finset (Pl K)) (Φ : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ) (x : MatrixEntryIndex₂ n → FiniteAdeles₄ K) : pf (Pt S Φ) x = E5.fP S Φ x := by
  rw [E5.fP, pf]
  by_cases h : ∀ v ∉ S, ∀ a b, ‖ev v (x (a, b))‖ ≤ 1
  · rw [if_pos h, mul_one, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun c => hv ?_]
    · exact Finset.prod_congr rfl fun v hv => if_pos hv
    · have c' : v ∉ S := by simpa using c
      rw [Pt, if_neg c', if_pos (nrm_le (y := fun i => ev v (x i)) (h v c'))]
  · push Not at h
    obtain ⟨v, hv, a, b, hab⟩ := h
    rw [if_neg (by push Not; exact ⟨v, hv, a, b, hab⟩), mul_zero]
    refine finprod_eq_zero _ v ?_ (Pt_fin S Φ x)
    rw [Pt, if_neg hv, if_neg fun e => absurd ((norm_le_pi_norm (fun i => ev v (x i)) (a, b)).trans e) hab.not_ge]
theorem adm (hΦ : ∀ v ∈ S, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) : IsLocalBruhatFamily (Pt S Φ) := by
  refine ⟨fun v => ?_, S.finite_toSet.eventually_cofinite_notMem.mono fun v hv x => ?_⟩
  · by_cases h : v ∈ S
    · have e : Pt S Φ v = Φ v ∘ (cE v).symm := funext fun x => if_pos h
      rw [e]
      exact ⟨(hΦ v h).1.comp_continuous (cE v).symm.continuous, (hΦ v h).2.comp_homeomorph (cE v).symm.toHomeomorph⟩
    · have e : Pt S Φ v = fun x => if ‖x‖ ≤ 1 then 1 else 0 := funext fun x => if_neg h
      rw [e]
      refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (rdI.Bc v) fun x hx => if_neg hx⟩
      by_cases c : x ∈ bO (MatrixEntryIndex₂ n) v
      · filter_upwards [(rdI.Bo v).mem_nhds c] with z hz
        rw [if_pos (show ‖z‖ ≤ 1 from hz), if_pos (show ‖x‖ ≤ 1 from c)]
      · filter_upwards [(rdI.Bc v).isClosed.isOpen_compl.mem_nhds c] with z hz
        rw [if_neg (show ¬‖z‖ ≤ 1 from hz), if_neg (show ¬‖x‖ ≤ 1 from c)]
  · rw [Pt, if_neg (by simpa using hv)]
theorem loc_S {v : Pl K} (hv : v ∈ S) (y : MatrixEntryIndex₂ n → Fv K v) :
    ∫ x, Pt S Φ v x * psi v (x ⬝ᵥ y) ∂nu n v = E5.localMatrixFourierTransform v (Φ v) ((cE v).symm y) := by
  rw [int_nu, E5.localMatrixFourierTransform]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [Pt, if_pos hv, ContinuousAddEquiv.symm_apply_apply]
  congr 3
  exact Fintype.sum_prod_type _
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi finiteAdeleAddChar)
open RankinSelbergTheory.D (pf IsLocalBruhatFamily bO lv rd mem_integralBox_iff msf)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {S : Finset (Pl K)} {Φ : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ}
theorem loc_O {v : Pl K} (hv : v ∉ S) (hU : SymplecticTransfer.Unram v (psi v)) (y : MatrixEntryIndex₂ n → Fv K v) :
    ∫ x, Pt S Φ v x * psi v (x ⬝ᵥ y) ∂nu n v = if ‖y‖ ≤ 1 then 1 else 0 := by
  have e : ∀ x, Pt S Φ v x = if ‖x‖ ≤ 1 then 1 else 0 := fun x => if_neg hv
  simp_rw [e]
  have m : MeasurableSet {x : MatrixEntryIndex₂ n → Fv K v | ‖x‖ ≤ 1} := (rdI.Bo v).measurableSet
  by_cases hy : ‖y‖ ≤ 1
  · rw [if_pos hy]
    have : ∀ x : MatrixEntryIndex₂ n → Fv K v, (if ‖x‖ ≤ 1 then (1 : ℂ) else 0) * psi v (x ⬝ᵥ y) =
        ({x | ‖x‖ ≤ 1} : Set (MatrixEntryIndex₂ n → Fv K v)).indicator (fun _ => (1 : ℂ)) x := fun x => by
      by_cases hx : ‖x‖ ≤ 1
      · rw [if_pos hx, Set.indicator_of_mem (show x ∈ {x : MatrixEntryIndex₂ n → Fv K v | ‖x‖ ≤ 1} from hx), RankinSelbergTheory.D.psi_dot hx hy]; simp
      · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ {x : MatrixEntryIndex₂ n → Fv K v | ‖x‖ ≤ 1} from hx), zero_mul]
    simp_rw [this]
    rw [integral_indicator_const _ m, Measure.real, nu_O]; simp
  · rw [if_neg hy]
    have h1 : ∃ i, 1 < ‖y i‖ := by
      by_contra c; push Not at c; exact hy ((pi_norm_le_iff_of_nonneg zero_le_one).2 c)
    obtain ⟨i, hi⟩ := h1
    have y0 : y i ≠ 0 := fun e => by rw [e, norm_zero] at hi; linarith
    obtain ⟨z, zn, zψ⟩ := hU.2
    let x0 : MatrixEntryIndex₂ n → Fv K v := Pi.single i (z / y i)
    have hx0 : ‖x0‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases h : j = i
      · subst h
        simp only [x0, Pi.single_eq_same, norm_div]
        exact (div_le_one (by linarith)).2 (zn.trans ((one_lt_norm_iff _).1 hi))
      · simp [x0, Pi.single_eq_of_ne h]
    have dot : x0 ⬝ᵥ y = z := by
      simp only [x0, single_dotProduct]; field_simp
    let f : (MatrixEntryIndex₂ n → Fv K v) → ℂ := fun x => (if ‖x‖ ≤ 1 then (1 : ℂ) else 0) * psi v (x ⬝ᵥ y)
    have sh : ∀ x, f (x + x0) = f x * psi v z := fun x => by
      have : ‖x + x0‖ ≤ 1 ↔ ‖x‖ ≤ 1 := (bO (MatrixEntryIndex₂ n) v).add_mem_cancel_right (show x0 ∈ bO (MatrixEntryIndex₂ n) v from hx0)
      simp only [f, add_dotProduct, dot, AddChar.map_add_eq_mul, this]
      push_cast; ring
    have inv := integral_add_right_eq_self (μ := nu n v) f x0
    simp_rw [sh] at inv
    rw [integral_mul_const] at inv
    have ne : ((psi v z : Circle) : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun c => zψ (Circle.ext (by simpa using c))
    have k : (∫ x, f x ∂nu n v) * (((psi v z : Circle) : ℂ) - 1) = 0 := by rw [mul_sub, inv]; ring
    exact (mul_eq_zero.1 k).resolve_right ne
theorem finiteAdelicFourierTransform_Pt (hΦ : ∀ v ∈ S, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) (hU : ∀ v ∉ S, SymplecticTransfer.Unram v (psi v))
    (y : MatrixEntryIndex₂ n → FiniteAdeles₄ K) : Ff (pf (Pt S Φ)) y = E5.fP S (fun v => E5.localMatrixFourierTransform v (Φ v)) y := by
  rw [RankinSelbergTheory.D.finite_fourier_eq_finprod_local (adm hΦ) (nu n) nu_O y, ← product_localMatrixFactor_eq, pf]
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ S
  · rw [loc_S hv, Pt, if_pos hv]
  · rw [loc_O hv (hU v hv), Pt, if_neg hv]
theorem globPhi : E5.GlobPhi := by
  intro K _ _ n P Q S Φ hΦ hU
  obtain ⟨s, hs⟩ := exists_schwartzMap_eq_aP P Q
  have e : E5.fP S Φ = pf (Pt S Φ) := (funext (product_localMatrixFactor_eq S Φ)).symm
  obtain ⟨c, c0, hc⟩ := exists_FI_aP_eq_mul_prod_hat P Q
  refine ⟨?_, c, c0, fun y => ?_⟩
  · rw [e, ← hs]; exact RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor s (RankinSelbergTheory.D.IsLocalBruhatFamily.finiteSchwartzBruhat_prod₂ (adm hΦ))
  · rw [RankinSelbergTheory.D.fourier_pure_tensor, pureTensor₃, hc, e, finiteAdelicFourierTransform_Pt hΦ hU]; rfl
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)
theorem exists_const_forall_FI_aP_eq (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (P : AutomorphicRepresentationsGL.RP K → PP Unit n)
    (Q : AutomorphicRepresentationsGL.CP K → PP Bool n) y, ArchimedeanFourierTransform₂ (E5.aP P Q) y =
    c * ((∏ w, E1.hat volume (E1.PolynomialGaussian τR (P w)) (y1 y w)) * ∏ w, E1.hat volume (E1.PolynomialGaussian τC (Q w)) (y2 y w)) := by
  obtain ⟨c, c0, h⟩ := int_T (K := K) (n := n)
  refine ⟨c, ofReal_ne_zero.2 c0.ne', fun P Q y => ?_⟩
  let G1 : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ := fun w x => E1.PolynomialGaussian τR (P w) x * E1.ep x ((dk ℝ : ℝ) • y1 y w)
  let G2 : AutomorphicRepresentationsGL.CP K → Mt ℂ n → ℂ := fun w x => E1.PolynomialGaussian τC (Q w) x * E1.ep x ((dk ℂ : ℝ) • y2 y w)
  let F : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ := fun p => (∏ w, G1 w (p.1 w)) * ∏ w, G2 w (p.2 w)
  have e : ∀ x, E5.aP P Q x * Circle.exp (2 * π * trI (x ⬝ᵥ y)) = F (T x) := fun x => by
    have := circleExp_trI_eq_prod_ep_mul_prod_ep (T x) y
    rw [T.symm_apply_apply] at this
    rw [this, aP_eq_AA]
    simp only [F, G1, G2, Finset.prod_mul_distrib, AA]
    ring
  rw [ArchimedeanFourierTransform₂]
  simp_rw [e]
  have s1 : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.CP K => (volume : Measure (Mt ℂ n))) := inferInstance
  rw [h F, mW]
  congr 1
  refine (integral_prod_mul (fun x : AutomorphicRepresentationsGL.RP K → Mt ℝ n => ∏ w, G1 w (x w)) (fun z : AutomorphicRepresentationsGL.CP K → Mt ℂ n => ∏ w, G2 w (z w))).trans ?_
  rw [integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
  rfl
end RankinSelbergTheory.E5
namespace RankinSelbergTheory.E5
open RankinSelbergTheory.GodementJacquetTestFunction₂
open NumberField Filter Topology Set AutomorphicRepresentationsGL SymplecticTransfer
open scoped Classical
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi finiteAdeleAddChar)
open RankinSelbergTheory.D (pf IsLocalBruhatFamily bO lv rd mem_integralBox_iff msf)
theorem globPhi' : GlobPhi' := by
  intro K _ _ n
  obtain ⟨c, c0, hc⟩ := exists_const_forall_FI_aP_eq K n
  refine ⟨c, c0, fun P Q S Φ hΦ hU => ?_⟩
  obtain ⟨s, hs⟩ := exists_schwartzMap_eq_aP P Q
  have e : E5.fP S Φ = pf (Pt S Φ) := (funext (product_localMatrixFactor_eq S Φ)).symm
  refine ⟨?_, fun y => ?_⟩
  · rw [e, ← hs]; exact RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor s (RankinSelbergTheory.D.IsLocalBruhatFamily.finiteSchwartzBruhat_prod₂ (adm hΦ))
  · rw [RankinSelbergTheory.D.fourier_pure_tensor, pureTensor₃, hc, e, finiteAdelicFourierTransform_Pt hΦ hU]; rfl
end RankinSelbergTheory.E5
end
end
section
open Matrix MeasureTheory Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.gj2
open RankinSelbergTheory.GodementJacquetTestFunction₂
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def FractionalMatrixBox (v : Pl K) (n : ℕ) (r : ℤ) : Set (E5.LocalMatrix₄ K v n) := {x | ∀ a b, ‖x a b‖ ≤ qv v ^ r}
def bx (v : Pl K) (r : ℤ) (x : E5.LocalMatrix₄ K v n) : ℂ := if ∀ a b, ‖x a b‖ ≤ qv v ^ r then 1 else 0
theorem fractionalMatrixBox_eq_preimage (v : Pl K) (r : ℤ) : FractionalMatrixBox v n r = (cE v) ⁻¹' {y | ‖y‖ ≤ qv v ^ r} := by
  ext x
  have := pi_norm_le_iff_of_nonneg (x := cE v x) (zpow_pos (residueCard_pos₃ v) r).le
  simp only [FractionalMatrixBox, mem_ofPred_eq, mem_preimage, this]
  exact ⟨fun h i => h i.1 i.2, fun h a b => h (a, b)⟩
theorem isOpen_fractionalMatrixBox (v : Pl K) (r : ℤ) : IsOpen (FractionalMatrixBox v n r) := by
  rw [fractionalMatrixBox_eq_preimage]; exact (vec_ball_open (zpow_pos (residueCard_pos₃ v) r)).preimage (cE v).continuous
theorem isCompact_fractionalMatrixBox (v : Pl K) (r : ℤ) : IsCompact (FractionalMatrixBox v n r) := by
  rw [fractionalMatrixBox_eq_preimage]; exact (cE v).toHomeomorph.isCompact_preimage.2 (vec_ball_compact _)
theorem isLocallyConstant_bx (v : Pl K) (r : ℤ) : IsLocallyConstant (bx (n := n) v r) ∧ HasCompactSupport (bx (n := n) v r) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_fractionalMatrixBox v r) fun x hx => if_neg hx⟩
  by_cases c : x ∈ FractionalMatrixBox v n r
  · filter_upwards [(isOpen_fractionalMatrixBox v r).mem_nhds c] with z hz
    rw [bx, bx, if_pos (show ∀ a b, ‖z a b‖ ≤ qv v ^ r from hz), if_pos (show ∀ a b, ‖x a b‖ ≤ qv v ^ r from c)]
  · filter_upwards [(isCompact_fractionalMatrixBox v r).isClosed.isOpen_compl.mem_nhds c] with z hz
    rw [bx, bx, if_neg (show ¬∀ a b, ‖z a b‖ ≤ qv v ^ r from hz), if_neg (show ¬∀ a b, ‖x a b‖ ≤ qv v ^ r from c)]
theorem nu_eq (v : Pl K) : nu n v = Measure.pi fun _ : MatrixEntryIndex₂ n => localFieldHaar v := by
  have h : Measure.pi (fun _ : MatrixEntryIndex₂ n => localFieldHaar v) {x | ‖x‖ ≤ 1} = 1 := by
    simpa [vec_ball_eq] using pi_box (v := v) (fun _ : MatrixEntryIndex₂ n => 0)
  exact addHaar_unique _ _ ((nu_O v).trans h.symm) (by simp [h]) (by simp [h])
theorem volume_fractionalMatrixBox (v : Pl K) (r : ℤ) : E5.localMatrixHaarMeasure v n (FractionalMatrixBox v n r) = ENNReal.ofReal (qv v ^ (r * n * n)) := by
  have m : MeasurableSet {y : MatrixEntryIndex₂ n → Fv K v | ‖y‖ ≤ qv v ^ r} := (vec_ball_compact _).isClosed.measurableSet
  have h : nu n v {y | ‖y‖ ≤ qv v ^ r} = ENNReal.ofReal (qv v ^ (r * n * n)) := by
    rw [nu_eq, vec_ball_eq (zpow_pos (residueCard_pos₃ v) r).le, pi_box (fun _ : MatrixEntryIndex₂ n => r)]
    congr 2
    simp [Finset.sum_const, Fintype.card_prod]
    ring
  have ms : Measurable (cE (n := n) v : E5.LocalMatrix₄ K v n → (MatrixEntryIndex₂ n → Fv K v)) := (cE v).continuous.measurable
  rw [nu, Measure.map_apply ms m] at h
  rw [fractionalMatrixBox_eq_preimage, h]
theorem fourier_matrixBoxIndicator_zero (v : Pl K) (r : ℤ) : E5.localMatrixFourierTransform v (bx (n := n) v r) 0 = (qv v : ℂ) ^ (r * n * n) := by
  have e : (fun x : E5.LocalMatrix₄ K v n => bx v r x * (psi v (∑ a, ∑ b, x a b * (0 : E5.LocalMatrix₄ K v n) a b) : ℂ)) =
      (FractionalMatrixBox v n r).indicator fun _ => (1 : ℂ) := by
    ext x
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, bx, indicator, FractionalMatrixBox, mem_ofPred_eq]
    congr
  have hm : MeasurableSet (FractionalMatrixBox v n r) := (isOpen_fractionalMatrixBox v r).measurableSet
  rw [E5.localMatrixFourierTransform, e, integral_indicator_const _ hm, Measure.real, volume_fractionalMatrixBox, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le]
  simp
theorem psi_sum_one (v : Pl K) {x y : E5.LocalMatrix₄ K v n} (h : ∀ a b, ‖x a b * y a b‖ ≤ qv v ^ E5.additiveConductorExponent v) :
    psi v (∑ a, ∑ b, x a b * y a b) = 1 := by
  have st : ∀ a b : Fv K v, psi v a = 1 → psi v b = 1 → psi v (a + b) = 1 := fun a b ha hb => by
    rw [AddChar.map_add_eq_mul, ha, hb, one_mul]
  exact Finset.sum_induction _ (fun z => psi v z = 1) st (AddChar.map_zero_eq_one _) fun a _ =>
    Finset.sum_induction _ (fun z => psi v z = 1) st (AddChar.map_zero_eq_one _) fun b _ => (RankinSelbergTheory.LocalMatrixFourier.psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).1 _ (h a b)
theorem fourier_matrixBoxIndicator_apply (v : Pl K) (y : E5.LocalMatrix₄ K v n) : E5.localMatrixFourierTransform v (bx (n := n) v 0) y = bx v (E5.additiveConductorExponent v) y := by
  by_cases h : ∀ a b, ‖y a b‖ ≤ qv v ^ E5.additiveConductorExponent v
  · have e : (fun x : E5.LocalMatrix₄ K v n => bx v 0 x * (psi v (∑ a, ∑ b, x a b * y a b) : ℂ)) = bx v 0 := by
      ext x
      by_cases hx : ∀ a b, ‖x a b‖ ≤ qv v ^ (0 : ℤ)
      · rw [psi_sum_one v fun a b => ?_]
        · simp
        · rw [norm_mul]
          have := hx a b
          rw [zpow_zero] at this
          exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (h a b)
      · rw [bx, if_neg hx, zero_mul]
    have hz := fourier_matrixBoxIndicator_zero (n := n) v 0
    have e0 : (fun x : E5.LocalMatrix₄ K v n => bx v 0 x * (psi v (∑ a, ∑ b, x a b * (0 : E5.LocalMatrix₄ K v n) a b) : ℂ)) = bx v 0 := by
      ext x; simp
    rw [E5.localMatrixFourierTransform, e0] at hz
    rw [E5.localMatrixFourierTransform, e, hz, bx, if_pos h]; simp
  · rw [bx, if_neg h]
    push Not at h
    obtain ⟨a, b, hab⟩ := h
    have ex : ∃ t : Fv K v, ‖t‖ ≤ qv v ^ (-(0 : ℤ)) ∧ psi v (t * y a b) ≠ 1 := by
      by_contra! c
      exact absurd (RankinSelbergTheory.LocalMatrixFourier.up_le (y a b) 0 c) (by simpa using hab)
    obtain ⟨t, ht, hψ⟩ := ex
    simp only [neg_zero, zpow_zero] at ht
    let x0 : E5.LocalMatrix₄ K v n := fun a' b' => if a' = a ∧ b' = b then t else 0
    have hx0 : ∀ a' b', ‖x0 a' b'‖ ≤ 1 := fun a' b' => by
      simp only [x0]; split_ifs <;> simp [ht]
    have dot : ∑ a', ∑ b', x0 a' b' * y a' b' = t * y a b := by
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [x0]
      · intro b' _ hb; simp [x0, hb]
      · simp
      · intro a' _ ha; simp [x0, ha]
      · simp
    let f : E5.LocalMatrix₄ K v n → ℂ := fun x => bx v 0 x * (psi v (∑ a, ∑ b, x a b * y a b) : ℂ)
    have sh : ∀ x, f (x + x0) = f x * psi v (t * y a b) := fun x => by
      have mem : (∀ a b, ‖(x + x0) a b‖ ≤ qv v ^ (0 : ℤ)) ↔ ∀ a b, ‖x a b‖ ≤ qv v ^ (0 : ℤ) := by
        simp only [zpow_zero]
        refine forall₂_congr fun a' b' => ⟨fun k => ?_, fun k => norm_add_le_of_le_local k (hx0 a' b')⟩
        have := norm_sub_le_of_le_local k (hx0 a' b')
        simpa using this
      have : ∑ a, ∑ b, (x + x0) a b * y a b = ∑ a, ∑ b, x a b * y a b + t * y a b := by
        rw [← dot, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b' _ => by simp [add_mul]
      simp only [f, bx, this, mem, AddChar.map_add_eq_mul]
      push_cast; ring
    have inv := integral_add_right_eq_self (μ := E5.localMatrixHaarMeasure v n) f x0
    simp_rw [sh] at inv
    rw [integral_mul_const] at inv
    have ne : ((psi v (t * y a b) : Circle) : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun c => hψ (Circle.ext (by simpa using c))
    have k : (∫ x, f x ∂E5.localMatrixHaarMeasure v n) * (((psi v (t * y a b) : Circle) : ℂ) - 1) = 0 := by rw [mul_sub, inv]; ring
    exact (mul_eq_zero.1 k).resolve_right ne
end RankinSelbergTheory.gj2
end
end
section
open Matrix MeasureTheory Complex
open scoped Real NNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.gj2
open RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section gauss
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜]
theorem integral_gs_pi_eq_pow (lam : Measure 𝕜) [SigmaFinite lam] (δ : ℝ) :
    ∫ x, gs δ x ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => lam) =
      (∫ t, cexp (-δ * (‖t‖ : ℂ) ^ 2) ∂lam) ^ (n * n) := by
  simp only [gs_eq_prod_exp, Fintype.prod_prod_type]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (r : Fin n → 𝕜) => ∏ b, cexp (-δ * (‖r b‖ : ℂ) ^ 2))]
  simp only [integral_fintype_prod_eq_prod (fun (_ : Fin n) (t : 𝕜) => cexp (-δ * (‖t‖ : ℂ) ^ 2))]
  simp [Finset.prod_const, pow_mul]
theorem gs_smul_eq_gs_sq_mul (δ k : ℝ) (x : Mt 𝕜 n) : gs δ (k • x) = gs (k ^ 2 * δ) x := by
  have : qq (k • x) = k ^ 2 * qq x := by
    simp [qq, norm_smul, mul_pow, Finset.mul_sum]
  rw [gs, gs, this]; push_cast; ring_nf
theorem gs_comp_rev (δ : ℝ) (x : Mt 𝕜 n) : gs δ (fun a b => x a.rev b.rev) = gs δ x := by
  have : qq (fun a b => x a.rev b.rev) = qq x :=
    Equiv.sum_comp (Equiv.prodCongr Fin.revPerm Fin.revPerm) (fun p : Pos n => ‖x p.1 p.2‖ ^ 2)
  rw [gs, gs, this]
end gauss
theorem gsR : ∫ x : Mt ℝ n, gs π x = 1 := by
  have e : (volume : Measure (Mt ℝ n)) = Measure.pi fun _ => Measure.pi fun _ => volume := rfl
  rw [e, integral_gs_pi_eq_pow]
  have : ∫ t : ℝ, cexp (-(π : ℝ) * (‖t‖ : ℂ) ^ 2) = 1 := by
    have := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    simpa [Complex.ofReal_ne_zero, Real.pi_ne_zero] using this
  rw [this, one_pow]
theorem gsC : ∫ x : Mt ℂ n, gs (4 * π) x = (4⁻¹ : ℂ) ^ (n * n) := by
  have e : (volume : Measure (Mt ℂ n)) = Measure.pi fun _ => Measure.pi fun _ => volume := rfl
  rw [e, integral_gs_pi_eq_pow]
  have : ∫ t : ℂ, cexp (-((4 * π : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) = 4⁻¹ := by
    have := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := ℂ) (b := ((4 * π : ℝ) : ℂ)) (by simpa using Real.pi_pos)
    rw [this, Complex.finrank_real_complex]
    have p : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    norm_num
    field_simp
  rw [this]
theorem fourier_real_matrix_one_eq_gaussian (y : Mt ℝ n) : E1.hat volume (E1.PolynomialGaussian τR (1 : PP Unit n)) y = gs π ((dk ℝ : ℝ) • y) := by
  have := (E1.integral_gs_mul_ep (volume : Measure (Mt ℝ n)) ((dk ℝ : ℝ) • y)).1
  rw [gsR, one_mul] at this
  simpa [E1.hat, E1.PolynomialGaussian] using this
theorem fourier_complex_matrix_one_eq_integral_mul_gaussian (y : Mt ℂ n) : E1.hat volume (E1.PolynomialGaussian τC (1 : PP Bool n)) y =
    (∫ x : Mt ℂ n, gs π x) * gs π ((dk ℂ : ℝ) • y) := by
  have := (E1.integral_gs_mul_ep (volume : Measure (Mt ℂ n)) ((dk ℂ : ℝ) • y)).1
  simpa [E1.hat, E1.PolynomialGaussian] using this
theorem integral_gaussian_complex_matrix : ∫ x : Mt ℂ n, gs π x = 1 := by
  have e : (volume : Measure (Mt ℂ n)) = Measure.pi fun _ => Measure.pi fun _ => volume := rfl
  rw [e, integral_gs_pi_eq_pow]
  have : ∫ t : ℂ, cexp (-(π : ℝ) * (‖t‖ : ℂ) ^ 2) = 1 := by
    have := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := ℂ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    rw [Complex.finrank_real_complex] at this
    have p : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simpa [p] using this
  rw [this, one_pow]
theorem int_prod (G1 : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ) (G2 : CP K → Mt ℂ n → ℂ) :
    ∫ p, (∏ w, G1 w (p.1 w)) * ∏ w, G2 w (p.2 w) ∂mW K n = (∏ w, ∫ x, G1 w x) * ∏ w, ∫ x, G2 w x := by
  have s1 : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : CP K => (volume : Measure (Mt ℂ n))) := inferInstance
  rw [mW]
  refine (integral_prod_mul (fun x : AutomorphicRepresentationsGL.RP K → Mt ℝ n => ∏ w, G1 w (x w)) (fun z : CP K → Mt ℂ n => ∏ w, G2 w (z w))).trans ?_
  rw [integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
theorem FI_aP_eq_const_mul_prod_hat {c : ℝ} (h : ∀ f : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ, ∫ x, f (T x) ∂μI K (Fin n × Fin n) = c * ∫ p, f p ∂mW K n)
    (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (y) : ArchimedeanFourierTransform₂ (E5.aP P Q) y =
    c * ((∏ w, E1.hat volume (E1.PolynomialGaussian τR (P w)) (y1 y w)) * ∏ w, E1.hat volume (E1.PolynomialGaussian τC (Q w)) (y2 y w)) := by
  let G1 : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ := fun w x => E1.PolynomialGaussian τR (P w) x * E1.ep x ((dk ℝ : ℝ) • y1 y w)
  let G2 : CP K → Mt ℂ n → ℂ := fun w x => E1.PolynomialGaussian τC (Q w) x * E1.ep x ((dk ℂ : ℝ) • y2 y w)
  let F : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ := fun p => (∏ w, G1 w (p.1 w)) * ∏ w, G2 w (p.2 w)
  have e : ∀ x, E5.aP P Q x * Circle.exp (2 * π * trI (x ⬝ᵥ y)) = F (T x) := fun x => by
    have := circleExp_trI_eq_prod_ep_mul_prod_ep (T x) y
    rw [T.symm_apply_apply] at this
    rw [this, aP_eq_AA]
    simp only [F, G1, G2, Finset.prod_mul_distrib, AA]
    ring
  rw [ArchimedeanFourierTransform₂]
  simp_rw [e]
  rw [h F, int_prod G1 G2]
  rfl
theorem FI_FI_aP_one_zero {c : ℝ} (h : ∀ f : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ, ∫ x, f (T x) ∂μI K (Fin n × Fin n) = c * ∫ p, f p ∂mW K n) :
    ArchimedeanFourierTransform₂ (ArchimedeanFourierTransform₂ (E5.aP (fun _ => 1) (fun _ => 1))) (0 : ArchimedeanRowVector K (Fin n × Fin n)) =
      c * c * (4⁻¹ : ℂ) ^ (n * n * Fintype.card (CP K)) := by
  let G1 : AutomorphicRepresentationsGL.RP K → Mt ℝ n → ℂ := fun w x => gs π x
  let G2 : CP K → Mt ℂ n → ℂ := fun w x => gs (4 * π) x
  let F : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ := fun p => (∏ w, G1 w (p.1 w)) * ∏ w, G2 w (p.2 w)
  have d1 : (dk ℝ : ℝ) = 1 := by simp [dk]
  have d2 : (dk ℂ : ℝ) = 2 := by simp [dk, Complex.finrank_real_complex]
  have e : ∀ y : ArchimedeanRowVector K (Fin n × Fin n), ArchimedeanFourierTransform₂ (E5.aP (fun _ => 1) (fun _ => 1)) y = c * F (T y) := fun y => by
    rw [FI_aP_eq_const_mul_prod_hat h]
    congr 2
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [fourier_real_matrix_one_eq_gaussian, d1, one_smul]
      exact gs_comp_rev π ((T y).1 w)
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [fourier_complex_matrix_one_eq_integral_mul_gaussian, integral_gaussian_complex_matrix, one_mul, d2, gs_smul_eq_gs_sq_mul]
      have : (2 : ℝ) ^ 2 * π = 4 * π := by norm_num
      rw [this]
      exact gs_comp_rev (4 * π) ((T y).2 w)
  rw [ArchimedeanFourierTransform₂]
  simp only [dotProduct_zero, e]
  have t0 : trI (0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) = 0 := by simp [trI]
  simp only [t0, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one]
  rw [integral_const_mul, h F, int_prod G1 G2]
  simp only [G1, G2, gsR, gsC, Finset.prod_const_one, Finset.prod_const, Finset.card_univ, one_mul, pow_mul]
  ring
end RankinSelbergTheory.gj2
end
end
