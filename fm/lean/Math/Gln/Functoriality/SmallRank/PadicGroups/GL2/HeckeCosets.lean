import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Main
section
open Matrix
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (IntegralGLSubgroup qv unif IsIntegralMatrix₃ mem_integralGL_iff_norm_det norm_unif exists_reps residueCard_pos₃ one_lt_residueCard₇)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoLocalTorus
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem mat_one {A : Type} [Field A] (π b p q r s : A) (h : π ≠ 0) : !![π⁻¹, -(π⁻¹ * b); 0, 1] * (!![p, q; r, s] * !![π, 0; 0, 1]) =
    !![p - b * r, π⁻¹ * (q - b * s); r * π, s] := by
  simp only [mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
theorem mat_two {A : Type} [Field A] (π p q r s : A) (h : π ≠ 0) : !![1, 0; 0, π⁻¹] * (!![p, q; r, s] * !![π, 0; 0, 1]) =
    !![p * π, q; r, π⁻¹ * s] := by
  simp only [mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
theorem mat_three {A : Type} [Field A] (π b c : A) : (!![π⁻¹, -(π⁻¹ * b); 0, 1] * !![π, c; 0, 1]) 0 1 = π⁻¹ * (c - b) := by
  simp [mul_fin_two]; ring
theorem mat_four {A : Type} [Field A] (π b : A) : (!![1, 0; 0, π⁻¹] * !![π, b; 0, 1]) 1 1 = π⁻¹ := by
  simp [mul_fin_two]
abbrev piV : Fv F v := (unif v).val
theorem uniformiser_ne_zero₂ : piV v ≠ 0 := (unif v).ne_zero
theorem norm_uniformiser₂ : ‖piV v‖ = (qv v)⁻¹ := norm_unif v
theorem norm_uniformiser_inv : ‖(piV v)⁻¹‖ = qv v := by rw [norm_inv, norm_uniformiser₂, inv_inv]
def nUp (b : Fv F v) : GLv (Fin 2) v := ⟨!![1, b; 0, 1], !![1, -b; 0, 1], by simp [one_fin_two, mul_fin_two], by simp [one_fin_two, mul_fin_two]⟩
def heckeCosetRep (b : Fv F v) : GLv (Fin 2) v := ⟨!![piV v, b; 0, 1], !![(piV v)⁻¹, -((piV v)⁻¹ * b); 0, 1],
  by simp [one_fin_two, mul_fin_two, uniformiser_ne_zero₂], by simp [one_fin_two, mul_fin_two, uniformiser_ne_zero₂]⟩
def dLow : GLv (Fin 2) v := ⟨!![1, 0; 0, piV v], !![1, 0; 0, (piV v)⁻¹],
  by simp [one_fin_two, mul_fin_two, uniformiser_ne_zero₂], by simp [one_fin_two, mul_fin_two, uniformiser_ne_zero₂]⟩
def weylSwap : GLv (Fin 2) v := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two, mul_fin_two], by simp [one_fin_two, mul_fin_two]⟩
theorem heckeElement_val : (UnitaryTraceFormula.tk v 2 1).val = !![piV v, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg]
theorem int2 {a b c d : Fv F v} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) : IsIntegralMatrix₃ v !![a, b; c, d] := fun i j => by
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
theorem nUp_mem {b : Fv F v} (h : ‖b‖ ≤ 1) : nUp v b ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨int2 v (by simp) h (by simp) (by simp), by simp [nUp, det_fin_two_of]⟩
theorem weylSwap_mem_integralGL : weylSwap v ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨int2 v (by simp) (by simp) (by simp) (by simp), by simp [weylSwap, det_fin_two_of]⟩
theorem heckeCosetRep_eq (b : Fv F v) : heckeCosetRep v b = nUp v b * UnitaryTraceFormula.tk v 2 1 := Units.ext (by
  rw [Units.val_mul, heckeElement_val]; simp [heckeCosetRep, nUp, mul_fin_two])
theorem dLow_eq : dLow v * weylSwap v = weylSwap v * UnitaryTraceFormula.tk v 2 1 := Units.ext (by
  rw [Units.val_mul, Units.val_mul, heckeElement_val]; simp [dLow, weylSwap, mul_fin_two])
theorem kEntry {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (i j) : ‖k.val i j‖ ≤ 1 := (mem_integralGL_iff_norm_det.1 hk).1 i j
theorem kDet {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : ‖k.val.det‖ = 1 := (mem_integralGL_iff_norm_det.1 hk).2
theorem q_ge : 1 ≤ (qv v)⁻¹⁻¹ := by rw [inv_inv]; exact (one_lt_residueCard₇ v).le
theorem inv_le_one' {x : Fv F v} (h : ‖x‖ ≤ (qv v)⁻¹) : ‖(piV v)⁻¹ * x‖ ≤ 1 := by
  rw [norm_mul, norm_uniformiser_inv]
  calc qv v * ‖x‖ ≤ qv v * (qv v)⁻¹ := by gcongr; exact (residueCard_pos₃ v).le
    _ = 1 := mul_inv_cancel₀ (residueCard_pos₃ v).ne'
theorem det_tk_eq_piV : (UnitaryTraceFormula.tk v 2 1).val.det = piV v := by rw [heckeElement_val]; simp [det_fin_two_of]
theorem rep_det (b : Fv F v) : ((heckeCosetRep v b)⁻¹).val.det = (piV v)⁻¹ := by
  show det !![(piV v)⁻¹, -((piV v)⁻¹ * b); 0, 1] = _
  simp [det_fin_two_of]
theorem low_det : ((dLow v)⁻¹).val.det = (piV v)⁻¹ := by
  show det !![1, 0; 0, (piV v)⁻¹] = _
  simp [det_fin_two_of]
theorem pi_le : ‖piV v‖ ≤ 1 := by rw [norm_uniformiser₂]; exact inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le
theorem step_one {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) {b : Fv F v} (hb : ‖b‖ ≤ 1)
    (h : ‖k.val 0 1 - b * k.val 1 1‖ ≤ (qv v)⁻¹) : (heckeCosetRep v b)⁻¹ * (k * UnitaryTraceFormula.tk v 2 1) ∈ IntegralGLSubgroup v (Fin 2) := by
  have hp := uniformiser_ne_zero₂ v
  have e : ((heckeCosetRep v b)⁻¹ * (k * UnitaryTraceFormula.tk v 2 1)).val = !![k.val 0 0 - b * k.val 1 0, (piV v)⁻¹ * (k.val 0 1 - b * k.val 1 1);
      k.val 1 0 * piV v, k.val 1 1] := by
    rw [Units.val_mul, Units.val_mul, heckeElement_val]
    show !![(piV v)⁻¹, -((piV v)⁻¹ * b); 0, 1] * _ = _
    conv_lhs => rw [eta_fin_two k.val]
    exact mat_one _ _ _ _ _ _ hp
  have d : ‖((heckeCosetRep v b)⁻¹ * (k * UnitaryTraceFormula.tk v 2 1)).val.det‖ = 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, rep_det, det_tk_eq_piV, norm_mul, norm_mul, kDet v hk, one_mul,
      ← norm_mul, inv_mul_cancel₀ hp, norm_one]
  refine mem_integralGL_iff_norm_det.2 ⟨?_, d⟩
  rw [e]
  refine int2 v ?_ (inv_le_one' v h) ?_ (kEntry v hk _ _)
  · rw [sub_eq_add_neg]
    refine SymplecticTransfer.norm_add_le_of_le_local (kEntry v hk _ _) ?_
    rw [norm_neg, norm_mul]; exact mul_le_one₀ hb (norm_nonneg _) (kEntry v hk _ _)
  · rw [norm_mul]; exact mul_le_one₀ (kEntry v hk _ _) (norm_nonneg _) (pi_le v)
theorem step_two {k : GLv (Fin 2) v} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (h : ‖k.val 1 1‖ ≤ (qv v)⁻¹) :
    (dLow v)⁻¹ * (k * UnitaryTraceFormula.tk v 2 1) ∈ IntegralGLSubgroup v (Fin 2) := by
  have hp := uniformiser_ne_zero₂ v
  have e : ((dLow v)⁻¹ * (k * UnitaryTraceFormula.tk v 2 1)).val = !![k.val 0 0 * piV v, k.val 0 1; k.val 1 0, (piV v)⁻¹ * k.val 1 1] := by
    rw [Units.val_mul, Units.val_mul, heckeElement_val]
    show !![1, 0; 0, (piV v)⁻¹] * _ = _
    conv_lhs => rw [eta_fin_two k.val]
    exact mat_two _ _ _ _ _ hp
  have d : ‖((dLow v)⁻¹ * (k * UnitaryTraceFormula.tk v 2 1)).val.det‖ = 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, low_det, det_tk_eq_piV, norm_mul, norm_mul, kDet v hk, one_mul,
      ← norm_mul, inv_mul_cancel₀ hp, norm_one]
  refine mem_integralGL_iff_norm_det.2 ⟨?_, d⟩
  rw [e]
  refine int2 v ?_ (kEntry v hk _ _) (kEntry v hk _ _) (inv_le_one' v h)
  rw [norm_mul]; exact mul_le_one₀ (kEntry v hk _ _) (norm_nonneg _) (pi_le v)
theorem rep_inj {b c : Fv F v} (h : (heckeCosetRep v b)⁻¹ * heckeCosetRep v c ∈ IntegralGLSubgroup v (Fin 2)) : ‖b - c‖ < 1 := by
  have hp := uniformiser_ne_zero₂ v
  have e : ((heckeCosetRep v b)⁻¹ * heckeCosetRep v c).val 0 1 = (piV v)⁻¹ * (c - b) := by
    rw [Units.val_mul]
    exact mat_three _ _ _
  have h1 := kEntry v h 0 1
  rw [e, norm_mul, norm_uniformiser_inv] at h1
  have q1 := one_lt_residueCard₇ v
  rw [norm_sub_rev]
  by_contra hc
  have hc' := not_lt.1 hc
  nlinarith
theorem rep_low (b : Fv F v) : (dLow v)⁻¹ * heckeCosetRep v b ∉ IntegralGLSubgroup v (Fin 2) := fun h => by
  have e : ((dLow v)⁻¹ * heckeCosetRep v b).val 1 1 = (piV v)⁻¹ := by
    rw [Units.val_mul]
    exact mat_four _ _
  have h1 := kEntry v h 1 1
  rw [e, norm_uniformiser_inv] at h1
  exact absurd h1 (not_le.2 (one_lt_residueCard₇ v))
theorem orb_eq {R : Finset (Fv F v)} (h1 : ∀ r ∈ R, ‖r‖ ≤ 1) (h3 : ∀ x : Fv F v, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1) :
    MulAction.orbit (IntegralGLSubgroup v (Fin 2)) ((UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2)) =
      ((R.image fun b => ((heckeCosetRep v b : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2))) ∪ {((dLow v : GLv (Fin 2) v) : _ ⧸ IntegralGLSubgroup v (Fin 2))} : Finset _) := by
  ext y
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have ey : (⟨k, hk⟩ : IntegralGLSubgroup v (Fin 2)) • ((UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2)) =
      ((k * UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2)) := rfl
    show (fun y => (∃ x ∈ R, ((heckeCosetRep v x : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2)) = y) ∨ y = _) _
    beta_reduce
    rw [ey]
    by_cases hs : ‖k.val 1 1‖ < 1
    · exact Or.inr (QuotientGroup.eq.2 (by
        have := step_two v hk ((SymplecticTransfer.norm_lt_one_iff _).1 hs)
        simpa only [_root_.mul_inv_rev, inv_inv] using inv_mem this))
    · have hs1 : ‖k.val 1 1‖ = 1 := le_antisymm (kEntry v hk _ _) (not_lt.1 hs)
      have s0 : k.val 1 1 ≠ 0 := fun e => by simp [e] at hs1
      obtain ⟨r, hr, hrl⟩ := h3 (k.val 0 1 / k.val 1 1) (by rw [norm_div, hs1, div_one]; exact kEntry v hk _ _)
      have e1 : k.val 0 1 - r * k.val 1 1 = (k.val 0 1 / k.val 1 1 - r) * k.val 1 1 := by field_simp
      have e2 : ‖k.val 0 1 - r * k.val 1 1‖ < 1 := by rw [e1, norm_mul, hs1, mul_one]; exact hrl
      exact Or.inl ⟨r, hr, (QuotientGroup.eq.2 (step_one v hk (h1 r hr) ((SymplecticTransfer.norm_lt_one_iff _).1 e2)))⟩
  · rintro (⟨b, hb, rfl⟩ | rfl)
    · exact ⟨⟨nUp v b, nUp_mem v (h1 b hb)⟩, by rw [heckeCosetRep_eq]; rfl⟩
    · refine ⟨⟨weylSwap v, weylSwap_mem_integralGL v⟩, ?_⟩
      show ((weylSwap v * UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : _ ⧸ IntegralGLSubgroup v (Fin 2)) = _
      rw [← dLow_eq]
      exact QuotientGroup.mk_mul_of_mem _ (weylSwap_mem_integralGL v)
theorem sum_orb : ∃ R : Finset (Fv F v), (R.card : ℝ) = qv v ∧ (∀ r ∈ R, ‖r‖ ≤ 1) ∧ ∀ Ψ : GLv (Fin 2) v → ℂ,
    (∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 2), Ψ (g * k) = Ψ g) →
    ∑ᶠ h ∈ MulAction.orbit (IntegralGLSubgroup v (Fin 2)) ((UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v) : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2)), Ψ (Quotient.out h) =
      ∑ b ∈ R, Ψ (heckeCosetRep v b) + Ψ (dLow v) := by
  obtain ⟨R, c, h1, h2, h3⟩ := exists_reps v
  refine ⟨R, c, h1, fun Ψ hΨ => ?_⟩
  have out : ∀ g : GLv (Fin 2) v, Ψ (Quotient.out ((g : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2)))) = Ψ g := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (IntegralGLSubgroup v (Fin 2)) g
    rw [show Quotient.out ((g : GLv (Fin 2) v ⧸ IntegralGLSubgroup v (Fin 2))) = g * k from hk]
    exact hΨ g k k.2
  rw [orb_eq v h1 h3, finsum_mem_coe_finset, Finset.sum_union, Finset.sum_singleton, Finset.sum_image, out]
  · simp only [out]
  · intro b hb c hc e
    exact h2 b hb c hc (rep_inj v (QuotientGroup.eq.1 e))
  · refine Finset.disjoint_singleton_right.2 fun hm => ?_
    obtain ⟨b, -, e⟩ := Finset.mem_image.1 hm
    exact rep_low v b (QuotientGroup.eq.1 e.symm)
theorem mat_five {A : Type} [Field A] (π b : A) : !![π, 0; 0, 1] * !![1, b; 0, 1] = !![1, π * b; 0, 1] * !![π, 0; 0, 1] := by
  simp [mul_fin_two]
theorem t_nUp (b : Fv F v) : UnitaryTraceFormula.tk v 2 1 * nUp v b = nUp v (piV v * b) * UnitaryTraceFormula.tk v 2 1 := Units.ext (by
  rw [Units.val_mul, Units.val_mul, heckeElement_val]; exact mat_five _ _)
theorem conj_t (b : Fv F v) (m : ℤ) : ∃ c, (UnitaryTraceFormula.tk v 2 1) ^ m * nUp v b * ((UnitaryTraceFormula.tk v 2 1) ^ m)⁻¹ = nUp v c := by
  have hp := uniformiser_ne_zero₂ v
  induction m using Int.induction_on with
  | zero => exact ⟨b, by simp⟩
  | succ i ih =>
    obtain ⟨c, e⟩ := ih
    refine ⟨piV v * c, ?_⟩
    have e1 : (UnitaryTraceFormula.tk v 2 1) ^ ((i : ℤ) + 1) = UnitaryTraceFormula.tk v 2 1 * (UnitaryTraceFormula.tk v 2 1) ^ (i : ℤ) := by
      rw [add_comm, _root_.zpow_add, zpow_one]
    rw [e1, _root_.mul_inv_rev]
    calc _ = UnitaryTraceFormula.tk v 2 1 * ((UnitaryTraceFormula.tk v 2 1) ^ (i : ℤ) * nUp v b * ((UnitaryTraceFormula.tk v 2 1) ^ (i : ℤ))⁻¹) * (UnitaryTraceFormula.tk v 2 1)⁻¹ := by group
      _ = _ := by rw [e, t_nUp, mul_inv_cancel_right]
  | pred i ih =>
    obtain ⟨c, e⟩ := ih
    refine ⟨(piV v)⁻¹ * c, ?_⟩
    have e1 : (UnitaryTraceFormula.tk v 2 1) ^ (-(i : ℤ) - 1) = (UnitaryTraceFormula.tk v 2 1)⁻¹ * (UnitaryTraceFormula.tk v 2 1) ^ (-(i : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg_one]
    rw [e1, _root_.mul_inv_rev, inv_inv]
    have e2 : (UnitaryTraceFormula.tk v 2 1)⁻¹ * nUp v c * UnitaryTraceFormula.tk v 2 1 = nUp v ((piV v)⁻¹ * c) := by
      have := t_nUp v ((piV v)⁻¹ * c)
      rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul] at this
      rw [mul_assoc, ← this, inv_mul_cancel_left]
    calc _ = (UnitaryTraceFormula.tk v 2 1)⁻¹ * ((UnitaryTraceFormula.tk v 2 1) ^ (-(i : ℤ)) * nUp v b * ((UnitaryTraceFormula.tk v 2 1) ^ (-(i : ℤ)))⁻¹) * UnitaryTraceFormula.tk v 2 1 := by group
      _ = _ := by rw [e, e2]
def dgHom (A : Type) [CommRing A] : (Fin 2 → Aˣ) →* GL (Fin 2) A where
  toFun := SymplecticTransfer.dg
  map_one' := Units.ext (by simp [SymplecticTransfer.dg])
  map_mul' a b := Units.ext (by simp [SymplecticTransfer.dg])
theorem dgHom_apply {A : Type} [CommRing A] (a : Fin 2 → Aˣ) : dgHom A a = SymplecticTransfer.dg a := rfl
def zCen : GLv (Fin 2) v := dgHom _ fun _ => unif v
theorem mat_six {A : Type} [CommRing A] (c : A) (M : Matrix (Fin 2) (Fin 2) A) :
    diagonal (fun _ => c) * M = M * diagonal (fun _ => c) := by
  ext i j; simp [mul_comm]
theorem zCen_comm (g : GLv (Fin 2) v) : zCen v * g = g * zCen v := Units.ext (by
  rw [Units.val_mul, Units.val_mul]; exact mat_six _ _)
theorem heckeElement_eq_diagonalHom : UnitaryTraceFormula.tk v 2 1 = dgHom _ ![unif v, 1] := Units.ext (by
  rw [heckeElement_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgHom, SymplecticTransfer.dg])
theorem mat_seven {A : Type} [Field A] (π : A) : !![1, 0; 0, π] * !![π, 0; 0, 1] = diagonal (fun _ => π) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_fin_two]
theorem dLow_t : dLow v * UnitaryTraceFormula.tk v 2 1 = zCen v := Units.ext (by
  rw [Units.val_mul, heckeElement_val]; exact mat_seven _)
theorem mat_eight {A : Type} [Field A] (a b d : A) (h : d ≠ 0) : !![1, b / d; 0, 1] * diagonal ![a, d] = !![a, b; 0, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_fin_two, h]
theorem diagonalHom_two_val {A : Type} [CommRing A] (a d : Aˣ) : (dgHom A ![a, d]).val = diagonal ![a.val, d.val] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dgHom, SymplecticTransfer.dg]
theorem iwasawa_decomposition_gl_two (y : GLv (Fin 2) v) : ∃ (c : Fv F v) (i j : ℤ), ∃ κ ∈ IntegralGLSubgroup v (Fin 2),
    y = nUp v c * (UnitaryTraceFormula.tk v 2 1) ^ i * (zCen v) ^ j * κ := by
  obtain ⟨k, hk, hu⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_integralGL_mul_upperTriangular y
  obtain ⟨M, hM⟩ : ∃ M, M = y * k := ⟨_, rfl⟩
  rw [← hM] at hu
  have m10 : M.val 1 0 = 0 := hu (show (0 : Fin 2) < 1 by decide)
  have hd : M.val 0 0 * M.val 1 1 ≠ 0 := by
    have := M.det_ne_zero
    rwa [det_fin_two, m10, mul_zero, sub_zero] at this
  obtain ⟨ua, hua⟩ : ∃ a : (Fv F v)ˣ, a.val = M.val 0 0 := ⟨Units.mk0 _ (left_ne_zero_of_mul hd), rfl⟩
  obtain ⟨ud, hud⟩ : ∃ a : (Fv F v)ˣ, a.val = M.val 1 1 := ⟨Units.mk0 _ (right_ne_zero_of_mul hd), rfl⟩
  obtain ⟨i, ε, h1, ea⟩ := SymplecticTransfer.exists_unif_zpow ua
  obtain ⟨j, η, h2, ed⟩ := SymplecticTransfer.exists_unif_zpow ud
  have eD : (![ua, ud] : Fin 2 → (Fv F v)ˣ) = ![unif v, 1] ^ (i - j) * (fun _ => unif v) ^ j * ![ε, η] := by
    funext a; fin_cases a
    · show ua = unif v ^ (i - j) * unif v ^ j * ε
      rw [ea, ← _root_.zpow_add]; simp
    · show ud = (1 : (Fv F v)ˣ) ^ (i - j) * unif v ^ j * η
      rw [ed]; simp
  obtain ⟨c, eM⟩ : ∃ c, M = nUp v c * dgHom _ ![ua, ud] := ⟨M.val 0 1 / M.val 1 1, Units.ext (by
    have eV : M.val = !![M.val 0 0, M.val 0 1; 0, M.val 1 1] := by
      conv_lhs => rw [eta_fin_two M.val, m10]
    rw [Units.val_mul, diagonalHom_two_val, hua, hud]
    show M.val = !![1, M.val 0 1 / M.val 1 1; 0, 1] * _
    exact eV.trans (mat_eight _ _ _ (right_ne_zero_of_mul hd)).symm)⟩
  refine ⟨c, i - j, j, dgHom _ ![ε, η] * k⁻¹, mul_mem ?_ (inv_mem hk), ?_⟩
  · refine SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun a => ?_
    fin_cases a
    · exact h1
    · exact h2
  · rw [eD, map_mul, map_mul, map_zpow, map_zpow, ← heckeElement_eq_diagonalHom] at eM
    have : y = M * k⁻¹ := by rw [hM, mul_inv_cancel_right]
    rw [this, eM]
    simp only [zCen, mul_assoc]
end GLTwoLocalTorus
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
open LocallySymmetricDeRham.ConstantTermHeckeRecurrence
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoLocalTorus
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [T2Space H] {Γ U : Subgroup H} [LocallyCompactSpace U] [Countable Γ]
  {ν : Measure U} {D : Set U}
theorem constantTerm_left_invariant (q : SymplecticTransfer.IsQ Γ U ν D) {φ : H → ℂ} (hφ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) {w : H} (hw : w ∈ U) (g : H) :
    cT φ ν D (w * g) = cT φ ν D g := by
  have := q.integral_mul_right (f := fun z : U => φ (z.1 * g)) (fun γ hγ z => by
    show φ ((γ.1 * z.1) * g) = _
    rw [mul_assoc]; exact hφ _ hγ _) ⟨w, hw⟩
  simpa [cT, mul_assoc] using this
theorem constantTerm_finite_relation (q : SymplecticTransfer.IsQ Γ U ν D) {φ : H → ℂ} (hc : Continuous φ) (s : ℂ) (g₀ : H) {ι : Type} (R : Finset ι) (y : ι → H) (y' : H)
    (h : ∀ g, s * φ g = ∑ b ∈ R, φ (g * y b) + φ (g * y')) :
    s * cT φ ν D g₀ = ∑ b ∈ R, cT φ ν D (g₀ * y b) + cT φ ν D (g₀ * y') := by
  have ct : ∀ z : H, IntegrableOn (fun w : U => φ (w.1 * z)) D ν := fun z =>
    q.integrableOn (hc.comp (continuous_subtype_val.mul continuous_const))
  simp only [cT]
  rw [← integral_const_mul, ← integral_finset_sum _ fun b _ => ct _, ← integral_add (integrable_finset_sum _ fun b _ => ct _) (ct _)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have := h (w.1 * g₀)
  simpa [mul_assoc] using this
end gen
section loc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
abbrev localToFiniteAdelicHom (v : Pl E) : GLv (Fin 2) v →* GLTwoFiniteAdelic E :=
  (e0 E (1 + 1)).symm.toMulEquiv.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL v)
theorem locEl_eq (v : Pl E) (y) : localElementGL2 v y = localToFiniteAdelicHom v y := rfl
theorem cmp_loc (w : Pl E) (x : GLv (Fin 2) w) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GLv (Fin 2) w) : ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : ArithmeticGroupCohomology.GLa E 2} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin 2) (Fv E w) => x.val a b) (h w))
theorem comm_of {g g' : ArithmeticGroupCohomology.GLa E 2} (h : ∀ w, Commute (ArithmeticGroupCohomology.localComponentGL w g) (ArithmeticGroupCohomology.localComponentGL w g')) : Commute g g' :=
  gl_ext fun w => by simp only [map_mul, (h w).eq]
theorem projPGLTwo_loc (v : Pl E) (y : GLv (Fin 2) v) : projPGLTwo E (localToFiniteAdelicHom v y) = Matrix.ProjGenLinGroup.mk (ArithmeticGroupCohomology.localToAdelicGL v y) := by
  show Matrix.ProjGenLinGroup.mk (e0 E (1 + 1) ((e0 E (1 + 1)).symm (ArithmeticGroupCohomology.localToAdelicGL v y))) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
theorem lev_K {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {v : Pl E} {k} (hk : k ∈ J v) : localToFiniteAdelicHom v k ∈ (levelWithCentre J).K := by
  show projPGLTwo E (localToFiniteAdelicHom v k) ∈ prodSubgroupPGL J
  rw [projPGLTwo_loc]
  refine ⟨ArithmeticGroupCohomology.localToAdelicGL v k, Subgroup.mem_iInf.2 fun w => ?_, rfl⟩
  show ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL v k) ∈ J w
  by_cases h : w = v
  · subst h; rwa [cmp_loc]
  · rw [cmp_loc_ne h]; exact one_mem _
theorem lev_Z {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {v : Pl E} {z : GLv (Fin 2) v} (hz : ∀ g, z * g = g * z) :
    localToFiniteAdelicHom v z ∈ (levelWithCentre J).K := by
  show projPGLTwo E (localToFiniteAdelicHom v z) ∈ prodSubgroupPGL J
  rw [projPGLTwo_loc]
  have : Matrix.ProjGenLinGroup.mk (ArithmeticGroupCohomology.localToAdelicGL v z) = 1 := by
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
    refine fun g => (comm_of fun w => ?_).eq
    by_cases e : w = v
    · subst e; rw [cmp_loc]; exact (hz _).symm
    · rw [cmp_loc_ne e]; exact Commute.one_right _
  rw [this]; exact one_mem _
end loc
end GLTwoLocalTorus
end LocallySymmetricDeRham
end
end
