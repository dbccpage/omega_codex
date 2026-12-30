import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.SubgroupVolume
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

section pure
variable {R : Type} [CommRing R] {n : ℕ}

theorem unipotent_eq_of_bigCell_eq (hm : MatApi R n) {y y' y'' : GL (Fin n) R} {t : Fin n → Rˣ} (hy : Uni y) (hy' : Uni y') (hy'' : Uni y'')
    (e : wl n * y' = y * dg t * wl n * y'') : y' = y'' := by
  have hu : Uni (y' * y''⁻¹) := U_mul hm hy' (U_inv hm hy'')
  have e1 : wl n * (y' * y''⁻¹) = y * dg t * wl n := by rw [← mul_assoc, e, mul_inv_cancel_right]
  have : y' * y''⁻¹ = 1 := by
    apply Units.ext
    ext a b
    by_cases hab : b ≤ a
    · rw [hu a b hab]; simp [one_apply]
    · have hab' : a < b := not_le.1 hab
      have e2 := congrArg (fun g : GL (Fin n) R => g.val (Fin.rev a) b) e1
      simp only [Units.val_mul] at e2
      rw [GeneralLinearForms.Proofs₂.LongWeylElement.longElement_mul_apply, GeneralLinearForms.Proofs₂.LongWeylElement.mul_longElement_apply, Fin.rev_rev] at e2
      have e3 : (y.val * (dg t).val) (Fin.rev a) (Fin.rev b) = 0 := by
        show (y.val * diagonal fun i => (t i : R)) _ _ = 0
        rw [mul_diagonal, hy _ _ (Fin.rev_le_rev.2 hab'.le), if_neg (fun h => hab'.ne (Fin.rev_injective h)), zero_mul]
      rw [Units.val_mul, e2, e3]
      simp [one_apply, hab'.ne]
  exact mul_inv_eq_one.1 this
end pure

section gen
variable {K : Type} [NormedField K] {n : ℕ} {J J' : Subgroup (GL (Fin n) K)} {ν ν' : Measure (GL (Fin n) K)}

theorem integral_integral_mul_eq_of_le [SecondCountableTopology (GL (Fin n) K)] (h' : IsHaarProbabilityOn J' ν') (hJ' : IsCompact (J' : Set (GL (Fin n) K))) (h : IsHaarProbabilityOn J ν) (hle : J ≤ J')
    {f : GL (Fin n) K → ℂ} (hf : Continuous f) : ∫ y', ∫ y, f (y' * y) ∂ν ∂ν' = ∫ y', f y' ∂ν' := by
  have := h.prob
  have := h'.prob
  have hint : Integrable (Function.uncurry fun (y' y : GL (Fin n) K) => f (y' * y)) (ν'.prod ν) := by
    obtain ⟨C, hC⟩ := hJ'.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound (hf.comp (continuous_fst.mul continuous_snd)).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h'.ae, Measure.quasiMeasurePreserving_snd.ae h.ae] with z h1 h2
    exact hC _ (J'.mul_mem h1 (hle h2))
  rw [integral_integral_swap hint, integral_congr_ae (h.ae.mono fun y hy => nu_right h' (hle hy) f), integral_const]
  simp
end gen

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {r r' : ℤ} {c : k}
variable {J J' : Subgroup (GL (Fin n) (v.adicCompletion k))} {ν ν' : Measure (GL (Fin n) (v.adicCompletion k))}

theorem eN_mul_dg_mul_eq_prod_character_mul {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Ind χ F) (y : GL (Fin n) (v.adicCompletion k)) (t g)
    (hy : Uni y) : eN v c ν F (y * dg t * g) =
      (∏ i : Fin n, χ i (t i) * ((‖(t i : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) * eN v c ν F g := by
  unfold eN
  rw [← integral_const_mul]
  congr 1; funext z
  rw [mul_assoc (y * dg t) g z, hF y t _ hy, mul_assoc]

theorem nr_le (hq : 2 ≤ q v) (hr : r ≤ r') (hJ : IsNr v r J) (hJ' : IsNr v r' J') : J ≤ J' := fun y hy => by
  obtain ⟨h1, h2⟩ := (hJ y).1 hy
  refine (hJ' y).2 ⟨h1, fun a b hab => (h2 a b hab).trans (zpow_le_zpow_right₀ (by linarith) (mul_le_mul_of_nonneg_right hr ?_))⟩
  have : a.val < b.val := hab
  omega

theorem step [SecondCountableTopology (GL (Fin n) (v.adicCompletion k))] (hm : St_mat) (hq : 2 ≤ q v) {ρ : ℝ}
    (hch : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ) (hr : r ≤ r')
    (hJ : IsNr v r J) (hν : IsHaarProbabilityOn J ν) (hJ' : IsNr v r' J') (hν' : IsHaarProbabilityOn J' ν') (hc' : IsCompact (J' : Set (GL (Fin n) (v.adicCompletion k))))
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Continuous F) (hs : ∀ g, eN v c ν F g ≠ 0 → InC v J g) :
    eN v c ν' F (wl n) = eN v c ν F (wl n) * ∫ y, (if y ∈ UpperEntryBoundSet v n r then (1 : ℂ) else 0) ∂ν' := by
  have hle := nr_le hq hr hJ hJ'
  have hU : ∀ y ∈ J, Uni y := fun y hy => ((hJ y).1 hy).1
  have hf : Continuous fun z => F (wl n * z) * conj (psN v c z) :=
    (hF.comp (continuous_const.mul continuous_id)).mul (Complex.continuous_conj.comp (continuous_unipotentCharacter₂ hch))
  have A := integral_integral_mul_eq_of_le hν' hc' hν hle hf
  have : eN v c ν' F (wl n) = ∫ z, F (wl n * z) * conj (psN v c z) ∂ν' := rfl
  rw [this, ← A, ← integral_const_mul]
  refine integral_congr_ae (hν'.ae.mono fun y' hy' => ?_)
  have hU' : Uni y' := ((hJ' y').1 hy').1
  have B : ∫ y, F (wl n * (y' * y)) * conj (psN v c (y' * y)) ∂ν = eN v c ν F (wl n * y') * conj (psN v c y') := by
    unfold eN
    rw [← integral_mul_const]
    refine integral_congr_ae (hν.ae.mono fun y hy => ?_)
    simp only []
    rw [unipotentCharacter_mul₂ hm hch hU' (hU y hy), map_mul, mul_assoc (wl n)]; ring
  simp only []
  rw [B]
  by_cases h : y' ∈ UpperEntryBoundSet v n r
  · have hy : y' ∈ J := (hJ y').2 ⟨hU', h⟩
    rw [if_pos h, eN_mul_right_eq_psN_mul hm hch hν hU F _ hy, mul_one, mul_comm (psN v c y'), mul_assoc, mul_comm (psN v c y'), conj_unipotentCharacter_mul_self, mul_one]
  · rw [if_neg h, mul_zero]
    have : eN v c ν F (wl n * y') = 0 := by
      by_contra h0
      obtain ⟨y, t, y'', hy'', hy, e⟩ := hs _ h0
      have := unipotent_eq_of_bigCell_eq (hm _ n) hy hU' (hU _ hy'') e
      exact h (this ▸ ((hJ y'').1 hy'').2)
    rw [this, zero_mul]

end GeneralLinearForms.Proofs₂.WhittakerFunctionalStabilization
