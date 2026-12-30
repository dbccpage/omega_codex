import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.GaussFieldAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.DeterminantProperties

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem PowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

theorem constantCoeff_es (y : CC) : constantCoeff (es y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, es, coeff_rescale, coeff_exp]; simp

theorem conv_X_pow (r : ℝ) (R : ℕ) : Conv r ((X : PowerSeries CC) ^ R) := by
  unfold Conv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop R] with n hn
  rw [coeff_X_pow, if_neg (by omega), norm_zero, zero_mul]

theorem tau_conv {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {ψ : AddChar (Fin h → ℤ_[p]) CC} (h0 : β 0 = 0)
    {g : PowerSeries CC} (hg : Conv r g) : isCharacterTwist β r ψ g g :=
  ⟨{0}, fun _ => g, ⟨by simp [h0, expSeries_zero₅], fun _ _ => hg⟩, by simp [h0, expSeries_zero₅, AddChar.map_zero_eq_one]⟩

theorem isCharacterTwist_es {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {ψ : AddChar (Fin h → ℤ_[p]) CC} (b : Fin h → ℤ_[p]) :
    isCharacterTwist β r ψ (es (β b)) (C (ψ b) * es (β b)) := by
  have h1 : Conv r (1 : PowerSeries CC) := by simpa using AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.conv_powerSeries_C r (1 : CC)
  exact ⟨{b}, fun _ => 1, ⟨by simp, fun _ _ => h1⟩, by simp⟩

end

theorem core_gal (hT : characterTwistRingHom p) (hC : InC p) {Xc : Ctx p} {M : Mod Xc} (z : Pt M)
    (gg : Fin (M.d + 1) → PowerSeries z.G.CC) (hGF : IsEulerPrimitiveFamily z.G z.T.trace gg) (hgg : ∀ k, Hol z.β (gg k))
    (x : Fin M.R → z.G.CC) (w : Fin M.R → Fin M.R → PowerSeries z.G.CC) (i0 : Fin M.R)
    (hE : EigBasis p z.β z.T x w) (h0 : x i0 = 0) (ψ : AddChar M.B z.G.CC) (hψ : Tors z.β ψ)
    (hψC : ∀ a, ψ a ∈ z.G.C') :
    ∃ (r : ℝ) (k k' : ℕ) (F F' : PowerSeries z.G.CC),
      0 < r ∧ (∃ t : z.G.CC, ‖t‖ = r) ∧ (∀ a, r * ‖z.β a‖ ≠ expConvergenceRadius p) ∧
      (∀ f f1 f2, isCharacterTwist z.β r ψ f f1 → isCharacterTwist z.β r ψ f f2 → f1 = f2) ∧
      (∀ f f' g g', isCharacterTwist z.β r ψ f f' → isCharacterTwist z.β r ψ g g' →
        isCharacterTwist z.β r ψ (f + g) (f' + g') ∧ isCharacterTwist z.β r ψ (f * g) (f' * g')) ∧
      (∀ kk f', isCharacterTwist z.β r ψ (gg kk) f' → constantCoeff f' = val z.β ψ (gg kk)) ∧
      Hol z.β F ∧ solvesRegularSingularOde z.T.trace M.R (∑ i, x i) F ∧
      (k : z.G.CC) + constantCoeff z.T.trace = M.R ∧ coeff k F = 1 ∧ (∀ n < k, coeff n F = 0) ∧
      (∀ σ : z.G.De, (∀ i, Eqv z.β (x i) (σ.1 (x i))) →
        PowerSeries.map (gaussAutRingHom z.G σ) F = es (z.β (classCocycleSumErase z x i0 σ)) * F) ∧
      isCharacterTwist z.β r ψ F F' ∧ coeff k' F' ≠ 0 ∧ (∀ n < k', coeff n F' = 0) ∧
      ∀ σ : z.G.De, (∀ i, Eqv z.β (x i) (σ.1 (x i))) →
        σ.1 (coeff k' F') = ψ (classCocycleSumErase z x i0 σ) * coeff k' F' := by
  classical
  have hβ := (hC.cl1 Xc M z).2.2.1
  have hb0 : z.β 0 = 0 := beta_zero_of_beta_linear hβ
  have hFn := hC.fn z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  have hIn := hC.ind z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨rT, hrT⟩ := hT z.G.CC z.G.io M.h z.β z.G.io_norm hβ ψ hψ
  have hval := fun kk => (hFn.2.1 ψ hψ).2.1 (gg kk) (hgg kk)
  choose r1 hr1 using hval
  obtain ⟨r, hr0, hrpos, hrt, hrom⟩ := hIn.1 (|rT| + ∑ kk, |r1 kk| + 1)
  have hs0 : 0 ≤ ∑ kk, |r1 kk| := Finset.sum_nonneg fun i _ => abs_nonneg (r1 i)
  have hle : ∀ kk, r1 kk ≤ r := fun kk => by
    have e1 := Finset.single_le_sum (f := fun kk => |r1 kk|) (fun i _ => abs_nonneg _) (Finset.mem_univ kk)
    have e2 := le_abs_self (r1 kk)
    have e3 := abs_nonneg rT
    linarith
  have hrT' : rT ≤ r := by have := le_abs_self rT; linarith
  obtain ⟨hU, hMu⟩ := hrT r hrT' hrpos
  have hVal : ∀ kk f', isCharacterTwist z.β r ψ (gg kk) f' → constantCoeff f' = val z.β ψ (gg kk) := by
    rintro kk f' ⟨T, g, hR, rfl⟩
    rw [hr1 kk r (hle kk) T g hR, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_mul, constantCoeff_C, constantCoeff_es, one_mul]
  have hc : ∀ r, 0 < r → ∀ f g, IsHolomorphicOverRadius z.β r f → IsHolomorphicOverRadius z.β r g → IsHolomorphicOverRadius z.β r (f + g) ∧ IsHolomorphicOverRadius z.β r (f * g) :=
    fun r hr f g hf hg => ⟨(hFn.1 r hr f g hf hg).1, (hFn.1 r hr f g hf hg).2.1⟩
  obtain ⟨hF0, ⟨A, hA, hFA⟩, hyp155, hsol0⟩ := det_facts hb0 hc hE
  obtain ⟨k, a, ha0, hk, hsol, hk1, hlow⟩ := exists_normalized_regularSingular_solution hsol0 hyp155
  have hCa : ∀ (b : z.G.CC) (f : PowerSeries z.G.CC), Hol z.β f → Hol z.β (C b * f) := fun b f hf r hr =>
    (hc r hr _ _ (AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.holR_conv hb0 (AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.conv_powerSeries_C r b)) (hf r hr)).2
  have hFhol := hCa a _ hF0
  have hGal : ∀ σ : z.G.De, (∀ i, Eqv z.β (x i) (σ.1 (x i))) →
      PowerSeries.map (gaussAutRingHom z.G σ) (C a * (Matrix.of w).det) =
        es (z.β (classCocycleSumErase z x i0 σ)) * (C a * (Matrix.of w).det) := fun σ hσ =>
    map_solution_eq_es_mul (gaussAutRingHom z.G σ) hk hsol hk1 hlow (map_gaussAutRingHom_of_coeff_mem_FF z.G σ hGF.1)
      (by rw [gaussAutRingHom_apply]; exact apply_sum_eq_add_beta_classCocycleSum hβ h0 hσ)
  obtain ⟨T, g, hR⟩ := hFhol r hrpos
  set F' := ∑ b ∈ T, C (ψ b) * (es (z.β b) * g b) with hF'
  have hTF : isCharacterTwist z.β r ψ (C a * (Matrix.of w).det) F' := ⟨T, g, hR, rfl⟩
  obtain ⟨T2, g2, hR2⟩ := hCa a⁻¹ _ hA r hrpos
  have hTA : isCharacterTwist z.β r ψ (C a⁻¹ * A) (∑ b ∈ T2, C (ψ b) * (es (z.β b) * g2 b)) := ⟨T2, g2, hR2, rfl⟩
  have hprod := (hMu _ _ _ _ hTF hTA).2
  have e1 : C a * (Matrix.of w).det * (C a⁻¹ * A) = X ^ M.R := by
    rw [show C a * (Matrix.of w).det * (C a⁻¹ * A) = C (a * a⁻¹) * ((Matrix.of w).det * A) by
      rw [map_mul]; ring, mul_inv_cancel₀ ha0, map_one, one_mul, hFA]
  rw [e1] at hprod
  have e2 := hU _ _ _ hprod (tau_conv hb0 (conv_X_pow r M.R))
  have hF'ne : F' ≠ 0 := by
    intro h; rw [h, zero_mul] at e2; exact pow_ne_zero M.R X_ne_zero e2.symm
  have hex : ∃ n, coeff n F' ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hF'ne (PowerSeries.ext fun n => by rw [hn n, map_zero])
  have hlow' : ∀ n < Nat.find hex, coeff n F' = 0 := fun n hn => by
    have := Nat.find_min hex hn
    push Not at this
    exact this
  refine ⟨r, k, Nat.find hex, C a * (Matrix.of w).det, F', hrpos, hrt, hrom, hU, hMu, hVal, hFhol, hsol, hk,
    hk1, hlow, hGal, hTF, Nat.find_spec hex, hlow', fun σ hσ => ?_⟩
  set b := classCocycleSumErase z x i0 σ
  have h1 := isCharacterTwist_map (gaussAutRingHom z.G σ) (gaussAutRingHom_norm _ σ) (fun a => gaussAutRingHom_apply_of_mem_FF _ σ (beta_mem_FF z a))
    (fun a => gaussAutRingHom_apply_of_mem_FF _ σ (mem_FF_of_mem_constants₂ _ (hψC a))) hTF
  rw [hGal σ hσ] at h1
  have h2 := (hMu _ _ _ _ (isCharacterTwist_es (r := r) (ψ := ψ) (β := z.β) b) hTF).2
  have h3 := congrArg (coeff (Nat.find hex)) (hU _ _ _ h1 h2)
  rw [coeff_map, gaussAutRingHom_apply, (coeff_mul_of_coeff_lt_eq_zero hlow').2, map_mul, constantCoeff_C, constantCoeff_es,
    mul_one] at h3
  exact h3

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
