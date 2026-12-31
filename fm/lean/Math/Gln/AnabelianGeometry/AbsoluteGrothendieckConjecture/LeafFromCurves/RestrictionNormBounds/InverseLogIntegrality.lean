import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.OmegaSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} (D : FormalLogarithmData S)

def invPrimePowScaledFamily (m : ℕ) (W' : Fin S.g → S.PS) : Fin S.g → S.PS :=
  fun j => C (((p : Cp) ^ m)⁻¹) * W' j

def inverseLogScaledFamily (m : ℕ) (W' : Fin S.g → S.PS) : Fin S.g → S.PS :=
  fun i => subst (invPrimePowScaledFamily m W') (D.li i)

variable {D}

theorem constantCoeff_invPrimePowScaledFamily {m : ℕ} {W' : Fin S.g → S.PS} (hW : ∀ i, constantCoeff (W' i) = 0) (j : Fin S.g) :
    constantCoeff (invPrimePowScaledFamily m W' j) = 0 := by simp [invPrimePowScaledFamily, hW j]

theorem constantCoeff_inverseLogScaledFamily {m : ℕ} {W' : Fin S.g → S.PS} (hW : ∀ i, constantCoeff (W' i) = 0) (i : Fin S.g) :
    constantCoeff (inverseLogScaledFamily D m W' i) = 0 := by
  show constantCoeff (subst (invPrimePowScaledFamily m W') (D.li i)) = 0
  rw [const_subst (constantCoeff_invPrimePowScaledFamily hW), D.inverse_constantCoeff i]

theorem z_l {m : ℕ} {W' : Fin S.g → S.PS} (hW : ∀ i, constantCoeff (W' i) = 0) (j : Fin S.g) :
    subst (inverseLogScaledFamily D m W') (D.l j) = invPrimePowScaledFamily m W' j := by
  have hli : HasSubst D.li := hasSubst_of_constantCoeff_zero D.inverse_constantCoeff
  have hq : HasSubst (invPrimePowScaledFamily m W') := hasSubst_of_constantCoeff_zero (constantCoeff_invPrimePowScaledFamily hW)
  show subst (fun i => subst (invPrimePowScaledFamily m W') (D.li i)) (D.l j) = _
  rw [← subst_comp_subst_apply hli hq, D.subst_inverse_left, subst_X hq]

theorem z_sig {m : ℕ} {W' : Fin S.g → S.PS} (hW : ∀ i, constantCoeff (W' i) = 0) (j : Fin S.g) :
    subst (inverseLogScaledFamily D m W') (primePowLogFamily D m j) = W' j := by
  have hz : HasSubst (inverseLogScaledFamily D m W') := hasSubst_of_constantCoeff_zero (constantCoeff_inverseLogScaledFamily hW)
  have hp : ((p : Cp) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [primePowLogFamily, subst_C_mul_series hz, z_l hW, invPrimePowScaledFamily, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp,
    map_one, one_mul]

theorem inv_prime_pow_smul_mem_lat {m : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) :
    ((p : ℚ_[p]) ^ m)⁻¹ • a ∈ S.lat m := by
  intro i
  have h := ha i
  simp only [pow_zero] at h
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow]
  rw [Padic.norm_p, inv_pow, inv_inv]
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
  calc (p : ℝ) ^ m * ‖a i‖ ≤ (p : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left h hp
    _ = _ := mul_one _

theorem intS_inverseLogScaledFamily (hN : W4Norm S) (hk : D.RestrictionMapIdentities₂) {m : ℕ} {Z' W' : Fin S.g → S.PS}
    (hZ'c : ∀ i, constantCoeff (Z' i) = 0) (hW : ∀ i, constantCoeff (W' i) = 0)
    (hWZ : ∀ i, subst W' (Z' i) = X i)
    (hrep' : ∀ x ∈ S.A m ⊤, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ ainfExpMap S x = subst Z' f)
    (hnorm' : ∀ x ∈ S.A m ⊤, ∀ f : S.PS, IsInUnitTateAlgebra f → ainfExpMap S x = subst Z' f → S.snorm x = gn f) :
    ∀ i, HasIntegralCoeffs₃ (inverseLogScaledFamily D m W' i) := by
  have hz : HasSubst (inverseLogScaledFamily D m W') := hasSubst_of_constantCoeff_zero (constantCoeff_inverseLogScaledFamily hW)
  have hl : HasSubst D.l := hasSubst_of_constantCoeff_zero D.coord.1
  have hZ' : HasSubst Z' := hasSubst_of_constantCoeff_zero hZ'c
  have hW' : HasSubst W' := hasSubst_of_constantCoeff_zero hW
  refine D.cl (Fin S.g) (inverseLogScaledFamily D m W') (constantCoeff_inverseLogScaledFamily hW) fun a ha => ?_
  set b := ((p : ℚ_[p]) ^ m)⁻¹ • a with hb
  have hbA : S.mono b 1 ∈ S.A m ⊤ :=
    Subring.subset_closure ⟨b, inv_prime_pow_smul_mem_lat ha, 1, Subring.one_mem _, rfl⟩
  obtain ⟨f, hfR, hfe⟩ := hrep' _ hbA
  have hs : S.snorm (S.mono b 1) = 1 := by
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hN b (Subring.one_mem _)]
    exact polyradiusGaussNorm_one (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S)
  have hfI : HasIntegralCoeffs₃ f := integralSeries_of_unitGaussNorm_le_one hfR (by rw [← hnorm' _ hbA f hfR hfe, hs])
  have hka : D.k m (S.mono b 1) = D.ua a := (hk m).2.2.2.2.2.1 a
  rw [FormalLogarithmData.k, hfe] at hka
  change subst (primePowLogFamily D m) (subst Z' f) = D.ua a at hka
  rw [subst_comp_subst_apply hZ' (hasSubst_primePowLogFamily D m)] at hka
  rw [← subst_comp_subst_apply hl hz]
  change HasIntegralCoeffs₃ (subst (inverseLogScaledFamily D m W') (D.ua a))
  have hc : HasSubst (fun s => subst (primePowLogFamily D m) (Z' s)) :=
    hasSubst_of_constantCoeff_zero fun s => by rw [const_subst (constantCoeff_primePowLogFamily D m), hZ'c s]
  rw [← hka, subst_comp_subst_apply hc hz]
  have e : (fun s => subst (inverseLogScaledFamily D m W') (subst (primePowLogFamily D m) (Z' s))) = X := by
    funext s
    rw [subst_comp_subst_apply (hasSubst_primePowLogFamily D m) hz]
    have e2 : (fun j => subst (inverseLogScaledFamily D m W') (primePowLogFamily D m j)) = W' := funext (z_sig hW)
    rw [e2, hWZ s]
  rw [e, subst_self]
  exact hfI

end

end AbsoluteGrothendieck.TiltCurvesLeaf
