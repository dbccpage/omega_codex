import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.SpectralNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} (D : FormalLogarithmData S)

def primePowLogFamily (n : ℕ) : Fin S.g → S.PS := fun j => (C ((p : Cp) ^ n) * D.l j : S.PS)

theorem constantCoeff_primePowLogFamily (n : ℕ) (j : Fin S.g) : constantCoeff (primePowLogFamily D n j) = 0 := by
  simp [primePowLogFamily, D.coord.1 j]

theorem hasSubst_primePowLogFamily (n : ℕ) : HasSubst (primePowLogFamily D n) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_primePowLogFamily D n)

def logRestrictionRingHom (n : ℕ) : S.Ainf →+* S.PS :=
  (substAlgHom (hasSubst_primePowLogFamily D n)).toRingHom.comp (ainfExpMap S)

theorem restriction_eq_logRestrictionRingHom (n : ℕ) (x : S.Ainf) : D.k n x = logRestrictionRingHom D n x := by
  rw [logRestrictionRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rfl

theorem k_mono0 (n : ℕ) (f : S.PS) : D.k n (S.mono 0 f) = subst (primePowLogFamily D n) f := by
  show subst (primePowLogFamily D n) (ainfExpMap S (S.mono 0 f)) = _
  rw [restriction_Psi_mono, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    mul_one]

theorem restriction_mono_eq_subst_mul (hk : D.RestrictionMapIdentities₂) (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    D.k n (S.mono a f) = subst (primePowLogFamily D n) f * D.ua ((p : ℚ_[p]) ^ n • a) := by
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have e1 : S.mono a f = S.mono 0 f * S.mono (((p : ℚ_[p]) ^ n)⁻¹ • ((p : ℚ_[p]) ^ n • a)) 1 := by
    rw [smul_smul, inv_mul_cancel₀ hpn, one_smul, mono_mul_mono_eq, zero_add, mul_one]
  rw [e1, (hk n).2.1, k_mono0, (hk n).2.2.2.2.2.1]

theorem prime_pow_smul_mem_lat_zero {n : ℕ} {b : padicRationalSpace p S.h} (hb : b ∈ S.lat n) :
    (p : ℚ_[p]) ^ n • b ∈ S.lat 0 := by
  intro i
  have h := hb i
  simp only [pow_zero, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  rw [Padic.norm_p]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc ((p : ℝ)⁻¹) ^ n * ‖b i‖ ≤ ((p : ℝ)⁻¹) ^ n * (p : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]

theorem isRestricted_unitSeries_and_gaussNorm_le_one (hu : D.Pua) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a : padicRationalSpace p S.h}
    (ha : a ∈ S.lat 0) :
    IsRestricted (fun _ : Fin S.g => r) (D.ua a) ∧ polyradiusGaussNorm (fun _ : Fin S.g => r) (D.ua a) ≤ 1 :=
  bounded_mem (fun _ => ⟨hr0, hr1⟩) (hu.2.2.2.2.1 a ha)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
