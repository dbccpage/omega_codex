import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.CompletedField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def polydiscRadii : Fin S.g → Cp := Fin.cons S.vr S.vr'

theorem norm_polydiscRadii (i : Fin S.g) : ‖polydiscRadii S i‖ = S.rad i := by
  cases i using Fin.cases with
  | zero => simp [polydiscRadii, W4Base.rad]
  | succ l => simp [polydiscRadii, W4Base.rad]

theorem polydiscRadii_ne (i : Fin S.g) : polydiscRadii S i ≠ 0 := by
  cases i using Fin.cases with
  | zero => simpa [polydiscRadii] using S.baseElementNeZero
  | succ l => simpa [polydiscRadii] using S.vr'_ne l

theorem rad_pos₂ (i : Fin S.g) : 0 < S.rad i := by
  rw [← norm_polydiscRadii]; exact norm_pos_iff.2 (polydiscRadii_ne S i)

def radiiMonomial (I : Fin S.g →₀ ℕ) : Cp := I.prod fun i k => polydiscRadii S i ^ k

theorem norm_radiiMonomial (I : Fin S.g →₀ ℕ) : ‖radiiMonomial S I‖ = I.prod (S.rad · ^ ·) := by
  simp [radiiMonomial, Finsupp.prod, norm_prod, norm_pow, norm_polydiscRadii]

theorem radiiMonomial_ne (I : Fin S.g →₀ ℕ) : radiiMonomial S I ≠ 0 := by
  simp only [radiiMonomial, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (polydiscRadii_ne S i)

def radiiRescale : MvPolynomial (Fin S.g) Cp →ₐ[Cp] MvPolynomial (Fin S.g) Cp :=
  MvPolynomial.aeval fun i => MvPolynomial.C (polydiscRadii S i) * MvPolynomial.X i

def radiiRescaleInv : MvPolynomial (Fin S.g) Cp →ₐ[Cp] MvPolynomial (Fin S.g) Cp :=
  MvPolynomial.aeval fun i => MvPolynomial.C (polydiscRadii S i)⁻¹ * MvPolynomial.X i

theorem radiiRescale_σinv (f : MvPolynomial (Fin S.g) Cp) : radiiRescale S (radiiRescaleInv S f) = f := by
  have h : (radiiRescale S).comp (radiiRescaleInv S) = AlgHom.id Cp _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [radiiRescale, radiiRescaleInv, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ (polydiscRadii_ne S i)]
  exact congrArg (fun F => F f) h

theorem radiiRescale_monomial (I : Fin S.g →₀ ℕ) (c : Cp) :
    radiiRescale S (MvPolynomial.monomial I c) = MvPolynomial.monomial I (c * radiiMonomial S I) := by
  rw [radiiRescale, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  simp only [radiiMonomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← MvPolynomial.C_pow,
    ← map_prod, MvPolynomial.monomial_eq]
  rw [MvPolynomial.C_mul]
  ring

theorem coeff_rescale_eq_mul_radiiMonomial (f : MvPolynomial (Fin S.g) Cp) (I : Fin S.g →₀ ℕ) :
    (radiiRescale S f).coeff I = f.coeff I * radiiMonomial S I := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  simp only [radiiRescale_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; simp [hJ]
  · intro hI
    simp [MvPolynomial.notMem_support_iff.1 hI]

theorem isRestricted_rad_coe_mvPolynomial (f : MvPolynomial (Fin S.g) Cp) :
    MvPowerSeries.IsRestricted S.rad (f : MvPowerSeries (Fin S.g) Cp) := by
  refine tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.mpr ?_)
  refine f.support.finite_toSet.subset fun I hI => ?_
  by_contra h
  exact hI (by simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 h])

theorem gaussNorm_sigma_eq_polyradiusGaussNorm (f : MvPolynomial (Fin S.g) Cp) :
    mvPolyGaussNorm Cp (radiiRescale S f) = polyradiusGaussNorm S.rad (f : MvPowerSeries (Fin S.g) Cp) := by
  classical
  have hw : ∀ I, ‖(radiiRescale S f).coeff I‖ = ‖MvPowerSeries.coeff I (f : MvPowerSeries (Fin S.g) Cp)‖ *
      I.prod (S.rad · ^ ·) := fun I => by
    rw [coeff_rescale_eq_mul_radiiMonomial, norm_mul, norm_radiiMonomial, CompatibilityTheory.MvPolynomial.coeff_coe]
  refine le_antisymm ?_ ?_
  · unfold mvPolyGaussNorm
    have h0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg S.rad (f : MvPowerSeries (Fin S.g) Cp)
    have h : ((radiiRescale S f).support.sup fun m => ‖(radiiRescale S f).coeff m‖₊) ≤
        (⟨polyradiusGaussNorm S.rad (f : MvPowerSeries (Fin S.g) Cp), h0⟩ : NNReal) :=
      Finset.sup_le fun I _ => by
        have h1 : ((‖(radiiRescale S f).coeff I‖₊ : NNReal) : ℝ) ≤
            polyradiusGaussNorm S.rad (f : MvPowerSeries (Fin S.g) Cp) := by
          rw [coe_nnnorm, hw]
          exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_rad_coe_mvPolynomial S f) I
        exact NNReal.coe_le_coe.1 h1
    exact NNReal.coe_le_coe.2 h
  · refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (by unfold mvPolyGaussNorm; exact NNReal.coe_nonneg _) fun I => ?_
    rw [← hw]
    by_cases hI : I ∈ (radiiRescale S f).support
    · unfold mvPolyGaussNorm
      rw [← coe_nnnorm, NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun m => ‖(radiiRescale S f).coeff m‖₊) hI
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hI, norm_zero]
      unfold mvPolyGaussNorm; exact NNReal.coe_nonneg _

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
