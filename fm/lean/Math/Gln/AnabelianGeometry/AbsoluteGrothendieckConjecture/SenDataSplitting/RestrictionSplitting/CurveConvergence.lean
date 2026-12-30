import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.CurveDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.CurveUnique
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.PullbackRestrictionKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.W71.Ch Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem levelCurve_eq_levelCurve_n0 (Y : leafFunctionData S L) (n : ℕ) (hn : L.n0 ≤ n) : levelCurve₂ Y n = levelCurve₂ Y L.n0 := by
  refine curve_eq_of_subst_coordinates_eq (Fin.cons Y.sF Y.uF) Y.lin_basis (xi_const Y n hn) (xi_const Y L.n0 le_rfl) fun m => ?_
  refine Fin.cases ?_ (fun l => ?_) m
  · simp only [Fin.cons_zero]
    rw [subst_curve_sF Y n hn, subst_curve_sF Y L.n0 le_rfl]
  · simp only [Fin.cons_succ]
    rw [subst_curve_uF Y n hn, subst_curve_uF Y L.n0 le_rfl]

theorem continuous_addMonoidHom_padicInt_smul (f : padicRationalSpace p S.h →+ Cp) (hf : Continuous f) (t : ℤ_[p]) (v : padicRationalSpace p S.h) :
    f ((t : ℚ_[p]) • v) = S.ι t * f v := by
  have h1 : Continuous fun t : ℤ_[p] => f ((t : ℚ_[p]) • v) :=
    hf.comp (continuous_subtype_val.smul continuous_const)
  have h2 : Continuous fun t : ℤ_[p] => S.ι t * f v := S.ι_cont.mul continuous_const
  have := (PadicInt.denseRange_intCast (p := p)).equalizer h1 h2 (funext fun k => by
    simp only [Function.comp_apply]
    rw [PadicInt.coe_intCast, Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul, map_intCast])
  exact congrFun this t

theorem toV_sum (a : Fin S.h → ℤ_[p]) : toV p a = ∑ i, ((a i : ℤ_[p]) : ℚ_[p]) • (Pi.single i 1 : padicRationalSpace p S.h) := by
  funext k
  simp [toV, Finset.sum_apply, Pi.single_apply]

theorem be_toV_eq_sum_single (io : ℂ_[p] →+* Cp) (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) (a : Fin S.h → ℤ_[p]) :
    S.be (toV p a) = ∑ i, io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (a i)) * S.be (toV p (Pi.single i 1)) := by
  simp_rw [← hι, toV_single_eq_single_rational]
  unfold W4Base.be
  rw [toV_sum]
  simp_rw [map_sum, continuous_addMonoidHom_padicInt_smul _ (S.c_cont _), Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def latticePointIntegralScaling (n : ℕ) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat n) : Fin S.h → ℤ_[p] := fun i =>
  ⟨(p : ℚ_[p]) ^ n * a i, by
    have h1 : ‖a i‖ ≤ (p : ℝ) ^ n := ha i
    have h2 : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ h2, mul_one]
    exact h1⟩

theorem be_toV_integral_eq_pow_mul (n : ℕ) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat n) :
    S.be (toV p (latticePointIntegralScaling n a ha)) = (p : Cp) ^ n * S.be a := by
  have h : toV p (latticePointIntegralScaling n a ha) = (p ^ n : ℕ) • a := by
    funext i
    simp [toV, latticePointIntegralScaling, nsmul_eq_mul]
  rw [h, be_nsmul₂, Nat.cast_pow]

theorem conv_rescale_firstAxisRestriction (n : ℕ) (f : S.PS) (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    Conv ((p : ℝ) ^ n * ‖S.vr‖) (PowerSeries.rescale ((p : Cp) ^ n) (firstAxisRestriction S f)) := by
  have hr := hf.1
  unfold MvPowerSeries.IsRestricted at hr
  have hinj : Function.Injective fun m : ℕ => (Finsupp.single (0 : Fin S.g) m) := Finsupp.single_injective 0
  have h := hr.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  unfold Conv
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, PowerSeries.coeff_rescale, coeff_r0, norm_mul, norm_pow, S.norm_p]
  rw [Finsupp.prod_single_index (by simp)]
  have hrad : S.rad 0 = ‖S.vr‖ := rfl
  rw [hrad, mul_pow]
  have h2 : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hx : ((p : ℝ) ^ n)⁻¹ ^ m * ((p : ℝ) ^ n) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h2.ne', one_pow]
  calc _ = (((p : ℝ) ^ n)⁻¹ ^ m * ((p : ℝ) ^ n) ^ m) *
        (‖MvPowerSeries.coeff (Finsupp.single 0 m) f‖ * ‖S.vr‖ ^ m) := by rw [hx, one_mul]
    _ = _ := by ring

end
end AbsoluteGrothendieck.W71.Ti
