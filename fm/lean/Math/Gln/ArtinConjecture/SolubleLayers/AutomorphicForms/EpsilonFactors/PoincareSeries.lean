import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.SchwartzDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.NeighbourhoodMajorant
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.SeriesDerivative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.FromMajorant
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.Sv
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} {K : ℝ} {j : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k r → ℂ}
open ArtinGaloisProofs.SliceDerivativeRegularity
open scoped ENNReal
set_option synthInstance.maxHeartbeats 400000

theorem IsSchwartzSlice.maj (hF : IsSchwartzSlice K j Sg F) : ∃ (C : ℝ) (R : ℕ), 0 ≤ C ∧ 0 < R ∧
    ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, ‖der d F a‖ ≤ C * SliceWeightMajorant K R a := by
  obtain ⟨C, hC⟩ := hF.dec
  obtain ⟨R, hR, hs⟩ := hF.supp
  refine ⟨|C|, R, abs_nonneg _, hR, fun d hd a => ?_⟩
  by_cases h : der d F a = 0
  · rw [h, norm_zero]; exact mul_nonneg (abs_nonneg _) (sliceWeightMajorant_nonneg ..)
  obtain ⟨y, h1, h2⟩ := der_supp _ d a h
  rw [SliceWeightMajorant, if_pos (E_cpt h2 (hs y h1)), mul_one]
  exact (hC d hd a).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (W_nonneg ..))

variable (Z : Fix k r)
section maj
variable {C : ℝ} {R : ℕ} (hθ : eLpNorm (SliceThetaMajorant Z K R) 2 (Z.μ.restrict Z.D) ≠ ⊤)
include hθ
theorem dom_of_norm_le_mul_Fm (hr : 1 ≤ r) (hK : 0 ≤ K) (hC : 0 ≤ C) (h : ∀ a, ‖F a‖ ≤ C * SliceWeightMajorant K R a) :
    ArtinGaloisProofs.SliceDerivativeRegularity.Dom Z F := by
  intro g
  have hm := S0_meas hr K R g
  have hne := Th_fin Z hr hK R hθ g
  rw [Th_eq] at hne
  refine ⟨(fun x => x⁻¹ * g) ⁻¹' IntegralIdentityNeighbourhood k r,
    (continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa using Nb_mem_nhds_one), _,
    (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne).const_mul (C * ∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K), ?_⟩
  filter_upwards [ae_lt_top hm hne] with u hu
  refine ⟨_, (ENNReal.summable_toReal hu.ne).mul_left (C * ∏ _w : InfinitePlace k, ((r : ℝ) + 1) ^ K), ?_, fun a x hx => ?_⟩
  · rw [tsum_mul_left, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  have := Fm_le_prod_mul_Fm_mul_of_mem_Nb hr hK R hx (u.1⁻¹ * a.1 * x)
  rw [mul_assoc _ x, mul_inv_cancel_left] at this
  rw [ENNReal.toReal_ofReal (sliceWeightMajorant_nonneg ..), mul_assoc C]
  exact (h _).trans (mul_le_mul_of_nonneg_left this hC)

theorem lintegral_Tm_sq_ne_top (hC : 0 ≤ C) :
    ∫⁻ x in Z.D, ArtinGaloisProofs.SlicePoincareMembership.Tm Z (fun a => ENNReal.ofReal (C * SliceWeightMajorant K R a)) x ^ 2 ∂Z.μ ≠ ⊤ := by
  have e x : ArtinGaloisProofs.SlicePoincareMembership.Tm Z (fun a => ENNReal.ofReal (C * SliceWeightMajorant K R a)) x = ENNReal.ofReal C * SliceThetaMajorant Z K R x := by
    simp only [ArtinGaloisProofs.SlicePoincareMembership.Tm, ENNReal.ofReal_mul hC, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Th_eq]
  simp_rw [e, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ?_
  simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hθ.lt_top).ne
end maj

theorem poincareSeries_right_invariant {x : RamanujanSelberg.G k r} (h : ∀ a, F (a * x) = F a) (g) : Z.P F (g * x) = Z.P F g := by
  simp only [Fix.P, ← mul_assoc, h]

variable (hr : 1 ≤ r) (hK : 0 ≤ K) (hθ : ∀ R : ℕ, 0 < R → eLpNorm (SliceThetaMajorant Z K R) 2 (Z.μ.restrict Z.D) ≠ ⊤)
include hr hK hθ
theorem IsSchwartzSlice.sobolev_bound_poincareSeries (hF : IsSchwartzSlice K j Sg F) : ∃ B, 0 ≤ B ∧ Z.Sob j B (Z.P F) := by
  obtain ⟨C, R, hC, hR, h⟩ := hF.maj
  have hd := xSlPDer_holds k r Z j F fun d hd => ⟨(hF.sm d hd).1, (hF.sm d hd).2, dom_of_norm_le_mul_Fm Z (hθ R hR) hr hK hC (h d hd)⟩
  set A := eLpNorm (ArtinGaloisProofs.SlicePoincareMembership.Tm Z fun a => ENNReal.ofReal (C * SliceWeightMajorant K R a)) 2 (Z.μ.restrict Z.D)
  have fin : A < ⊤ := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (ArtinGaloisProofs.SlicePoincareMembership.measurable_Tm Z (fun a => ENNReal.ofReal (C * SliceWeightMajorant K R a))
      ((measurable_Fm hr K R).const_mul C).ennreal_ofReal).aestronglyMeasurable).2
    (by simpa using (lintegral_Tm_sq_ne_top Z (hθ R hR) hC).lt_top)
  refine ⟨A.toReal, ENNReal.toReal_nonneg, fun d l => ⟨(hd d l).2.1, ?_, (hd d l).2.2⟩⟩
  have := borelG (k := k) (r := r)
  have pc := (hd d l).2.1
  rw [(hd d l).1] at pc
  rw [ENNReal.ofReal_toReal fin.ne, (hd d l).1]
  exact eLpNorm_mono_enorm pc.aestronglyMeasurable fun x => ArtinGaloisProofs.SlicePoincareMembership.P_le' Z _ (fun a => ENNReal.ofReal (C * SliceWeightMajorant K R a))
    (fun a => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h d l a)) x

theorem IsSchwartzSlice.inH (hF : IsSchwartzSlice K j Sg F) : Z.InPoincareClosure Sg (Z.P F) := by
  have := borelG (k := k) (r := r)
  obtain ⟨C, R, hC, hR, h⟩ := hF.maj
  obtain ⟨B, -, hB⟩ := hF.sobolev_bound_poincareSeries Z hr hK hθ
  obtain ⟨pc, p2, -⟩ := hB [] (Nat.zero_le _)
  have hc : Continuous F := (hF.sm [] (Nat.zero_le _)).1
  refine ⟨pc, fun a g => ?_, fun v hv x hx => poincareSeries_right_invariant Z (hF.sph v hv x hx),
    memLp_iff.2 (p2.trans_lt ENNReal.ofReal_lt_top), fun e he => ?_⟩
  · have e (u : AdelicUpperUnipotent k r) : ∑' b : RationalGeneralLinear k r, F (u.1⁻¹ * b.1 * (a.1 * g)) = ∑' b : RationalGeneralLinear k r, F (u.1⁻¹ * b.1 * g) := by
      rw [← (Equiv.mulRight a).tsum_eq fun b : RationalGeneralLinear k r => F (u.1⁻¹ * b.1 * g)]
      simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]
    simp only [Fix.P, e]
  obtain ⟨ψ, ψc, ψ1, ψl, ψi, ψK⟩ := ArtinGaloisProofs.SlicePoincareMembership.cut (k := k) r
  have nc m : Continuous fun x => F x * (ψ m x : ℂ) := hc.mul (Complex.continuous_ofReal.comp (ψc m))
  obtain ⟨m, hm⟩ := ArtinGaloisProofs.SlicePoincareMembership.dct Z F hc (fun a => ENNReal.ofReal (C * SliceWeightMajorant K R a))
    ((measurable_Fm hr K R).const_mul C).ennreal_ofReal
    (fun a => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h [] (Nat.zero_le _) a)) (lintegral_Tm_sq_ne_top Z (hθ R hR) hC) _ nc
    (fun m x => enorm_le_iff_norm_le.2 (by
      rw [norm_mul, Complex.norm_of_nonneg (ψ1 m x).1]; exact mul_le_of_le_one_right (norm_nonneg _) (ψ1 m x).2))
    (fun x => by simpa using (ψl x).ofReal.const_mul (F x)) e he
  obtain ⟨R', hR', hs⟩ := hF.supp
  obtain ⟨Kc, k1, k2⟩ := ψK m R' hR'
  refine ⟨_, nc m, HasCompactSupport.intro k1 fun x hx => ?_, fun v hv x hx a => ?_, hm⟩
  · by_contra hne
    exact hx (k2 x (hs x (left_ne_zero_of_mul hne)) (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hne)))
  · rw [hF.sph v hv x hx, (ψi m v x hx a).1, (ψi m v x hx a).2,
      ArtinGaloisProofs.SlicePoincareMembership.left_inv r F v (hF.sph v hv) (fun a => not_imp_comm.1 (hF.unit v hv a)) x hx]
    exact ⟨rfl, rfl⟩
end ArtinSoluble.X.L7
