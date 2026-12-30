import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.ComponentComap
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly

theorem coe_algebraMap_padicInt {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p)) [IsO p O] (hO : ∀ x ∈ O, ‖x‖ ≤ 1)
    (a : ℤ_[p]) : ((algebraMap ℤ_[p] O a : O) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (a : ℚ_[p]) := by
  set f : ℤ_[p] →+* PadicAlgCl p := O.subtype.comp (algebraMap ℤ_[p] O) with hf
  set g : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom with hg
  have hp : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  have hb1 : ∀ b : ℤ_[p], ‖f b - g b‖ ≤ 1 := by
    intro b
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hO _ (algebraMap ℤ_[p] O b).2) ?_)
    rw [norm_neg]
    simp only [hg, RingHom.comp_apply, norm_algebraMap']
    exact PadicInt.norm_le_one b
  have key : ∀ m : ℕ, ‖f a - g a‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    intro m
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m a)
    have e : a = (PadicInt.appr a m : ℤ_[p]) + b * (p : ℤ_[p]) ^ m := by rw [hb]; ring
    have e2 : f a - g a = (f b - g b) * (p : PadicAlgCl p) ^ m := by
      rw [e, map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, map_natCast, map_natCast]
      ring
    rw [e2, norm_mul, norm_pow, hp]
    exact mul_le_of_le_one_left (by positivity) (hb1 b)
  have h0 : ‖f a - g a‖ = 0 := by
    refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_) key) (norm_nonneg _)
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

section fin
variable {p : ℕ} [Fact p.Prime] {O O' : Subring (PadicAlgCl p)} [IsO p O] [IsO p O'] (h : O ≤ O')

theorem fin_incl (hO : ∀ x ∈ O, ‖x‖ ≤ 1) (hO' : ∀ x ∈ O', ‖x‖ ≤ 1) :
    letI : Algebra O O' := (Subring.inclusion h).toAlgebra
    Module.Finite O O' := by
  let _ : Algebra O O' := (Subring.inclusion h).toAlgebra
  have : IsScalarTower ℤ_[p] O O' := by
    refine IsScalarTower.of_algebraMap_eq fun a => Subtype.ext ?_
    show ((algebraMap ℤ_[p] O' a : O') : PadicAlgCl p) = ((algebraMap ℤ_[p] O a : O) : PadicAlgCl p)
    rw [coe_algebraMap_padicInt O' hO', coe_algebraMap_padicInt O hO]
  exact Module.Finite.of_restrictScalars_finite ℤ_[p] O O'

theorem map_integral (hO : ∀ x ∈ O, ‖x‖ ≤ 1) (hO' : ∀ x ∈ O', ‖x‖ ≤ 1) (m : ℕ) :
    (MvPowerSeries.map (σ := Fin m) (Subring.inclusion h)).IsIntegral := by
  let _ : Algebra O O' := (Subring.inclusion h).toAlgebra
  have := fin_incl h hO hO'
  have : FaithfulSMul O O' := (faithfulSMul_iff_algebraMap_injective O O').2 (Subring.inclusion_injective h)
  have : Module.Free O O' := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis O O'
  set F := MvPowerSeries.map (σ := Fin m) (Subring.inclusion h)
  have hC : ∀ y : O', F.IsIntegralElem (MvPowerSeries.C y) := by
    intro y
    obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := O) y
    refine ⟨P.map MvPowerSeries.C, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : F.comp MvPowerSeries.C = MvPowerSeries.C.comp (Subring.inclusion h) :=
      RingHom.ext fun a => by simp only [RingHom.comp_apply, F, MvPowerSeries.map_C]
    rw [e, ← Polynomial.hom_eval₂]
    have : Polynomial.eval₂ (Subring.inclusion h) y P = 0 := hP
    rw [this, map_zero]
  intro f
  have hdec : f = ∑ j, MvPowerSeries.C (b j) *
      F (fun n => b.repr (MvPowerSeries.coeff n f) j : MvPowerSeries (Fin m) O) := by
    refine MvPowerSeries.ext fun n => ?_
    rw [map_sum]
    simp only [MvPowerSeries.coeff_C_mul]
    conv_lhs => rw [← b.sum_repr (MvPowerSeries.coeff n f)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [hdec]
  refine Finset.sum_induction _ (fun y => F.IsIntegralElem y) (fun a c ha hc => RingHom.IsIntegralElem.add F ha hc)
    (by simpa using F.isIntegralElem_map (x := 0)) fun j _ => RingHom.IsIntegralElem.mul F (hC _) F.isIntegralElem_map

end fin
variable [ArtinGalois.Fam.CanP]
section world
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

include hW in
theorem norm_le_of_mem (k : 𝓦.Kf) (x : PadicAlgCl B.p) (hx : x ∈ (𝓦.cf k).O) : ‖x‖ ≤ 1 := by
  rw [hW.hk k, ArtinGalois.Fam.Oof, Subring.mem_inf] at hx
  have h2 : (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) x ≤ 1 := hx.2
  exact_mod_cast h2

set_option maxHeartbeats 800000 in
theorem eT_integral (fi : FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) :
    (eT hW i hk).IsIntegral := by
  have hm := map_integral hk (norm_le_of_mem hW k₀) (norm_le_of_mem hW k) (𝓦.m i)
  have he : (hW.e i k).toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ (hW.e i k).surjective
  have := fin_TT fi (hW.𝓕 i k)
  have ha : (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) (hW.𝓕 i k).TT).IsIntegral :=
    fun x => Algebra.IsIntegral.isIntegral x
  have hcomp := RingHom.IsIntegral.trans _ _ (RingHom.IsIntegral.trans _ _ hm he) ha
  have e : ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) (hW.𝓕 i k).TT).comp ((hW.e i k).toRingHom.comp
      (MvPowerSeries.map (σ := Fin (𝓦.m i)) (Subring.inclusion hk)))) =
      (eT hW i hk).comp ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) (hW.𝓕 i k₀).TT).comp (hW.e i k₀).toRingHom) := by
    refine RingHom.ext fun u => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [eT_alg hW fi i hk, ArtinGalois.ReciprocityTheoremAssembly.m_coord_holds fi B (hW.c k₀) (hW.c k) (𝓦.cf k₀) (𝓦.cf k) (hc hW hk) hk _ (𝓦.m i)
      (hW.bas i).b (hW.e i k₀) (hW.e i k) (hW.hk k₀) (hW.hk k) (hW.he i k₀) (hW.he i k) u]
  rw [e] at hcomp
  exact RingHom.IsIntegral.tower_top _ _ hcomp

end world
end ArtinGaloisProofs.AnchorLifting
