import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.Quotients
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Equivariance
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GoodReductionLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.V

theorem kloostermanGoodModel_of_degreeGenus (hGen : KloostermanCurveDegreeGenus) : KloostermanGoodModel := by
  intro F _ _ _ hcard c d hd Y _ _ z y σ κ io hG w hw hzz e he t₀ ht₀ ha₀ Y₀ _ _ z₀ y₀ κ₀ hFib
  let _ : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  have : CharP (RatFuncClosure F) 2 := charP_of_injective_algebraMap (algebraMap F (RatFuncClosure F)).injective 2
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  have : IsAlgClosed (IsLocalRing.ResidueField w) :=
    IsAlgClosed.of_ringEquiv (AlgebraicClosure F) (IsLocalRing.ResidueField w) e.symm
  have : CharP (IsLocalRing.ResidueField w) 2 :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective 2
  have htw : HE.ratFuncVariableInClosure (F := F) ∈ w := by rw [← w.valuation_le_one_iff]; exact not_lt.1 hzz
  have hcw := algebraMap_finiteField_mem_valuationSubring w c
  have hdw := algebraMap_finiteField_mem_valuationSubring w d
  set A : RatFuncClosure F := algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F) with hAdef
  have hAw : A ∈ w := w.add_mem _ _ hcw (w.mul_mem _ _ hdw htw)
  set aw : w := ⟨A, hAw⟩ with hawdef
  have hres : e (IsLocalRing.residue w aw) = algebraMap F _ c + algebraMap F _ d * t₀ := by
    have h1 : aw = ⟨_, hcw⟩ + ⟨_, hdw⟩ * ⟨_, htw⟩ := Subtype.ext rfl
    rw [h1, map_add, map_mul, map_add, map_mul, he, he, ht₀ htw]
  have hres0 : IsLocalRing.residue w aw ≠ 0 := by
    intro h; apply ha₀; rw [← hres, h, map_zero]
  have hA0 : A ≠ 0 := by
    intro h; apply hres0
    have h1 : aw = 0 := Subtype.ext h
    rw [h1, map_zero]
  obtain ⟨hYf, -, hz0, hYeq, hYgen, hσc, hσzy, -, -, hκ, -, -, -⟩ := hG
  obtain ⟨hY₀f, -, hz₀0, hY₀eq, hY₀gen, hκ₀⟩ := hFib
  have hzT : Transcendental (RatFuncClosure F) z := transcendental_of_kloosterman_equation A z y hYf hz0 hYeq hYgen
  have hz₀T' : Transcendental (AlgebraicClosure F) z₀ :=
    transcendental_of_kloosterman_equation _ z₀ y₀ hY₀f hz₀0 hY₀eq hY₀gen
  obtain ⟨htr, hgn⟩ :=
    transcendence_and_constant_transfer.2 (IsLocalRing.ResidueField w) (AlgebraicClosure F) Y₀ e z₀ y₀
  have hz₀T : Transcendental (IsLocalRing.ResidueField w) z₀ := htr hz₀T'
  have hgen₀ := hgn hY₀gen
  have hmap : ∀ r : IsLocalRing.ResidueField w, algebraMap (IsLocalRing.ResidueField w) Y₀ r =
      algebraMap (AlgebraicClosure F) Y₀ (e r) := fun r => rfl
  have hY₀eq' : y₀ ^ 2 + y₀ = z₀ ^ 21 +
      (algebraMap (IsLocalRing.ResidueField w) Y₀ (IsLocalRing.residue w aw) / z₀) ^ 21 := by
    rw [hmap, hres]; exact hY₀eq
  obtain ⟨hYF, hYd, hYg⟩ := hGen (RatFuncClosure F) A hA0 Y z y hzT hYeq hYgen
  obtain ⟨hY₀F, hY₀d, hY₀g⟩ :=
    hGen (IsLocalRing.ResidueField w) _ hres0 Y₀ z₀ y₀ hz₀T hY₀eq' hgen₀
  set v := z ^ 11 * y with hv
  set v₀ := z₀ ^ 11 * y₀ with hv₀
  have hΦ : GaussGenericEval w z v (KloostermanPlaneModelPoly aw) = 0 := by
    rw [bivariateEval_kloostermanPlaneModelPoly]; exact kloosterman_planeModel_equation hz0 hYeq
  have hΦ₀ : GaussSpecialEval w z₀ v₀ (KloostermanPlaneModelPoly aw) = 0 := by
    rw [bivariateEval_kloostermanPlaneModelPoly]; exact kloosterman_planeModel_equation hz₀0 hY₀eq'
  have H : IsGaussReductionData w 2 (KloostermanPlaneModelPoly aw) z v z₀ v₀ :=
    ⟨two_pos, kloostermanPlaneModelPoly_monic aw, natDegree_kloostermanPlaneModelPoly aw, hΦ, hΦ₀, hzT, hYd,
      mem_adjoin_pow_eleven_mul hz0 hYgen, hz₀T, hY₀d, mem_adjoin_pow_eleven_mul hz₀0 hgen₀⟩
  let G : GoodRed (RatFuncClosure F) w Y Y₀ :=
    { A := CurveGaussRing H
      int_iff := algebraMap_mem_curveGaussRing_iff H
      val_surj := exists_curveGaussRing_valuation_eq_const H
      res := GaussRingResidueHom H
      res_surj := gaussRingResidueHom_surjective H
      res_eq_zero := gaussRingResidueHom_eq_zero_iff H
      res_const := fun c hc => gaussRingResidueHom_const H hc
      genus := 21
      fun_F := hYF
      isFunField_reduction := hY₀F
      genus_F := hYg
      isGenus_reduction := hY₀g }
  have hred : ∀ (a : Y) (ha : a ∈ CurveGaussRing H), G.red a = GaussRingResidueHom H ⟨a, ha⟩ :=
    fun a ha => Defs_red_mem G ha
  have hzA : z ∈ G.A := fst_generator_mem_curveGaussRing H
  have hvA : v ∈ G.A := snd_generator_mem_curveGaussRing H
  have hrz : G.red z = z₀ := by rw [hred z hzA, gaussRingResidueHom_z]
  have hrv : G.red v = v₀ := by rw [hred v hvA, gaussRingResidueHom_y]
  have hz11A : z ^ 11 ∈ G.A := pow_mem hzA 11
  have hrz11 : G.red (z ^ 11) = z₀ ^ 11 := by
    have h1 : (⟨z ^ 11, hz11A⟩ : G.A) = ⟨z, hzA⟩ ^ 11 := Subtype.ext (by simp)
    rw [Defs_red_mem G hz11A, h1, map_pow, ← Defs_red_mem G hzA, hrz]
  have hy_eq : v / z ^ 11 = y := by rw [hv]; field_simp
  obtain ⟨hyA, hry⟩ := goodReduction_div_mem_and_red_div G hvA hz11A (by rw [hrz11]; exact pow_ne_zero _ hz₀0)
  rw [hy_eq] at hyA hry
  have hry' : G.red y = y₀ := by rw [hry, hrv, hrz11, hv₀]; field_simp
  refine ⟨G, ⟨z, hzA, ?_, ?_, ?_⟩, hzA, hyA, hrz, hry', ?_, ?_⟩
  · rw [hrz]; exact hz₀T
  · rw [hYd]; norm_num
  · rw [hYd, hrz, hY₀d]
  · intro h a ha
    have hx := algebraMap_finiteField_mem_valuationSubring w ((h.2 : F) ^ 3)
    set u : w := ⟨_, hx⟩ with hudef
    have hκz : κ h z = ((algebraMap (RatFuncClosure F) Y).comp w.subtype) u * z := (hκ h).1
    have hκ₀z : κ₀ h z₀ =
        ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp (IsLocalRing.residue w)) u * z₀ := by
      change _ = algebraMap _ Y₀ (e (IsLocalRing.residue w ⟨_, hx⟩)) * z₀
      rw [he _ hx]; exact (hκ₀ h).1
    obtain ⟨hm, hr⟩ := gaussRing_residue_equivariant H (κ h).toRingEquiv.toRingHom (RingHom.id _)
      (fun c hc => hc) (fun c => (κ h).commutes c) (κ₀ h).toRingEquiv.toRingHom
      (fun c hc => by
        change κ₀ h (algebraMap _ Y₀ (e _)) = algebraMap _ Y₀ (e _)
        rw [AlgEquiv.commutes]; rfl)
      (C (C u) * C X) (C (C (u ^ 11)) * X +
        C (C (u ^ 11)) * (((Multiplicative.toAdd h.1).val : ℕ) : Polynomial (Polynomial w)) *
          C X ^ 11)
      (by
        rw [map_mul, bivariateEval_CC, bivariateEval_C_X]
        exact hκz)
      (by
        change κ h (z ^ 11 * y) = _
        rw [map_mul, map_pow, hκz, (hκ h).2]
        simp only [map_add, map_mul, map_pow, bivariateEval_CC, bivariateEval_X,
          bivariateEval_C_X, map_natCast]
        ring)
      (by
        rw [map_mul, bivariateEval_CC, bivariateEval_C_X]
        exact hκ₀z)
      (by
        change κ₀ h (z₀ ^ 11 * y₀) = _
        rw [map_mul, map_pow, hκ₀z, (hκ₀ h).2]
        simp only [map_add, map_mul, map_pow, bivariateEval_CC, bivariateEval_X,
          bivariateEval_C_X, map_natCast]
        ring)
      a ha
    refine ⟨hm, ?_⟩
    rw [show (κ h) a = (κ h).toRingEquiv.toRingHom a from rfl, hred _ hm, hred _ ha]
    exact hr
  · intro g hgw s hs1 hs2 hsc a ha
    obtain ⟨hm, hr⟩ := gaussRing_residue_equivariant H (σ g).toRingHom
      (g : RatFuncClosure F ≃ₐ[RatFunc F] RatFuncClosure F).toRingEquiv.toRingHom (fun c hc => (hgw c).2 hc)
      (fun c => hσc g c) s.toRingHom (fun c hc => hsc c hc ((hgw c).2 hc)) (C X) X
      (by rw [bivariateEval_C_X]; exact (hσzy g).1)
      (by
        rw [bivariateEval_X]
        change σ g (z ^ 11 * y) = z ^ 11 * y
        rw [map_mul, map_pow, (hσzy g).1, (hσzy g).2])
      (by rw [bivariateEval_C_X]; exact hs1)
      (by
        rw [bivariateEval_X]
        change s (z₀ ^ 11 * y₀) = z₀ ^ 11 * y₀
        rw [map_mul, map_pow, hs1, hs2])
      a ha
    refine ⟨hm, ?_⟩
    rw [show (σ g) a = (σ g).toRingHom a from rfl, hred _ hm, hred _ ha]
    exact hr

end G
end PadicSections
