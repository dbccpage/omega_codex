import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Equivariance
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GoodReductionLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.TranscendenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.V

theorem artinSchreier_goodReduction_of_genus_of_transfer (hG : ArtinSchreierDegreeGenus) (hT : TranscendenceAndConstantTransfer) :
    ArtinSchreierGoodReduction := by
  intro p hp hp2 F _ _ _ hcard Y _ _ z y σ κ hGen w hw hzz e he t₀ ht₀ Y₀ _ _ z₀ y₀ κ₀ hFib
  let _ : Algebra (IsLocalRing.ResidueField w) Y₀ :=
    ((algebraMap (AlgebraicClosure F) Y₀).comp e.toRingHom).toAlgebra
  have hp1 : 1 < p := hp.one_lt
  set M := Fintype.card F - 1 with hM
  have hM0 : 0 < M := by
    rw [hM, hcard]
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp1
    omega
  have hMp : ¬ p ∣ M := by rw [hM, hcard]; exact prime_not_dvd_sq_sub_one hp
  have htw : HE.ratFuncVariableInClosure (F := F) ∈ w := by rw [← w.valuation_le_one_iff]; exact not_lt.1 hzz
  set tw : w := ⟨_, htw⟩ with htwdef
  set f : Polynomial w := X ^ (2 * M) + C tw * X ^ M with hf
  have : CharP (RatFuncClosure F) p := charP_of_injective_algebraMap (algebraMap F (RatFuncClosure F)).injective p
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have : IsAlgClosed (IsLocalRing.ResidueField w) :=
    IsAlgClosed.of_ringEquiv (AlgebraicClosure F) (IsLocalRing.ResidueField w) e.symm
  have : CharP (IsLocalRing.ResidueField w) p :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  obtain ⟨hYf, -, hYeq, hYgen, hσc, hσzy, -, hκ⟩ := hGen
  obtain ⟨hY₀f, -, hY₀eq, hY₀gen, hκ₀⟩ := hFib
  have hzT : Transcendental (RatFuncClosure F) z := hT.1 p hp1 (RatFuncClosure F) Y M _ z y hYf hYeq hYgen
  have hz₀T' : Transcendental (AlgebraicClosure F) z₀ :=
    hT.1 p hp1 (AlgebraicClosure F) Y₀ M t₀ z₀ y₀ hY₀f hY₀eq hY₀gen
  obtain ⟨htr, hgn⟩ := hT.2 (IsLocalRing.ResidueField w) (AlgebraicClosure F) Y₀ e z₀ y₀
  have hz₀T : Transcendental (IsLocalRing.ResidueField w) z₀ := htr hz₀T'
  have hgen₀ := hgn hY₀gen
  have hres_t : algebraMap (IsLocalRing.ResidueField w) Y₀ (IsLocalRing.residue w tw) =
      algebraMap (AlgebraicClosure F) Y₀ t₀ := by
    change algebraMap _ Y₀ (e (IsLocalRing.residue w tw)) = _
    rw [ht₀ htw]
  have hY₀eq' : y₀ ^ p - y₀ = z₀ ^ (2 * M) +
      algebraMap (IsLocalRing.ResidueField w) Y₀ (IsLocalRing.residue w tw) * z₀ ^ M := by
    rw [hres_t]; exact hY₀eq
  obtain ⟨hYF, hYd, hYg⟩ := hG p hp hp2 (RatFuncClosure F) M hM0 hMp _ Y z y hzT hYeq hYgen
  obtain ⟨hY₀F, hY₀d, hY₀g⟩ := hG p hp hp2 (IsLocalRing.ResidueField w) M hM0 hMp
    (IsLocalRing.residue w tw) Y₀ z₀ y₀ hz₀T hY₀eq' hgen₀
  have heqY : y ^ p - y = BivariateEval ((algebraMap (RatFuncClosure F) Y).comp w.subtype) z y (C f) := by
    rw [hf, bivariateEval_C_X_pow_two_mul_add]; exact hYeq
  have heqY₀ : y₀ ^ p - y₀ = BivariateEval ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp
      (IsLocalRing.residue w)) z₀ y₀ (C f) := by
    rw [hf, bivariateEval_C_X_pow_two_mul_add]; exact hY₀eq'
  have H : IsGaussReductionData w p (ArtinSchreierPolyOverRing p f) z y z₀ y₀ :=
    ⟨hp.pos, artinSchreierPolyOverRing_monic hp1 f, natDegree_artinSchreierPolyOverRing hp1 f,
      bivariateEval_artinSchreierPolyOverRing_eq_zero _ f heqY, bivariateEval_artinSchreierPolyOverRing_eq_zero _ f heqY₀, hzT, hYd, hYgen, hz₀T,
      hY₀d, hgen₀⟩
  let G : GoodRed (RatFuncClosure F) w Y Y₀ :=
    { A := CurveGaussRing H
      int_iff := algebraMap_mem_curveGaussRing_iff H
      val_surj := exists_curveGaussRing_valuation_eq_const H
      res := GaussRingResidueHom H
      res_surj := gaussRingResidueHom_surjective H
      res_eq_zero := gaussRingResidueHom_eq_zero_iff H
      res_const := fun c hc => gaussRingResidueHom_const H hc
      genus := _
      fun_F := hYF
      isFunField_reduction := hY₀F
      genus_F := hYg
      isGenus_reduction := hY₀g }
  have hred : ∀ (a : Y) (ha : a ∈ CurveGaussRing H), G.red a = GaussRingResidueHom H ⟨a, ha⟩ :=
    fun a ha => Defs_red_mem G ha
  have hzA := fst_generator_mem_curveGaussRing H
  have hyA := snd_generator_mem_curveGaussRing H
  refine ⟨G, ⟨z, hzA, ?_, ?_, ?_⟩, hzA, hyA, ?_, ?_, ?_, ?_⟩
  · rw [hred z hzA, gaussRingResidueHom_z]; exact hz₀T
  · rw [hYd]; exact hp.pos
  · rw [hYd, hred z hzA, gaussRingResidueHom_z, hY₀d]
  · rw [hred z hzA, gaussRingResidueHom_z]
  · rw [hred y hyA, gaussRingResidueHom_y]
  · intro h a ha
    have hζ := algebraMap_finiteField_mem_valuationSubring w (h.2 : F)
    obtain ⟨hm, hr⟩ := gaussRing_residue_equivariant H (κ h).toRingEquiv.toRingHom (RingHom.id _)
      (fun c hc => hc) (fun c => (κ h).commutes c) (κ₀ h).toRingEquiv.toRingHom
      (fun c hc => by
        change κ₀ h (algebraMap _ Y₀ (e _)) = algebraMap _ Y₀ (e _)
        rw [AlgEquiv.commutes]; rfl)
      (C (C ⟨_, hζ⟩) * C X) (X + (((Multiplicative.toAdd h.1).val : ℕ) :
        Polynomial (Polynomial w)))
      (by
        rw [map_mul, bivariateEval_CC, bivariateEval_C_X]
        exact (hκ h).1)
      (by
        rw [map_add, bivariateEval_X, map_natCast]
        exact (hκ h).2)
      (by
        rw [map_mul, bivariateEval_CC, bivariateEval_C_X]
        change κ₀ h z₀ = algebraMap _ Y₀ (e (IsLocalRing.residue w ⟨_, hζ⟩)) * z₀
        rw [he _ hζ]
        exact (hκ₀ h).1)
      (by
        rw [map_add, bivariateEval_X, map_natCast]
        exact (hκ₀ h).2)
      a ha
    refine ⟨hm, ?_⟩
    rw [show (κ h) a = (κ h).toRingEquiv.toRingHom a from rfl, hred _ hm, hred _ ha]
    exact hr
  · intro g hgw s hs1 hs2 hsc a ha
    obtain ⟨hm, hr⟩ := gaussRing_residue_equivariant H (σ g).toRingHom
      (g : RatFuncClosure F ≃ₐ[RatFunc F] RatFuncClosure F).toRingEquiv.toRingHom (fun c hc => (hgw c).2 hc)
      (fun c => hσc g c) s.toRingHom (fun c hc => hsc c hc ((hgw c).2 hc)) (C X) X
      (by rw [bivariateEval_C_X]; exact (hσzy g).1)
      (by rw [bivariateEval_X]; exact (hσzy g).2)
      (by rw [bivariateEval_C_X]; exact hs1)
      (by rw [bivariateEval_X]; exact hs2)
      a ha
    refine ⟨hm, ?_⟩
    rw [show (σ g) a = (σ g).toRingHom a from rfl, hred _ hm, hred _ ha]
    exact hr


theorem artinSchreier_goodReduction_of_genus (hG : ArtinSchreierDegreeGenus) : ArtinSchreierGoodReduction :=
  artinSchreier_goodReduction_of_genus_of_transfer hG transcendence_and_constant_transfer

end G
end PadicSections
