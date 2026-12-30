import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GaussRingValueGroup

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.V

theorem gaussRing_good_reduction {K : Type} [Field K] {w : ValuationSubring K} {Y : Type} [Field Y]
    [Algebra K Y] {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
    {p : ℕ} {Φ : Polynomial (Polynomial w)} {z y : Y} {z₀ y₀ : Y₀}
    (H : IsGaussReductionData w p Φ z y z₀ y₀) (g : ℤ) (hF : IsFunField K Y)
    (hF₀ : IsFunField (IsLocalRing.ResidueField w) Y₀) (hg : IsGenus K Y g)
    (hg₀ : IsGenus (IsLocalRing.ResidueField w) Y₀ g) :
    ∃ G : GoodRed K w Y Y₀, G.NoDefect ∧ G.A = CurveGaussRing H ∧
      (∀ (a : Y) (ha : a ∈ CurveGaussRing H), G.red a = GaussRingResidueHom H ⟨a, ha⟩) ∧
      z ∈ G.A ∧ y ∈ G.A ∧ G.red z = z₀ ∧ G.red y = y₀ := by
  let G : GoodRed K w Y Y₀ :=
    { A := CurveGaussRing H
      int_iff := algebraMap_mem_curveGaussRing_iff H
      val_surj := exists_curveGaussRing_valuation_eq_const H
      res := GaussRingResidueHom H
      res_surj := gaussRingResidueHom_surjective H
      res_eq_zero := gaussRingResidueHom_eq_zero_iff H
      res_const := fun c hc => gaussRingResidueHom_const H hc
      genus := g
      fun_F := hF
      isFunField_reduction := hF₀
      genus_F := hg
      isGenus_reduction := hg₀ }
  have hred : ∀ (a : Y) (ha : a ∈ CurveGaussRing H), G.red a = GaussRingResidueHom H ⟨a, ha⟩ :=
    fun a ha => Defs_red_mem G ha
  have hzA := fst_generator_mem_curveGaussRing H
  have hyA := snd_generator_mem_curveGaussRing H
  refine ⟨G, ⟨z, hzA, ?_, ?_, ?_⟩, rfl, hred, hzA, hyA, ?_, ?_⟩
  · rw [hred z hzA, gaussRingResidueHom_z]; exact H.2.2.2.2.2.2.2.2.1
  · rw [H.2.2.2.2.2.2.1]; exact H.1
  · rw [H.2.2.2.2.2.2.1, hred z hzA, gaussRingResidueHom_z, H.2.2.2.2.2.2.2.2.2.1]
  · rw [hred z hzA, gaussRingResidueHom_z]
  · rw [hred y hyA, gaussRingResidueHom_y]

end G
end PadicSections
