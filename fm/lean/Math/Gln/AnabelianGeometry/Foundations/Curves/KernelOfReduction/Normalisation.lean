import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.NormalisationStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

theorem discProductNormalization_of_reductionOfUnits (hUn : Api_RedUnit5G.{0}) (hBase : CurveBasicProperties.{0}) : DiscProductNormalization := by
  intro E _ O F _ _ Fb _ _ hC hP G hN h g P0 hP0 m n Q m' n' A B W hQ hQr hAB f hf0 hfD
  classical
  obtain ⟨hEac, -, -, hRac, -⟩ := id hC
  obtain ⟨-, -, -, -, -, hallE, -⟩ := hBase E F G.fun_F
  obtain ⟨-, -, -, hL0, -, -, -⟩ := hBase _ Fb G.isFunField_reduction
  have hredPt : ∀ (V : HPlace E F) (hV : V.deg = 1) (W' : HPlace (IsLocalRing.ResidueField O) Fb),
      G.RedAt V W' → G.redPt2 h V hV = W' := fun V hV W' hW =>
    (h V hV).2 _ _ (h V hV).1.choose_spec.1 hW
  obtain ⟨c, hc⟩ := G.val_surj f
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hf0 hc
  have hvc : G.A.valuation (algebraMap E F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc0)
  have hf1v : G.A.valuation (algebraMap E F c⁻¹ * f) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, hc, inv_mul_cancel₀ hvc]
  have hf1A : algebraMap E F c⁻¹ * f ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, hf1v]
  have hf1D := isDivOf_mul_add₄ (isDivOf_algebraMap_zero₂ (F := F) (inv_ne_zero hc0)) hfD
  rw [zero_add] at hf1D
  have hRD := hUn E O F Fb hC hP G hN h _ _ hf1A hf1v hf1D (fun V _ => hallE V)
  have e1 : ∀ a, G.redDiv2 h (n a • ∑ i, (Finsupp.single (Q a i) (1 : ℤ) -
      Finsupp.single (P0 i) 1)) = 0 := fun a => by
    rw [map_zsmul, map_sum, Finset.sum_eq_zero (fun i _ => by
      rw [map_sub, redDiv_single_of_deg_eq_one G h _ (hQ a i), redDiv_single_of_deg_eq_one G h _ (hP0 i),
        hredPt _ _ _ (hQr a i), sub_self]), smul_zero]
  have e2 : ∀ j, G.redDiv2 h (n' j • (Finsupp.single (A j) (1 : ℤ) -
      Finsupp.single (B j) 1)) = 0 := fun j => by
    rw [map_zsmul, map_sub, redDiv_single_of_deg_eq_one G h _ (hAB j).1,
      redDiv_single_of_deg_eq_one G h _ (hAB j).2.1, hredPt _ _ _ (hAB j).2.2.1,
      hredPt _ _ _ (hAB j).2.2.2, sub_self, smul_zero]
  rw [map_add, map_sum, map_sum, Finset.sum_eq_zero (fun a _ => e1 a),
    Finset.sum_eq_zero (fun j _ => e2 j), add_zero] at hRD
  have hr0 : G.red (algebraMap E F c⁻¹ * f) ≠ 0 := by
    rw [Defs_red_mem G hf1A]
    intro h0
    have h1 := (G.res_eq_zero _).1 h0
    change G.A.valuation (algebraMap E F c⁻¹ * f) < 1 at h1
    rw [hf1v] at h1
    exact lt_irrefl _ h1
  have hnn0 : ∀ W' : HPlace (IsLocalRing.ResidueField O) Fb,
      0 ≤ (0 : HDiv (IsLocalRing.ResidueField O) Fb) W' := fun W' => by simp
  have hL : G.red (algebraMap E F c⁻¹ * f) ∈ LSp (0 : HDiv (IsLocalRing.ResidueField O) Fb) :=
    Submodule.subset_span (inL_of_isDivOf_of_add_nonneg hRD (fun W' => by simp))
  have h1 : (⟨1, Submodule.subset_span (inL_one_of_nonneg hnn0)⟩ :
      LSp (0 : HDiv (IsLocalRing.ResidueField O) Fb)) ≠ 0 := by
    intro h0; exact one_ne_zero (congrArg Subtype.val h0)
  obtain ⟨γ, hγ⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hL0 ⟨_, hL⟩
  have hγ' : G.red (algebraMap E F c⁻¹ * f) = algebraMap (IsLocalRing.ResidueField O) Fb γ := by
    have h2 := congrArg Subtype.val hγ
    simp only [SetLike.val_smul] at h2
    rw [← h2, Algebra.smul_def, mul_one]
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [map_zero] at hγ'; exact hr0 hγ'
  obtain ⟨γ0, rfl⟩ := IsLocalRing.residue_surjective γ
  have hu : IsUnit γ0 := by
    by_contra hnu
    apply hγ0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).2 hnu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hwA : algebraMap E F (w : E) ∈ G.A := (G.int_iff _).2 w.2
  have hred : G.red (algebraMap E F (w : E) * (algebraMap E F c⁻¹ * f)) = 1 := by
    rw [goodRed_red_mul_eq_mul G hwA hf1A, hγ', CPGapP_red_constG G w.2, ← map_mul, ← map_mul,
      mul_comm, hw, map_one, map_one]
  have hw0 : (w : E) ≠ 0 := by
    intro h0
    have h2 : w = 0 := Subtype.ext h0
    rw [h2, mul_zero] at hw
    exact zero_ne_one hw
  have e3 : algebraMap E F (c⁻¹ * (w : E)) * f = algebraMap E F (w : E) * (algebraMap E F c⁻¹ * f) := by
    rw [map_mul]; ring
  have hmem : algebraMap E F (w : E) * (algebraMap E F c⁻¹ * f) ∈ G.A := G.A.mul_mem _ _ hwA hf1A
  refine ⟨c⁻¹ * (w : E), mul_ne_zero (inv_ne_zero hc0) hw0, ?_, ?_, ?_⟩
  · rw [e3]; exact hmem
  · rw [e3]; exact valuation_eq_one_of_red_ne_zero G hmem (by rw [hred]; exact one_ne_zero)
  · rw [e3]; exact hred

end V
end G
end PadicSections
