import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Classes
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Reduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Inverses
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem logProductPowerNormalUnitForm_of (hN3 : N3) (hL3 : L3) (hD : PolarSeriesDecomposition) (hC : NormalFormsFromLogarithms) : LogProductPowerNormalUnitForm := by
  intro l f r r' _ k ρ R _ P S S' W n w hw hS
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have Q₀ := PTs_QlW W hL3 (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) forall_const_mem_rationalSeriesSubring
  have hwP : ∀ i, w i ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := fun i j m j' n' => ((hw i).2 j m).2 j' n'
  have hloP : ∀ i, lo l (w i) ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := fun i => by
    rw [padicLog_coe_subring W.C _ _ (integer_image_mem_of_const_mem W _ forall_const_mem_rationalSeriesSubring) hN3 Q₀ ⟨w i, hwP i⟩ (lt_of_le_of_lt (hw i).1 hρ1)]
    exact (lo l (⟨w i, hwP i⟩ : CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S))).2
  have hZP : ∑ i, W.C.h (lo l (w i)) ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) :=
    Subring.sum_mem _ fun i _ => h_mem_coeffSubringSeries W.C _ _ (integer_image_mem_of_const_mem W _ forall_const_mem_rationalSeriesSubring) (hloP i)
  have hZh : W.C.h (∑ i, W.C.h (lo l (w i))) = ∑ i, W.C.h (lo l (w i)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => splitting_h_h W.C _
  have hco : ∀ j m, W.C.co (∑ i, W.C.h (lo l (w i))) j m = ∑ i, W.C.co (W.C.h (lo l (w i))) j m := by
    intro j m; rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  have hS' : ∀ j m, S.C.h (W.C.co (∑ i, W.C.h (lo l (w i))) j m) = 0 := by
    intro j m
    rcases le_or_gt 0 m with hm | hm
    · rw [hco, Finset.sum_eq_zero (fun i _ => (coeff_h_eq_zero_and_po_eq_zero W.C _).1 j m hm), map_zero]
    · have h := hS (j, (-m - 1).toNat)
      have e : m = -((((-m - 1).toNat : ℕ) : ℤ) + 1) := by omega
      rw [hco, e]
      simpa [DoubleSeries.la, po] using h
  obtain ⟨Z₁, Z₂, h1, h2, hh1, hh2, hZ, _, _⟩ := hD l f r r' k ρ R P S S' W _ hZP hZh hS'
  exact hC l f r r' k ρ R P S S' W n w Z₁ Z₂ (fun i => ⟨(hw i).1, hwP i⟩) h1 h2 hh1 hh2 hZ
theorem productPowerUnitFactorisation_holds (hN1 : N1) (hN3 : N3) (hL3 : L3) : ProductPowerUnitFactorisation :=
  productPowerUnitFactorisation_of rationalUnitInverses_holds (logProductPowerNormalUnitForm_of hN3 hL3 polarSeriesDecomposition_holds (normalFormsFromLogarithms_of hN1 hN3 hL3))
end PadicSections.G.LocalCurveModels.Q
