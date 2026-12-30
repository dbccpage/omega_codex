import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.LowerBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.PlacesInBothCharts

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.K PadicSections.K.RiemannRochSubspace₂ PadicSections.K.HyperellipticPlacesAtInfinity PadicSections.K.HyperellipticInfinityDivisor PadicSections.K.HyperellipticFunctionSpace PadicSections.K.HyperellipticFunctionBounds Classical

theorem exists_ne_zero_inL_of_genus_le_deg {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (f : K[X]) (g : ℕ) (Cu : KCurve K F f) (hs : KSmooth f g) (D : PadicSections.B.HDiv K F)
    (hD : (g : ℤ) ≤ PadicSections.B.HDiv.deg D) : ∃ h : F, h ≠ 0 ∧ PadicSections.B.InL D h := by
  have hPt := placeAtSomeChartPoint_holds.{0}
  have hOn := placePointOnCurve_holds.{0}
  have hUniq := curvePointPlaceUnique_holds.{0}
  have hUn := hyperellipticUniformizers_holds.{0}
  have hDeg1 := hyperellipticPlaceDegreeOne_holds.{0}
  have hDiv := hyperellipticDivisorExistsUnique_holds.{0}
  have hDeg0 := hyperellipticPrincipalDegreeZero_holds.{0}
  have hdeg : ∀ V : PadicSections.B.HPlace K F, V.deg = 1 := hDeg1 K F f g Cu hs
  let isA : PadicSections.B.HPlace K F → Prop := fun V => ∃ a b : K, Cu.IsFirstChartPoint V a b
  let S : Finset (PadicSections.B.HPlace K F) := D.support.filter (fun V => 0 < D V ∧ isA V)
  let aV : PadicSections.B.HPlace K F → K := fun V => if h : isA V then h.choose else 0
  let nV : PadicSections.B.HPlace K F → ℕ := fun V => (D V).toNat
  have hP0 : Pp S aV nV ≠ 0 := linearFactorProd_ne_zero S aV nV
  have hPx : aeval Cu.x (Pp S aV nV) ≠ 0 := fun h => hP0 (HyperellipticPolynomialBound.tr_inj Cu h)
  obtain ⟨DQ, hDQ⟩ := (hDiv K F f g Cu hs (aeval Cu.x (Pp S aV nV))⁻¹ (inv_ne_zero hPx)).1
  have hDQ0 : PadicSections.B.HDiv.deg DQ = 0 := hDeg0 K F f g Cu hs _ DQ (inv_ne_zero hPx) hDQ
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ∑ V ∈ S, nV V := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = s + ∑ V ∈ D.support, (D V).natAbs := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = r + (g + 1) := ⟨_, rfl⟩
  have hsq := hs.2.2.1
  have hfdeg : 0 < f.natDegree := by rcases hs.2.2.2 with h | h <;> omega
  have hWf : Module.finrank K (LinearMap.range (phi Cu (aeval Cu.x (Pp S aV nV))⁻¹ (m + 1) (r + 1)))
      = (m + 1) + (r + 1) := phi_finrank Cu hsq hfdeg (inv_ne_zero hPx) _ _
  have hWfd : FiniteDimensional K
      (LinearMap.range (phi Cu (aeval Cu.x (Pp S aV nV))⁻¹ (m + 1) (r + 1))) := inferInstance
  have hWE := phi_le hPt hOn hUn Cu hs hDQ (DivisorAtInfinity Cu g m) (divisorAtInfinity_nonneg Cu g m) m r hm
      (fun V w hw => mul_le_divisorAtInfinity hOn hUniq Cu hs m V hw)
  have habs : ∀ V, (D V).natAbs ≤ ∑ V ∈ D.support, (D V).natAbs := by
    intro V
    by_cases hV : V ∈ D.support
    · exact Finset.single_le_sum (f := fun V => (D V).natAbs) (fun _ _ => Nat.zero_le _) hV
    · rw [Finsupp.notMem_support_iff.1 hV]
      simp
  have hle : ∀ V, D V ≤ (DivisorAtInfinity Cu g m - DQ) V := by
    intro V
    obtain ⟨t, ht⟩ := unif_exists hPt hUn Cu hs V
    rw [Finsupp.sub_apply]
    have hM0 := divisorAtInfinity_nonneg Cu g m V
    rcases hPt K F f g Cu hs V with ⟨a, b, hab⟩ | ⟨w, hw⟩
    · have hfin : DQ V ≤ 0 := by
        have := ord_inv_le_neg_of_valuation_le V ht hPx hDQ (k := 0)
          (by rw [zpow_zero]; exact P_fin Cu V hab (Pp S aV nV))
        omega
      by_cases hS : V ∈ S
      · have hA : isA V := ⟨a, b, hab⟩
        have hspec : Cu.IsFirstChartPoint V (aV V) hA.choose_spec.choose := by
          simp only [aV, dif_pos hA]
          exact hA.choose_spec.choose_spec
        have h1 := ord_inv_le_neg_of_valuation_le V ht hPx hDQ (P_pos Cu S aV nV hS V hspec ht)
        have hDpos : 0 < D V := (Finset.mem_filter.1 hS).2.1
        have h2 : ((nV V : ℕ) : ℤ) = D V := Int.toNat_of_nonneg hDpos.le
        omega
      · have h2 : D V ≤ 0 := by
          by_contra hc
          push Not at hc
          exact hS (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hc.ne', hc, a, b, hab⟩)
        omega
    · have h1 := ord_inv_le_neg_of_valuation_le V ht hPx hDQ
        (P_inf hOn hUn Cu hs V hw ht (Pp S aV nV) s (hsdef ▸ linearFactorProduct_natDegree_le S aV nV))
      have h2 := mul_le_divisorAtInfinity hOn hUniq Cu hs m V hw
      have h3 := habs V
      have hDabs : D V ≤ ((D V).natAbs : ℤ) := Int.le_natAbs
      have hee : ee w = 1 ∨ ee w = 2 := by
        unfold ee
        split_ifs <;> simp
      rcases hee with he | he <;> rw [he] at h1 h2 <;> push_cast at h1 h2 <;> omega
  have hdegE : PadicSections.B.HDiv.deg (DivisorAtInfinity Cu g m - DQ) ≤ 2 * m := by
    rw [RiemannRochDimensionChain.deg_sub, hDQ0, sub_zero]
    exact deg_divisorAtInfinity_le hdeg Cu g m
  have hnn : 0 ≤ PadicSections.B.HDiv.deg (DivisorAtInfinity Cu g m - DQ) - PadicSections.B.HDiv.deg D := by
    rw [← RiemannRochDimensionChain.deg_sub]
    exact deg_nonneg _ fun V => by rw [Finsupp.sub_apply]; linarith [hle V]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, PadicSections.B.HDiv.deg (DivisorAtInfinity Cu g m - DQ) - PadicSections.B.HDiv.deg D = n :=
    ⟨_, (Int.toNat_of_nonneg hnn).symm⟩
  have hch := RiemannRochDimensionChain.chain hdeg D n _ _ hWfd hle hn hWE
  rw [hWf] at hch
  have hpos : 0 < Module.finrank K
      (LinearMap.range (phi Cu (aeval Cu.x (Pp S aV nV))⁻¹ (m + 1) (r + 1)) ⊓ RiemannRochSpace₃ D :
        Submodule K F) := by
    have : (n : ℤ) ≤ 2 * m - g := by omega
    omega
  have hne : (LinearMap.range (phi Cu (aeval Cu.x (Pp S aV nV))⁻¹ (m + 1) (r + 1)) ⊓ RiemannRochSpace₃ D :
      Submodule K F) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨h, hh0, hh.2⟩


theorem exists_effective_sub_mem_principal_of_le_deg {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (D : B.HDiv K F)
    (hD : (g : ℤ) ≤ B.HDiv.deg D) : ∃ E : B.HDiv K F, (∀ V, 0 ≤ E V) ∧ D - E ∈ B.Prin K F := by
  obtain ⟨h, hh0, hL⟩ := exists_ne_zero_inL_of_genus_le_deg f g C hs D hD
  obtain ⟨Dh, hDh⟩ := (hyperellipticDivisorExistsUnique_holds.{0} K F f g C hs h hh0).1
  refine ⟨D + Dh, fun V => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_isUnif_of_smooth placeAtSomeChartPoint_holds.{0} hyperellipticUniformizers_holds.{0} C hs V
    have h1 := hL V t ht
    rw [hDh V t ht] at h1
    have h0 : 0 < V.1.valuation t := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact uniformizer_ne_zero₈ V ht
    have h2 := (zpow_right_strictAnti₀ h0 ht.1).le_iff_ge.1 h1
    simp only [Finsupp.coe_add, Pi.add_apply]
    linarith
  · have : D - (D + Dh) = -Dh := by abel
    rw [this]
    exact (B.Prin K F).neg_mem ⟨h, hh0, hDh⟩

end H
end PadicSections

end
