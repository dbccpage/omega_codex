import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PicardMap
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SpanOfFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SeparatingElement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DualBasis
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.IntegralPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.EffectiveDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.GenusLemmas

namespace PadicSections.G.LtL_X1_Pi

open PadicSections.B PadicSections.G.ConstantExtensionPicardMap

theorem deg_one_sum {k F : Type} [Field k] [Field F] [Algebra k F] (h1 : ∀ V : HPlace k F, V.deg = 1)
    (D : HDiv k F) : D.deg = D.sum fun _ n => n := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [h1 V]; simp

theorem eff_zero {k F : Type} [Field k] [Field F] [Algebra k F] (h1 : ∀ V : HPlace k F, V.deg = 1)
    (P : HDiv k F) (hP : ∀ V, 0 ≤ P V) (h0 : P.deg = 0) : P = 0 := by
  classical
  rw [deg_one_sum h1, Finsupp.sum] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun V _ => hP V).mp h0
  ext V
  by_cases hV : V ∈ P.support
  · exact this V hV
  · simpa using hV

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L] [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L)
  (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
  (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))

include hF hL hE hc in
theorem deg_map (D : HDiv κ F) :
    HDiv.deg (K := K) (F := L) (Finsupp.mapDomain (psi (L := L) hF hE hc) D) = D.deg := by
  have h1F := (PadicSections.V.CBaseT_base κ F hF).2.2.2.2.2.1
  have h1L := (PadicSections.V.CBaseT_base K L hL).2.2.2.2.2.1
  rw [deg_one_sum h1F, deg_one_sum h1L]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

include hL in
theorem phi_inj : Function.Injective (phi (L := L) hF hE hc) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
  rw [phi_mk, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨g, hg0, hgD⟩ := hx
  have hBL := PadicSections.V.CBaseT_base K L hL
  have hBF := PadicSections.V.CBaseT_base κ F hF
  have hpoles : ∀ W' : HPlace K L, 1 < W'.1.valuation g → ∃ W : HPlace κ F, W'.1.comap (algebraMap F L) = W.1 := by
    intro W' hW'
    by_contra hno
    push Not at hno
    have hV : W' ∉ Set.range (psi (L := L) hF hE hc) := fun ⟨W, hW⟩ => hno W (hW ▸ psi_spec hF hE hc W)
    obtain ⟨t', ht'⟩ := hBL.2.1 W'
    rw [hgD W' t' ht', Finsupp.mapDomain_of_notMem_range _ _ hV, zpow_zero] at hW'
    exact lt_irrefl _ hW'
  have hspan := PadicSections.G.LocalCurveModels.poleCombinationSpan_of_hypotheses PadicSections.G.LocalCurveModels.existsSeparatingTranscendental_holds PadicSections.G.LocalCurveModels.integralMultiplierIntoSpan_holds PadicSections.G.LocalCurveModels.poleClearingMultiplier_holds
    κ F K L inferInstance inferInstance hF hL hE hc g hpoles
  let _ : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
  obtain ⟨n, b, z, hb, rfl⟩ := PadicSections.V.exists_eq_sum_linearIndependent_const_mul (k := κ) hspan
  have hz : ∀ (W : HPlace κ F) (t : F), IsUnif W t → ∀ i, W.1.valuation (z i) ≤ W.1.valuation t ^ D W := by
    intro W t ht i
    have h2 := PadicSections.G.LocalCurveModels.valuationOfIndependentSum_holds κ F K L inferInstance hF hc n b z hb W (psi hF hE hc W)
      (psi_spec hF hE hc W) (t ^ D W)
    rw [map_zpow₀] at h2
    have hle := (h2.mp (by
      rw [map_zpow₀, hgD _ _ (psi_unif hF hE hc W ht), Finsupp.mapDomain_apply_of_injective (psi_inj hF hE hc)])) i
    rwa [map_zpow₀] at hle
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (by simp [h])
  obtain ⟨E, hEd⟩ := hBF.2.2.1 (z j) hj
  have hDE : ∀ W, D W ≤ E W := by
    intro W
    obtain ⟨t, ht⟩ := hBF.2.1 W
    have := hz W t ht j
    rw [hEd W t ht] at this
    exact (PadicSections.G.LocalCurveModels.valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).mp this
  have hdE : E.deg = 0 := PadicSections.G.ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ κ F hF E ⟨z j, hj, hEd⟩
  have hdD : D.deg = 0 := by
    rw [← deg_map hF hL hE hc D]
    exact PadicSections.G.ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ K L hL _ ⟨_, hg0, hgD⟩
  have hEDz : E - D = 0 := eff_zero hBF.2.2.2.2.2.1 (E - D) (fun W => by simp [hDE W])
    (by have h := (degHom κ F).map_sub E D; change (E - D).deg = E.deg - D.deg at h; rw [h, hdE, hdD, sub_zero])
  have : D = E := (sub_eq_zero.mp hEDz).symm
  rw [this]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨z j, hj, hEd⟩

end PadicSections.G.LtL_X1_Pi
