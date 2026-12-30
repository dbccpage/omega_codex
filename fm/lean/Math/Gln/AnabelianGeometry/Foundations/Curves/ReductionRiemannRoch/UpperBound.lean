import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.PoleDivisorSpace
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.V Classical

namespace ReductionGenusDegreeSum

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem genus_eq {g g' : ℤ} (hg : IsGenus κ F g) (hg' : IsGenus κ F g') : g = g' := by
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', hD'⟩ := hg'.2
  have h1 := (hg'.1 D).2
  have h2 := (hg.1 D').2
  omega

theorem deg_sum (hdeg1 : ∀ V : HPlace κ F, V.deg = 1) (X : Finset (HPlace κ F)) :
    (∑ x ∈ X, Finsupp.single x (1 : ℤ) : HDiv κ F).deg = X.card := by
  induction X using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, divisor_deg_add₈, divisor_deg_single_one₃ a (hdeg1 a), ih,
      Finset.card_insert_of_notMem ha]
    push_cast; ring

end ReductionGenusDegreeSum


open ReductionGenusDegreeSum in
theorem grdNineBUp_holds : EvaluationOntoFinitePlaces := by
  intro κ F _ _ _ hac hff gF hgF t ht X
  have : IsAlgClosed κ := hac
  obtain ⟨⟨D, hD⟩, hD2⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds κ F hff t ht
  obtain ⟨hfd, hdegP⟩ := hD2 D hD
  obtain ⟨⟨g0, hg0⟩, hunif, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base κ F hff
  have hgg : gF = g0 := genus_eq hgF hg0
  have ht0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hdpos : 0 < Module.finrank (IntermediateField.adjoin κ {t}) F := Module.finrank_pos
  refine ⟨2 * g0 + X.card, fun N hN => ?_⟩
  set d := Module.finrank (IntermediateField.adjoin κ {t}) F with hd
  set E : HDiv κ F := (N : ℤ) • DivisorPolePart₂ D with hE
  set EX : HDiv κ F := E - ∑ x ∈ X, Finsupp.single x (1 : ℤ) with hEX
  have hdegE : E.deg = N * d := by rw [hE, divisor_deg_zsmul₅, ← hdegP]
  have hdegEX : EX.deg = N * d - X.card := by rw [hEX, divisor_deg_sub₈, hdegE, deg_sum hdeg1]
  have hNd : (N : ℤ) ≤ N * d := by
    have : (1 : ℤ) ≤ d := by exact_mod_cast hdpos
    nlinarith
  have hN' : (2 * g0 + X.card : ℤ) ≤ N := by exact_mod_cast hN
  have hrE := PadicSections.G.riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemann_roch_any_char hff g0 hg0 E (by rw [hdegE]; linarith)
  have hrEX := PadicSections.G.riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemann_roch_any_char hff g0 hg0 EX (by rw [hdegEX]; linarith)
  have hS : ∀ f, f ∈ LSp E ↔ f ∈ integralFunctionsBoundedPole (κ := κ) t N := fun f =>
    ⟨fun h => (PoleDivisorRiemannRochSpace.mem_integralFunctionsBoundedPole_iff hunif ht0 hD N f).2 (inL_of_mem_LSp₂ h),
     fun h => Submodule.subset_span ((PoleDivisorRiemannRochSpace.mem_integralFunctionsBoundedPole_iff hunif ht0 hD N f).1 h)⟩
  have hin1 : ∀ x : HPlace κ F, t ∈ x.1 → ∀ f : LSp E, (f : F) ∈ x.ring := fun x hx f =>
    PoleDivisorRiemannRochSpace.mem_of_int x.1 x.2.1 hx ((hS f).1 f.2).1
  have hin2 : ∀ x : HPlace κ F, t ∉ x.1 → ∀ f : LSp E, (f : F) * t⁻¹ ^ N ∈ x.ring := fun x hx f =>
    PoleDivisorRiemannRochSpace.mem_of_int x.1 x.2.1 ((x.1.mem_or_inv_mem t).resolve_left hx) ((hS f).1 f.2).2
  set ev : HPlace κ F → (LSp E →ₗ[κ] κ) := fun x =>
    if h : t ∈ x.1 then
      (GrdNineBUpVal.placeValueLinearMap x (hdeg1 x)).comp (LinearMap.codRestrict x.ring (LSp E).subtype (hin1 x h))
    else
      (GrdNineBUpVal.placeValueLinearMap x (hdeg1 x)).comp (LinearMap.codRestrict x.ring
        ((LinearMap.mulRight κ (t⁻¹ ^ N)).comp (LSp E).subtype) (hin2 x h)) with hev
  have hev1 : ∀ x (h : t ∈ x.1) (f : LSp E), ev x f = GrdNineBUpVal.val x (f : F) := by
    intro x h f; rw [hev]; simp only [dif_pos h]; rfl
  have hev2 : ∀ x (h : t ∉ x.1) (f : LSp E), ev x f = GrdNineBUpVal.val x ((f : F) * t⁻¹ ^ N) := by
    intro x h f; rw [hev]; simp only [dif_neg h]; rfl
  have hfinv : ∀ x : HPlace κ F, (∃ c, HasValueAtPlace x t c) ↔ t ∈ x.1 := fun x =>
    ⟨fun ⟨c, hc⟩ => by
      have h1 : t - algebraMap κ F c ∈ x.1 := (x.1.valuation_le_one_iff _).1 hc.le
      have := add_mem h1 (x.2.1 c)
      simpa using this,
     fun h => GrdNineBUpVal.exists_val x (hdeg1 x) h⟩
  have : FiniteDimensional κ (LSp E) := (hg0.1 E).1
  refine ⟨LSp E, ev, hS, this, ?_, ?_, ?_⟩
  · rw [hrE, hdegE, hgg]; linarith
  · intro x _ f
    refine ⟨fun hfin => ?_, fun hnf => ?_⟩
    · have h := (hfinv x).1 hfin
      rw [hev1 x h f]
      exact GrdNineBUpVal.val_spec x (hdeg1 x) (hin1 x h f)
    · have h : t ∉ x.1 := fun h => hnf ((hfinv x).2 h)
      rw [hev2 x h f]
      exact GrdNineBUpVal.val_spec x (hdeg1 x) (hin2 x h f)
  · intro a
    let J : LSp E →ₗ[κ] (X → κ) := LinearMap.pi (fun x : X => ev x)
    have hJ : ∀ f (x : X), J f x = ev x f := fun _ _ => rfl
    have hEV : ∀ V, E V = (N : ℤ) * max (-(D V)) 0 := by
      intro V; simp [hE, DivisorPolePart₂, Finsupp.mapRange_apply]
    have hEXV : ∀ V, EX V = E V - if V ∈ X then 1 else 0 := by
      intro V; simp [hEX, Finsupp.single_apply]
    have hker : ∀ f : LSp E, J f = 0 → (f : F) ∈ LSp EX := by
      intro f hf
      apply Submodule.subset_span
      intro V u hu
      have hfE := inL_of_mem_LSp₂ f.2 V u hu
      have h2 : V.1.valuation t = V.1.valuation u ^ D V := hD V u hu
      by_cases hVX : V ∈ X
      · have hv0 : ev V f = 0 := by
          have := congrFun hf ⟨V, hVX⟩
          rwa [hJ] at this
        rw [hEXV, if_pos hVX]
        by_cases htV : t ∈ V.1
        · have hDn : 0 ≤ D V := (valuation_uniformizer_zpow_le_iff₃ V hu (D V) 0).1 (by
            rw [zpow_zero, ← h2]; exact (V.1.valuation_le_one_iff t).2 htV)
          have hsp := GrdNineBUpVal.val_spec V (hdeg1 V) (hin1 V htV f)
          rw [← hev1 V htV f, hv0] at hsp
          unfold HasValueAtPlace at hsp
          rw [map_zero, sub_zero] at hsp
          rw [hEV, max_eq_right (by omega), mul_zero, zero_sub, neg_neg, zpow_one]
          exact hu.2 _ hsp
        · have hDneg : D V < 0 := by
            by_contra hc
            apply htV
            rw [← V.1.valuation_le_one_iff, h2]
            have := (valuation_uniformizer_zpow_le_iff₃ V hu (D V) 0).2 (by omega)
            rwa [zpow_zero] at this
          have hsp := GrdNineBUpVal.val_spec V (hdeg1 V) (hin2 V htV f)
          rw [← hev2 V htV f, hv0] at hsp
          unfold HasValueAtPlace at hsp
          rw [map_zero, sub_zero] at hsp
          have hle := hu.2 _ hsp
          rw [hEV, max_eq_left (by omega)]
          have e : (f : F) = ((f : F) * t⁻¹ ^ N) * t ^ N := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
          have hvu0 : V.1.valuation u ≠ 0 := (zero_lt_valuation_of_isUnif V hu).ne'
          calc V.1.valuation (f : F)
              = V.1.valuation ((f : F) * t⁻¹ ^ N) * V.1.valuation t ^ N := by
                conv_lhs => rw [e]
                rw [map_mul, map_pow]
            _ ≤ V.1.valuation u * V.1.valuation t ^ N := mul_le_mul' hle le_rfl
            _ = V.1.valuation u ^ (-((N : ℤ) * -(D V) - 1)) := by
                rw [h2, ← zpow_natCast, ← zpow_mul,
                  show (-((N : ℤ) * -(D V) - 1)) = 1 + D V * N by ring, zpow_add₀ hvu0, zpow_one]
      · rw [hEXV, if_neg hVX, sub_zero]; exact hfE
    have : FiniteDimensional κ (LSp EX) := (hg0.1 EX).1
    have hk : Module.finrank κ (LinearMap.ker J) ≤ Module.finrank κ (LSp EX) := by
      rw [← Submodule.finrank_map_subtype_eq (LSp E) (LinearMap.ker J)]
      apply Submodule.finrank_mono
      rintro _ ⟨f, hf, rfl⟩
      exact hker f hf
    have hrn := LinearMap.finrank_range_add_finrank_ker J
    have hcard : Module.finrank κ (X → κ) = X.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hle : Module.finrank κ (LinearMap.range J) ≤ X.card := hcard ▸ Submodule.finrank_le _
    have heq : Module.finrank κ (LinearMap.range J) = Module.finrank κ (X → κ) := by
      rw [hcard]
      apply le_antisymm hle
      have h1 : (Module.finrank κ (LinearMap.range J) : ℤ) + Module.finrank κ (LinearMap.ker J) =
          Module.finrank κ (LSp E) := by exact_mod_cast hrn
      have h2 : (Module.finrank κ (LinearMap.ker J) : ℤ) ≤ Module.finrank κ (LSp EX) := by
        exact_mod_cast hk
      have h3 : (X.card : ℤ) ≤ Module.finrank κ (LinearMap.range J) := by
        rw [hrE, hdegE] at h1; rw [hrEX, hdegEX] at h2; linarith
      exact_mod_cast h3
    have htop := Submodule.eq_top_of_finrank_eq heq
    obtain ⟨f, hf⟩ := (LinearMap.range_eq_top.1 htop) (fun x : X => a x)
    refine ⟨f, fun x hx => ?_⟩
    have := congrFun hf ⟨x, hx⟩
    rwa [hJ] at this

end G
end PadicSections
