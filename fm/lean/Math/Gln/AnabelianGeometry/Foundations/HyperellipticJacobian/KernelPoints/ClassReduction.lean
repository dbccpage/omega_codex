import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem valuation_pos_of_isUnif₃ (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) :
    0 < V.1.valuation t := zero_lt_iff.2 (PadicSections.B.Voc_unif_ne_zero V ht)

theorem divisor_deg_eq_sum_of_deg_one (hd : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (D : PadicSections.B.HDiv K F) :
    PadicSections.B.HDiv.deg D = D.sum (fun _ n => n) := by
  unfold PadicSections.B.HDiv.deg
  exact Finsupp.sum_congr (fun V _ => by rw [hd V]; simp)

theorem deg_mapDomain_eq_deg {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    (hd : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (hd' : ∀ V : PadicSections.B.HPlace K' F', V.deg = 1)
    (W : PadicSections.B.HPlace K F → PadicSections.B.HPlace K' F') (D : PadicSections.B.HDiv K F) :
    PadicSections.B.HDiv.deg (Finsupp.mapDomain W D) = PadicSections.B.HDiv.deg D := by
  rw [divisor_deg_eq_sum_of_deg_one hd, divisor_deg_eq_sum_of_deg_one hd']
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem nonneg_div_add_of_inL (hu : ∀ V : PadicSections.B.HPlace K F, ∃ t, PadicSections.B.IsUnif V t) {h : F}
    {Dh D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h Dh) (hL : PadicSections.B.InL D h) : 0 ≤ Dh + D := by
  rw [Finsupp.le_def]
  intro V
  obtain ⟨t, ht⟩ := hu V
  have h1 := hL V t ht
  rw [hD V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₃ V ht) ht.1] at h1
  show (0 : ℤ) ≤ Dh V + D V
  omega

theorem isDivOf_algebraMap_eq_zero (hu : ∀ V : PadicSections.B.HPlace K F, ∃ t, PadicSections.B.IsUnif V t) {c : K} (hc : c ≠ 0)
    {X : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F (algebraMap K F c) X) : X = 0 := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h1 := hD V t ht
  rw [PadicSections.K.PlaceChartPoint.cval V c hc, ← zpow_zero (V.1.valuation t)] at h1
  have h0 := valuation_pos_of_isUnif₃ V ht
  have a1 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).1 h1.le
  have a2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).1 h1.ge
  show X V = 0
  omega

theorem inL_of_isDivOf_sub_of_nonneg {h : F} {X Y : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h (X - Y)) (hX : 0 ≤ X) :
    PadicSections.B.InL Y h := by
  intro V t ht
  rw [hD V t ht]
  have := (Finsupp.le_def.1 hX) V
  exact zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₃ V ht) ht.1.le
    (by change (0 : ℤ) ≤ X V at this; show -(Y V) ≤ X V - Y V; omega)

theorem reduction_divisorClass_eq_mapDomain {K' F' : Type u} [Field K'] [Field F'] [Algebra K' F']
    (W : PadicSections.B.HPlace K F → PadicSections.B.HPlace K' F') (red : PadicSections.B.Pic K F →+ PadicSections.B.Pic K' F')
    (h : ∀ V, red (PadicSections.K.DivisorClass₂ (Finsupp.single V 1)) = PadicSections.K.DivisorClass₂ (Finsupp.single (W V) 1))
    (D : PadicSections.B.HDiv K F) : red (PadicSections.K.DivisorClass₂ D) = PadicSections.K.DivisorClass₂ (Finsupp.mapDomain W D) := by
  have e1 : ∀ E : PadicSections.B.HDiv K F, PadicSections.K.DivisorClass₂ E = QuotientAddGroup.mk' (PadicSections.B.Prin K F) E := fun _ => rfl
  have e2 : ∀ E : PadicSections.B.HDiv K' F', PadicSections.K.DivisorClass₂ E = QuotientAddGroup.mk' (PadicSections.B.Prin K' F') E := fun _ => rfl
  induction D using Finsupp.induction_linear with
  | zero => simp [e1, e2]
  | add D E hD hE => rw [Finsupp.mapDomain_add, e1, map_add, ← e1, ← e1, map_add, hD, hE, e2, e2, e2, map_add]
  | single V n =>
    have s1 : Finsupp.single V n = n • Finsupp.single V (1 : ℤ) := by rw [Finsupp.smul_single_one]
    have s2 : Finsupp.single (W V) n = n • Finsupp.single (W V) (1 : ℤ) := by rw [Finsupp.smul_single_one]
    rw [Finsupp.mapDomain_single, s1, s2, e1, map_zsmul, ← e1, map_zsmul, h, e2, e2, map_zsmul]

end
