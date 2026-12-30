import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.HighPower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.ClosureOfPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
theorem vanish_on_root_differences_iff {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} (ro : RootsMapOntoRoots) (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (vu : IsVirtuallyUnipotentOnLayers D) {U O : Subgroup Y.Q} (oO : IsOpen (O : Set Y.Q)) (le : O ≤ U) {x : Y.Q → ℂ_[p]} (hx : IsZeroExtendedHom U x)
    (kB : ∀ y ∈ SaturatedLogarithmImage D U, x y = 0) : (∀ y, IsRootDifference D U y → x y = 0) ↔ ∀ y, IsRootDifference D O y → x y = 0 := by
  have oU := Subgroup.isOpen_mono le oO
  have df : ∀ a ∈ U, ∀ b ∈ U, x (a * b⁻¹) = 0 ↔ x a = x b := fun a m b n => by rw [hx.2.2 _ m _ (inv_mem n), form_apply_inv hx n, add_neg_eq_zero]
  have eq : ∀ {a b}, a ∈ U → a⁻¹ * b ∈ SaturatedLogarithmImage D U → x b = x a := fun m n => by simpa only [mul_inv_cancel_left, kB _ n, add_zero] using hx.2.2 _ m _ (mem_saturatedLogarithmImage_iff.1 n).1
  have pw : ∀ {a b} (n : ℕ), a ∈ U → b ∈ U → x (a ^ p ^ n) = x (b ^ p ^ n) → x (a * b⁻¹) = 0 := fun n a b e => (df _ a _ b).2 (nsmul_right_injective (pow_ne_zero n hp.out.ne_zero) ((u_n hx a _).symm.trans (e.trans (u_n hx b _))))
  by_cases ne : SaturatedLogarithmImage D U = U
  · exact iff_of_true (by rintro _ ⟨_, -, _, c, i, j, -, -, -, rfl⟩; exact kB _ (ne.ge (c i * (c j)⁻¹).2)) (by rintro _ ⟨_, -, _, c, i, j, -, -, -, rfl⟩; exact kB _ (ne.ge (le (c i * (c j)⁻¹).2)))
  constructor <;> rintro z _ ⟨κ, m, r, c, i, j, -, kb, R, rfl⟩ <;> obtain ⟨b, ⟨e, g⟩, e', g'⟩ := ((eventually_prime_pow_stabilizes_and_unipotent hD oU vu m).and (eventually_prime_pow_stabilizes_and_unipotent hD oO vu m)).exists <;> have cn := continuous_coe_pow kb.1 (p ^ b) <;>
    obtain ⟨⟨r₁, d₁, R₁⟩, ⟨r₂, d₂, R₂⟩, h⟩ := rk_tr hD oO vu (rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds (VirtuallySolubleAction.boundedFunctionRingProperties_of_noetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.mk_holds)) ro le (pow_mem m _) e' e g'
  · choose f hf using (h _ _ d₂ _ R₂ (by simpa only [OneMemClass.coe_one, map_one, mul_one] using liesOverRationalPointOutside_pow_mul_conj oO kb R (p ^ b) 1) ne).2
    exact pw b (le (c i).2) (le (c j).2) ((eq (d₂ _).2 (hf i)).trans (((df _ (d₂ _).2 _ (d₂ _).2).1 (z _ ⟨_, pow_mem m _, _, d₂, f i, f j, g, trivialMod_saturatedLogarithmImage (pow_mem m _) cn e g, R₂, rfl⟩)).trans (eq (d₂ _).2 (hf j)).symm))
  choose f hf using (h _ _ _ d₁ (by simpa only [OneMemClass.coe_one, map_one, mul_one] using liesOverRationalPointOutside_pow_mul_conj oU kb R (p ^ b) 1) R₁ ne).1
  exact pw b (c i).2 (c j).2 ((eq (c i ^ _).2 (hf i)).symm.trans (((df _ (le (d₁ _).2) _ (le (d₁ _).2)).1 (z _ ⟨_, pow_mem m _, _, d₁, f i, f j, g', trivialMod_saturatedLogarithmImage (pow_mem m _) cn e' g', R₁, rfl⟩)).trans (eq (c j ^ _).2 (hf j))))
theorem zpowers_Sm_and_Hm_and_Vu {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1) :
    (∀ t ∈ Subgroup.zpowers (τ (ofAdd 1)), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) ∧ IsVirtuallyUnipotentOnLayers (.zpowers (τ (ofAdd 1))) := by
  constructor <;> rintro _ ⟨a, rfl⟩ <;> beta_reduce <;> rw [line_generator_zpow]
  exacts [⟨small_line_element_of_small_generator tp ht _, (unipotent_and_difference_mem_of_padic_power tp.1 _).2.1 (hasMultiplier_line_generator_one tp)⟩, fun V cV => let ⟨b, h⟩ := (log_line_linear_on_characteristic_layer tp hs ht nq cV).2.2.2 a; ⟨_, pow_ne_zero b hp.out.ne_zero, h⟩]
theorem vanish_on_root_differences_of_log_eq_zero {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ} (ro : RootsMapOntoRoots) (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1)
    {U O : Subgroup Y.Q} (oU : IsOpen (U : Set Y.Q)) (cO : IsOpenCharacteristicSubgroup O) (le : O ≤ U) {x : Y.Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) (nx : lg (τ (ofAdd 1)) x = 0) (z : ∀ y, IsRootDifference (.zpowers (τ (ofAdd 1))) U y → x y = 0) : ∀ y, IsRootDifference (.zpowers (τ (ofAdd 1))) O y → x y = 0 :=
  (vanish_on_root_differences_iff ro (zpowers_Sm_and_Hm_and_Vu tp hs ht nq).1 (zpowers_Sm_and_Hm_and_Vu tp hs ht nq).2 cO.1 le hx fun _ o => ((mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq oU).1 o).2 x hx nx).1 z
end ProPGrothendieck.SO.A.B
