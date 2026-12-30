import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.PullbackMinusOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F Module Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.VirtuallySolubleAction (FiniteOrderCharacters₂)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem or_rc : SO.U.UnipotentRoots := rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds (VirtuallySolubleAction.boundedFunctionRingProperties_of_noetherianFactorial VirtuallySolubleAction.boundedRingNoetherianFactorial_holds VirtuallySolubleAction.mk_holds)
theorem or_ad {U : Subgroup Y.Q} {x : Y.Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) {a b : Y.Q} (ha : a ∈ U) (hb : b ∈ U) : x (a * b⁻¹) = 0 ↔ x a = x b := by
  have e : x a = x (a * b⁻¹) + x b := by
    rw [← hx.2.2 _ (U.mul_mem ha (U.inv_mem hb)) _ hb, inv_mul_cancel_right]
  rw [e]
  exact ⟨fun h => by rw [h, zero_add], fun h => by simpa using h⟩
theorem exists_isUnipotentOnCoset_mul_conj (ro : RootsMapOntoRoots) {D : Subgroup (MulAut Y.Q)} (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (vu : IsVirtuallyUnipotentOnLayers D) {U W : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup U) (crW : IsOpenCharacteristicSubgroup W) (le : W ≤ U)
    {x : Y.Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) (x0 : x ≠ 0) (xB : ∀ b ∈ SaturatedLogarithmImage D U, x b = 0) (hR : ∀ y, IsRootDifference D U y → x y = 0) {ψ : U →* ℂ_[p]} (hψ : ψ ∈ FiniteOrderCharacters₂ p U)
    (ψW : ∀ y : U, y.1 ∈ W → ψ y = 1) {k : MulAut Y.Q} (ck : Continuous k) (kD : k ∈ D) (gW : ∃ N, IsUnipotentLogarithm W k N) (kW : ∀ y, k y * y⁻¹ ∈ W) :
    ∃ c ∈ U, (∃ N, IsUnipotentLogarithm U k N) ∧ IsUnipotentOnCoset x ψ (k * conj c) := by
  have keW : IsOpenInvariant k W := Ke_of_Cr crW ck
  have keU : IsOpenInvariant k U := Ke_of_Cr cr ck
  have gU : ∃ N, IsUnipotentLogarithm U k N := rk_up le ck keU keW gW
  obtain ⟨⟨r', c', R'⟩, ⟨r, c, R⟩, cmp⟩ := rk_tr hD crW.1 vu or_rc ro le kD keW keU gW
  have ne : SaturatedLogarithmImage D U ≠ U := fun e => x0 (funext fun y => by
    by_cases h : y ∈ U
    · exact xB y (e.ge h)
    · exact hx.2.1 y h)
  have kbU := trivialMod_saturatedLogarithmImage kD ck keU gU
  have kbW := trivialMod_saturatedLogarithmImage kD ck keW gW
  have xc : ∀ a b, x (c a) = x (c b) := fun a b => (or_ad hx (c a).2 (c b).2).1 (hR _ ⟨k, kD, r, c, a, b, gU, kbU, R, rfl⟩)
  have xa : ∀ j, ∃ a, x (c' j) = x (c a) := fun j => by
    obtain ⟨a, ha⟩ := (cmp r r' c c' R R' ne).2 j
    refine ⟨a, ?_⟩
    have h1 := hx.2.2 _ (c a).2 _ (mem_saturatedLogarithmImage_iff.1 ha).1
    rw [mul_inv_cancel_left, xB _ ha, add_zero] at h1
    exact h1
  have xc' : ∀ j j', x (c' j) = x (c' j') := fun j j' => by
    obtain ⟨a, ha⟩ := xa j
    obtain ⟨a', ha'⟩ := xa j'
    rw [ha, ha', xc a a']
  obtain ⟨q0, xq⟩ : ∃ q0 : W, ∀ j, x ((c' j * q0 : W) : Y.Q) = 0 := by
    by_cases h : 0 < r'
    · exact ⟨(c' ⟨0, h⟩)⁻¹, fun j => (or_ad hx (le (c' j).2) (le (c' ⟨0, h⟩).2)).2 (xc' _ _)⟩
    · exact ⟨1, fun j => absurd j.pos h⟩
  have R1 := liesOverRationalPointOutside_pow_mul_conj crW.1 kbW R' 1 q0
  simp only [pow_one] at R1
  have cv : Continuous (k * conj q0.1) := ck.comp (hasMultiplier_conj_one _).1
  have kvW : IsOpenInvariant (k * conj q0.1) W := Ke_of_Cr crW cv
  have kvU : IsOpenInvariant (k * conj q0.1) U := Ke_of_Cr cr cv
  obtain ⟨m1, hm1⟩ := isUnipotentOnForms_mul_conj ck keW q0.2 (isUnipotentOnForms_iff_exists_log.2 gW)
  obtain ⟨h, xg, -, -, -, kit⟩ := exists_generators_cocycle_values crW.1
  have nW := normal_of_Cr crW
  have vW : ∀ y, (k * conj q0.1) y * y⁻¹ ∈ W := fun y => by
    have h1 := kW (q0.1 * y * q0.1⁻¹)
    have h2 : q0.1 * (y * q0.1⁻¹ * y⁻¹) ∈ W := W.mul_mem q0.2 (nW.conj_mem _ (W.inv_mem q0.2) y)
    have h3 := W.mul_mem h1 h2
    have e : k (q0.1 * y * q0.1⁻¹) * (q0.1 * y * q0.1⁻¹)⁻¹ * (q0.1 * (y * q0.1⁻¹ * y⁻¹)) = (k * conj q0.1) y * y⁻¹ := by
      simp only [MulAut.mul_apply, MulAut.conj_apply]
      group
    rwa [e] at h3
  have xv : ∀ y ∈ U, x ((k * conj q0.1) y * y⁻¹) = 0 := fun y hy => by
    have hz : q0.1 * y * q0.1⁻¹ ∈ U := U.mul_mem (U.mul_mem (le q0.2) hy) (U.inv_mem (le q0.2))
    rw [or_ad hx ((kvU.2 y).2 hy) hy]
    have h1 := (or_ad hx ((keU.2 _).2 hz) hz).1 (xB _ ((kbU.2 _).2 hz))
    have h2 := congrFun (form_comp_conj hx (le q0.2)) y
    exact h1.trans h2
  refine ⟨q0.1, le q0.2, gU, fun y => ⟨(k * conj q0.1) y, (kvU.2 y).2 y.2⟩, Fintype.card (Fin h ⊕ Fin h) + 1 + m1 + 1, fun _ => rfl, fun s' hs' sx cc hcc => ?_⟩
  have cκ : Continuous fun y : U => (⟨(k * conj q0.1) y, (kvU.2 y).2 y.2⟩ : U) := (cv.comp continuous_subtype_val).subtype_mk _
  have cκ' : Continuous fun y : W => (⟨(k * conj q0.1) y, (kvW.2 y).2 y.2⟩ : W) := (cv.comp continuous_subtype_val).subtype_mk _
  have one : ∀ y : U, y.1 ∈ W → x y = 0 → (ψ * s') y = 1 := fun y a b => by rw [MonoidHom.mul_apply, ψW y a, sx y b, one_mul]
  have kχ : ∀ y : U, (ψ * s') ⟨(k * conj q0.1) y, (kvU.2 y).2 y.2⟩ = (ψ * s') y := fun y => by
    have h1 := one (⟨(k * conj q0.1) y, (kvU.2 y).2 y.2⟩ * y⁻¹) (vW y) (xv y y.2)
    have h2 := map_mul (ψ * s') (⟨(k * conj q0.1) y, (kvU.2 y).2 y.2⟩ * y⁻¹) y
    rw [inv_mul_cancel_right, h1, one_mul] at h2
    exact h2
  have cθ : Continuous ((ψ * s').comp (Subgroup.inclusion le)) :=
    (hψ.continuous.mul hs'.continuous).comp (continuous_id.subtype_val.subtype_mk _)
  show (⇑(orE fun y : U => (⟨(k * conj q0.1) y, (kvU.2 y).2 y.2⟩ : U)))^[_] cc = 0
  rw [← End.pow_apply]
  refine or_up le (κ' := fun y : W => (⟨(k * conj q0.1) y, (kvW.2 y).2 y.2⟩ : W)) (fun _ => rfl) cκ (fun a b => Subtype.ext (map_mul _ _ _)) kχ (fun y => vW y) ?_ cc hcc
  intro b hb
  by_cases θ1 : (ψ * s').comp (Subgroup.inclusion le) = 1
  · rw [θ1] at hb
    rw [pow_add, End.mul_apply, or_l1 crW.1 (fun _ => rfl) hm1 b hb, map_zero]
  · rw [add_comm, pow_add, End.mul_apply, pullbackSubOne_pow_cocycle_eq_zero_of_roots_one (x := xg) (kit _ cθ).2 (comp_mem_cocycles cκ' (fun a b => Subtype.ext (map_mul _ _ _)) fun w => kχ (Subgroup.inclusion le w))
      (fun w => kχ (Subgroup.inclusion le w)) (z := fun i => (ψ * s').comp (Subgroup.inclusion le) (c' i * q0))
      (fun A on a => R1 _ _ A a (fun _ => rfl) cθ θ1 (fun w hw => one _ w.2 (xB _ (saturatedLogarithmImage_mono hD crW.1 le hw))) on)
      (fun i => one _ (c' i * q0).2 (xq i)) b hb, map_zero]
theorem or_of (fr : AffineActionFrame) (ro : RootsMapOntoRoots) : OneRootOnEachCoset := by
  intro p _ Y τ s q u tp hs ht nq U cr x hx x0 lx hR ψ hψ
  obtain ⟨-, hm, vu, -⟩ := fr p Y τ s q u tp hs ht nq
  have hD : ∀ t' ∈ Subgroup.zpowers (τ (ofAdd 1)), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t' ∧ HasMultiplier₂ t' 1 := by
    rintro _ ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · show HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1) ^ z)
      rw [← map_zpow]
      exact small_line_element_of_small_generator tp ht _
    cases z with
    | ofNat n => simpa using hasMultiplier_pow hm n
    | negSucc n =>
      show HasMultiplier₂ (τ (ofAdd 1) ^ Int.negSucc n) 1
      rw [zpow_negSucc]
      exact or_hi (by simpa using hasMultiplier_pow hm (n + 1))
  have oK : IsOpen ((ψ.ker.map U.subtype : Subgroup Y.Q) : Set Y.Q) := by
    rw [Subgroup.coe_map]
    exact cr.1.isOpenMap_subtype_val _ (hψ.isOpen_fiber 1)
  obtain ⟨W, hWK, crW⟩ := exists_cr_le_of_isOpen oK
  have le : W ≤ U := fun y hy => by
    obtain ⟨z, -, rfl⟩ := hWK hy
    exact z.2
  have ψW : ∀ y : U, y.1 ∈ W → ψ y = 1 := fun y hy => by
    obtain ⟨z, hz, e⟩ := hWK hy
    have : z = y := Subtype.ext e
    rw [← this]
    exact hz
  obtain ⟨i, -, g0⟩ := (eventually_prime_pow_stabilizes_and_unipotent hD crW.1 vu (Subgroup.mem_zpowers _)).exists
  obtain ⟨m, m0, hm'⟩ := exists_pow_trivial_mod_characteristic crW (continuous_coe_pow hm.1 (p ^ i))
  obtain ⟨c, hc, g, uc⟩ := exists_isUnipotentOnCoset_mul_conj ro hD vu cr crW le hx x0 (fun b hb => ((mem_saturated_image_iff_log_kernel_forms_vanish tp hs ht nq cr.1).1 hb).2 x hx lx) hR hψ ψW
    (continuous_coe_pow (continuous_coe_pow hm.1 (p ^ i)) m) (pow_mem (pow_mem (Subgroup.mem_zpowers _) _) _) (rk_lp g0 m) hm'
  refine ⟨p ^ i * m, Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) m0.ne', c, hc, ?_⟩
  rw [pow_mul]
  exact ⟨g, uc⟩
end ProPGrothendieck.SO.A
