import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootTower.DifferenceEquivariance

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.SO.F ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {k : ℕ} {U : Subgroup Y.Q}
variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (mx : Mx D k) (o : IsOpen (U : Set Y.Q)) (vu : IsVirtuallyUnipotentOnLayers D)
include hD mx o vu
theorem conj_mem_saturatedRootWordKernelSum (q : Y.Q) {y : Y.Q} (m : y ∈ SaturatedRootWordKernelSum D k U) : conj q y ∈ SaturatedRootWordKernelSum D k (U.map (conj q).toMonoidHom) := by
  have cκ : Continuous (conj q) := show Continuous fun z => q * z * q⁻¹ by fun_prop
  have oκ := isOpen_map_mulAut (conj q) cκ o
  refine map_mem_saturatedRootWordKernelSum hD o vu (conj q) cκ (fun y a => mem_saturatedLogarithmImage_iff.2 ⟨(apply_mem_map_mulAut_iff _).2 (mem_saturatedLogarithmImage_iff.1 a).1, fun l hl z => (mem_saturatedLogarithmImage_iff.1 a).2 (l ∘ conj q) (form_comp_of_form_map₂ _ cκ hl) fun t tD => ?_⟩) (fun t tD => ⟨t, tD, ?_⟩) mx ?_ m
  · rw [log_comp_conj (hD t tD).1 oκ hl q, z t tD]
    rfl
  · obtain ⟨O, leO, cO⟩ := exists_cr_le_of_isOpen oκ
    filter_upwards [eventually_pow_prime_pow_apply_mul_inv_mem (hD t tD).1 cO] with i hi
    have cT := continuous_coe_pow (hD t tD).2.1 (p ^ i)
    generalize t ^ p ^ i = T at hi cT
    refine ⟨T⁻¹ (q * (T q)⁻¹), leO (cO.2 T⁻¹ (continuous_inv_mulAut_of_t2 cT) _ (by simpa using inv_mem (hi q))), MulEquiv.ext fun z => ?_⟩
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_inv_apply, map_mul, map_inv, MulAut.apply_inv_self, mul_inv_rev, inv_inv, mul_assoc]
  · have : {f | ∃ (w : List D) (l : Y.Q → ℂ_[p]), w.length = k ∧ IsZeroExtendedHom (U.map (conj q).toMonoidHom) l ∧ f = w.foldr (lg ·.1) l} ⊆ ((LongestWordImages D k U).comap (pb (conj q)) : Set (Y.Q → ℂ_[p])) := by
      rintro x ⟨w, l, a, h, e⟩
      exact Submodule.subset_span ⟨w, l ∘ conj q, a, form_comp_of_form_map₂ _ cκ h, by rw [e]; exact logWord_comp_conj hD oκ q w h⟩
    exact fun g mg => Submodule.span_le.2 this mg
theorem apply_mem_saturatedRootWordKernelSum_of_mem {κ : MulAut Y.Q} (κD : κ ∈ D) {y : Y.Q} (m : y ∈ SaturatedRootWordKernelSum D k U) : κ y ∈ SaturatedRootWordKernelSum D k (U.map κ.toMonoidHom) := by
  have cκ := (hD κ κD).2.1
  refine map_mem_saturatedRootWordKernelSum hD o vu κ cκ (fun y a => mem_saturatedLogarithmImage_iff.2 ⟨(apply_mem_map_mulAut_iff _).2 (mem_saturatedLogarithmImage_iff.1 a).1, fun l hl z => (mem_saturatedLogarithmImage_iff.1 a).2 (l ∘ κ) (form_comp_of_form_map₂ _ cκ hl) fun t tD => ?_⟩)
    (fun t tD => ⟨κ * t * κ⁻¹, mul_mem (mul_mem κD tD) (inv_mem κD), .of_forall fun i => ⟨1, one_mem _, by rw [map_one, mul_one, conj_pow]⟩⟩) mx ?_ m
  · have e := log_conj_eq_pullback κ t l
    rw [z _ (mul_mem (mul_mem κD tD) (inv_mem κD))] at e
    have := congrArg (pb κ) e
    rw [map_zero] at this
    rw [show lg t (l ∘ κ) = pb κ (pb κ⁻¹ (lg t (pb κ l))) from funext fun x => by
      show _ = lg t (pb κ l) (κ⁻¹ (κ x))
      rw [MulAut.inv_apply_self]
      rfl]
    exact this.symm
  · have : {f | ∃ (w : List D) (l : Y.Q → ℂ_[p]), w.length = k ∧ IsZeroExtendedHom (U.map κ.toMonoidHom) l ∧ f = w.foldr (lg ·.1) l} ⊆ ((LongestWordImages D k U).comap (pb κ) : Set (Y.Q → ℂ_[p])) := by
      rintro x ⟨w, l, a, h, e⟩
      exact Submodule.subset_span ⟨w.map fun t => (⟨κ, κD⟩ : D)⁻¹ * t * ⟨κ, κD⟩, l ∘ κ, by rw [List.length_map]; exact a, form_comp_of_form_map₂ _ cκ h, by rw [e]; exact tw_wd ⟨κ, κD⟩ w l⟩
    exact fun g mg => Submodule.span_le.2 this mg
omit hD mx o vu
theorem curveTowers_of_rootsMapOntoRoots (rt : UnipotentRoots) (ro : RootsMapOntoRoots) : SaturatedKernelRootTower := by
  intro p _ Y D hD vu k _ mx
  refine ⟨⟨fun U o => ⟨tw_st hD mx o, fun U' le o' y m => ?_⟩, ?_⟩, fun t tD => ⟨fun U o y m => apply_mem_saturatedRootWordKernelSum_of_mem hD mx o vu tD m, fun U o => roots_eq_mod_saturatedRootWordKernelSum hD mx o vu rt tD⟩⟩
  · obtain ⟨u, h⟩ := (tw_mem hD mx o').1 m
    refine (tw_mem hD mx o).2 ⟨le u, fun f mf f0 => ?_⟩
    have := h _ (indicator_mem_longestWordImages hD o' le mf) fun z hz => by
      have zU : z ∈ (U' : Set Y.Q) := ((tw_mem hD mx o').1 (rootDifference_mem_saturatedRootWordKernelSum hD mx o' hz)).1
      rw [Set.indicator_of_mem zU]
      exact tw_dn hD mx o vu rt ro o' le mf f0 hz
    rwa [Set.indicator_of_mem (show y ∈ (U' : Set Y.Q) from u)] at this
  · rintro _ ⟨q, rfl⟩ U o y m
    exact conj_mem_saturatedRootWordKernelSum hD mx o vu q m
end ProPGrothendieck.SO.A
