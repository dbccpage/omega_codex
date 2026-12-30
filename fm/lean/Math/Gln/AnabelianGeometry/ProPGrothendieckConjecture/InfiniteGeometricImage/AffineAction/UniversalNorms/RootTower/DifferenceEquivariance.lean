import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootTower.Subgroup

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.SO.F ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {k : ℕ} {U U' : Subgroup Y.Q}
theorem form_indicator_of_isOpen_le {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (o' : IsOpen (U' : Set Y.Q)) (le : U' ≤ U) : IsZeroExtendedHom U' (Set.indicator U' l) :=
  ⟨h.1.indicator (by rw [IsClopen.frontier_eq ⟨Subgroup.isClosed_of_isOpen U' o', o'⟩]; simp), fun _ n => Set.indicator_of_notMem n _, fun x a y b => by
    rw [Set.indicator_of_mem (show x * y ∈ (U' : Set Y.Q) from mul_mem a b), Set.indicator_of_mem (show x ∈ (U' : Set Y.Q) from a), Set.indicator_of_mem (show y ∈ (U' : Set Y.Q) from b), h.2.2 x (le a) y (le b)]⟩
theorem isOpen_map_mulAut (κ : MulAut Y.Q) (cκ : Continuous κ) (o : IsOpen (U : Set Y.Q)) : IsOpen (U.map κ.toMonoidHom : Set Y.Q) := by
  have e : (U.map κ.toMonoidHom : Set Y.Q) = (⇑(κ⁻¹ : MulAut Y.Q)) ⁻¹' (U : Set Y.Q) := Set.ext fun y => by
    have := apply_mem_map_mulAut_iff κ (U := U) (y := κ⁻¹ y)
    rw [MulAut.apply_inv_self] at this
    exact this
  rw [e]
  exact o.preimage (continuous_inv_mulAut_of_t2 cκ)
theorem form_comp_of_form_map₂ (κ : MulAut Y.Q) (cκ : Continuous κ) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom (U.map κ.toMonoidHom) l) : IsZeroExtendedHom U (l ∘ κ) :=
  ⟨h.1.comp cκ, fun _ n => h.2.1 _ (mt (apply_mem_map_mulAut_iff κ).1 n), fun x a y b => by
    rw [Function.comp_apply, map_mul, h.2.2 _ ((apply_mem_map_mulAut_iff κ).2 a) _ ((apply_mem_map_mulAut_iff κ).2 b)]; rfl⟩
theorem tw_wd (g : D) (w : List D) (l : Y.Q → ℂ_[p]) : w.foldr (lg ·.1) l ∘ g.1 = (w.map fun t => g⁻¹ * t * g).foldr (lg ·.1) (l ∘ g.1) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, ← ih]
    generalize w.foldr (lg ·.1) l = W
    have := log_conj_eq_pullback g.1⁻¹ t.1 (W ∘ g.1)
    rw [inv_inv] at this
    change _ = lg (g.1⁻¹ * t.1 * g.1) _
    rw [this, show pb g.1⁻¹ (W ∘ g.1) = W from funext fun x => by
      show W (g.1 (g.1⁻¹ x)) = W x
      rw [MulAut.apply_inv_self]]
    rfl
variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1)
include hD
theorem logWord_comp_conj (o : IsOpen (U : Set Y.Q)) (q : Y.Q) (w : List D) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) : w.foldr (lg ·.1) l ∘ conj q = w.foldr (lg ·.1) (l ∘ conj q) := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [List.foldr_cons, List.foldr_cons, ← ih, log_comp_conj (hD t.1 t.2).1 o (rk_ho hD o h w)]
theorem indicator_mem_longestWordImages (o' : IsOpen (U' : Set Y.Q)) (le : U' ≤ U) {f : Y.Q → ℂ_[p]} (m : f ∈ LongestWordImages D k U) : Set.indicator U' f ∈ LongestWordImages D k U' := by
  have : {f | ∃ (w : List D) (l : Y.Q → ℂ_[p]), w.length = k ∧ IsZeroExtendedHom U l ∧ f = w.foldr (lg ·.1) l} ⊆ ((LongestWordImages D k U').comap (fdR (U' : Set Y.Q)) : Set (Y.Q → ℂ_[p])) := by
    rintro x ⟨w, l, a, h, e⟩
    exact Submodule.subset_span ⟨w, Set.indicator U' l, a, form_indicator_of_isOpen_le h o' le, by rw [e]; exact (logWord_indicator_comm hD o' w l).symm⟩
  exact Submodule.span_le.2 this m
variable (o : IsOpen (U : Set Y.Q)) (vu : IsVirtuallyUnipotentOnLayers D) (κ : MulAut Y.Q) (cκ : Continuous κ) (hB : ∀ y ∈ SaturatedLogarithmImage D U, κ y ∈ SaturatedLogarithmImage D (U.map κ.toMonoidHom))
  (hT : ∀ t ∈ D, ∃ t' ∈ D, ∀ᶠ i in atTop, ∃ e ∈ U.map κ.toMonoidHom, κ * t ^ p ^ i * κ⁻¹ = t' ^ p ^ i * conj e)
include o vu cκ hB hT
theorem apply_rootDifference_eq_zero_of_map {g : Y.Q → ℂ_[p]} (hg : IsZeroExtendedHom (U.map κ.toMonoidHom) g) (g0 : ∀ z, IsRootDifference D (U.map κ.toMonoidHom) z → g z = 0) {z : Y.Q} (hz : IsRootDifference D U z) : g (κ z) = 0 := by
  obtain ⟨t, tD, r, c, a, b, gL, kb, hc, rfl⟩ := hz
  obtain ⟨t', tD', ev⟩ := hT t tD
  have oκ := isOpen_map_mulAut κ cκ o
  obtain ⟨i, ⟨e, eU, he⟩, ke, gl⟩ := (ev.and (eventually_prime_pow_stabilizes_and_unipotent hD oκ vu tD')).exists
  have mT := pow_mem tD (p ^ i)
  have mT' := pow_mem tD' (p ^ i)
  have h1 : SO.U.HasRootsOnCharacters U (t ^ p ^ i) (SaturatedLogarithmImage D U) fun j => c j ^ p ^ i := by simpa using liesOverRationalPointOutside_pow_mul_conj o kb hc (p ^ i) 1
  have k1 : Kb U (t ^ p ^ i) (SaturatedLogarithmImage D U) := trivialMod_saturatedLogarithmImage mT (hD _ mT).2.1 (IsOpenInvariant.pow ⟨o, fun y => (kb.2 y).1⟩ _) (rk_lp gL _)
  have leB : (SaturatedLogarithmImage D U).map κ.toMonoidHom ≤ SaturatedLogarithmImage D (U.map κ.toMonoidHom) := by
    rintro _ ⟨y, m, rfl⟩
    exact hB y m
  have h2 := liesOverRationalPointOutside_mono leB (tw_tr κ cκ h1)
  have k2 := trivialMod_mono leB (trivialMod_map_conj κ cκ k1)
  rw [he] at h2 k2
  have h3 := liesOverRationalPointOutside_pow_mul_conj oκ k2 h2 1 ⟨e⁻¹, inv_mem eU⟩
  rw [show (t' ^ p ^ i * conj e) ^ 1 * conj e⁻¹ = t' ^ p ^ i by rw [pow_one, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]] at h3
  have z0 := g0 _ ⟨_, mT', r, _, a, b, gl, trivialMod_saturatedLogarithmImage mT' (hD _ mT').2.1 ke gl, h3, rfl⟩
  have xa : κ (c a) ∈ U.map κ.toMonoidHom := (apply_mem_map_mulAut_iff κ).2 (c a).2
  have xb : κ (c b) ∈ U.map κ.toMonoidHom := (apply_mem_map_mulAut_iff κ).2 (c b).2
  simp only [pow_one, Subgroup.coe_mul, InvMemClass.coe_inv, SubgroupClass.coe_pow, map_pow] at z0
  rw [tw_df hg (mul_mem (pow_mem xa _) (inv_mem eU)) (mul_mem (pow_mem xb _) (inv_mem eU)), hg.2.2 _ (pow_mem xa _) _ (inv_mem eU), hg.2.2 _ (pow_mem xb _) _ (inv_mem eU), form_apply_pow hg xa, form_apply_pow hg xb] at z0
  rw [InvMemClass.coe_inv, map_mul, map_inv, tw_df hg xa xb]
  exact sub_eq_zero.2 (mul_left_cancel₀ (tw_p0 i) (by linear_combination z0))
theorem map_mem_saturatedRootWordKernelSum (mx : Mx D k) (hF : ∀ g ∈ LongestWordImages D k (U.map κ.toMonoidHom), g ∘ κ ∈ LongestWordImages D k U) {y : Y.Q} (m : y ∈ SaturatedRootWordKernelSum D k U) : κ y ∈ SaturatedRootWordKernelSum D k (U.map κ.toMonoidHom) :=
  (tw_mem hD mx (isOpen_map_mulAut κ cκ o)).2 ⟨(apply_mem_map_mulAut_iff κ).2 ((tw_mem hD mx o).1 m).1, fun g mg g0 => ((tw_mem hD mx o).1 m).2 (g ∘ κ) (hF g mg) fun _ hz =>
    apply_rootDifference_eq_zero_of_map hD o vu κ cκ hB hT (form_and_eq_zero_of_mem_longestWordImages hD (isOpen_map_mulAut κ cκ o) mx mg).1 g0 hz⟩
end ProPGrothendieck.SO.A
