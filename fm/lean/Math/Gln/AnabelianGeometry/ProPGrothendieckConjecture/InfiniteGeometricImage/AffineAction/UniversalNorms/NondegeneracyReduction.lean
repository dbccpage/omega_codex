import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {W : Subgroup Y.Q}
theorem exists_Lv_and_Cr (c : IsOpenCharacteristicSubgroup W) (n : ℕ) : ∃ V, IsLevelBelow W V n ∧ IsOpenCharacteristicSubgroup V := by
  obtain ⟨g, x, L, -, B⟩ := exists_surface_generators_dual_basis Y c.1
  refine ⟨⟨⟨⟨{y | y ∈ W ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom W l → (p : ℤ_[p]) ^ n ∣ l y}, fun a b => ⟨mul_mem a.1 b.1, fun l h => h.2.2 _ a.1 _ b.1 ▸ dvd_add (a.2 l h) (b.2 l h)⟩⟩, one_mem _, fun l h => form_map_one_eq_zero h ▸ dvd_zero _⟩,
    fun {y} a => ⟨inv_mem a.1, fun l h => (dvd_add_right (a.2 l h)).1 (by rw [← h.2.2 _ a.1 _ (inv_mem a.1), mul_inv_cancel, form_map_one_eq_zero h]; exact dvd_zero _)⟩⟩, fun _ => .rfl, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_,
    fun k d u a => ⟨c.2 k d u a.1, fun l h => a.2 _ (isForm_comp_of_isOpenInvariant h d (Ke_of_Cr c d))⟩⟩
  filter_upwards [c.1.mem_nhds W.one_mem, eventually_all.2 fun i => ((B.1 i).1.1.norm.tendsto' 1 0 (by simp [form_map_one_eq_zero (B.1 i).1])).eventually_le_const (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-n))] with y a b
  exact ⟨a, fun l h => B.z h y ▸ Finset.dvd_sum fun i _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (b i))).mul_right _⟩
theorem commonNodeExists_of_wordImageGrowth (da : NoFixedClassOnDeepTowers) (lm : LayerIndexLimits) (eg : NestedLayerNormStatement) (ll : LL) (tw : SaturatedKernelRootTower) (rs : LongestWordsRestrictToLayer) (l1 : L1') (l2 : L2) (gw : WordImageGrowth) : CommonNodeExists := by
  intro p _ Y D k hD vu k0 mx rz
  replace tw := tw p Y D hD vu k k0 mx
  replace rs := rs p Y D hD vu k k0 mx
  replace gw := gw p Y D hD vu k k0 mx
  have fin U F W (cU : IsOpenCharacteristicSubgroup U) (cW : IsOpenCharacteristicSubgroup W) (sg : HasSlowNormGrowth (k + 1) U F) (r : ∀ V O, IsOpenCharacteristicSubgroup V → IsOpenCharacteristicSubgroup O → O ≤ V → O ≤ W → ∀ f ∈ F V, Set.indicator O f ∈ UniversalNormSpan (SaturatedRootWordKernelSum D k) O) := lm p Y D hD vu U (k + 1) cU fun U' le c => (sg U' le c).imp fun e h n V lv => by
    obtain ⟨l, l', y, a, b, d⟩ := h n V lv
    obtain ⟨V', lv', cV⟩ := exists_Lv_and_Cr c n
    obtain rfl : V = V' := Subgroup.ext fun y => (lv y).trans (lv' y).symm
    obtain ⟨O, cO, s⟩ := exists_Cr_subset_of_isOpen Y (cV.1.inter cW.1) ⟨V.one_mem, W.one_mem⟩
    exact eg p Y D hD vu _ U V O l l' _ y tw cU cV cO (fun _ o => (s o).1) (fun z o => le ((lv z).1 o).1) b (r V O cV cO (fun _ o => (s o).1) (fun _ o => (s o).2) _ a) d
  by_cases h : ∃ U, IsOpenCharacteristicSubgroup U ∧ RootDualWordSpan D k U ≠ ⊥
  · obtain ⟨U, c, n⟩ := h
    exact fin U _ U c c ((gw U c).2 n) fun V O a b l _ f m => l2 p Y D hD vu k k0 mx rz O b ((rs V O a.1 b l).2 f m)
  push Not at h
  have kx (V : Subgroup Y.Q) (o : IsOpen (V : Set Y.Q)) (f) (m : f ∈ LongestWordImages D k V) (y) (a : y ∈ SaturatedRootWordKernelSum D k V) : f y = 0 := by
    obtain ⟨O, cO, s⟩ := exists_Cr_subset_of_isOpen Y o V.one_mem
    refine ((rs V O o cO s).1 f m).2 (eq_bot_iff.2 fun g u => (Ho_indicator_and_eq_zero_of_restrict (Ho_of_mem_span (Submodule.span_mono (by rintro _ ⟨w, l, y, -, -, d, rfl⟩; exact rk_ho hD o d.1 w) u)) cO.1 s).2 fun z w => ?_) y a
    exact (Set.indicator_of_mem w g).symm.trans (congrFun ((h O cO).le ((rs V O o cO s).2 g u)) z)
  obtain ⟨W, cW, dz⟩ := da p Y D hD vu k k0 mx _ tw kx
  obtain ⟨U, cU, w, l, a, b, n⟩ := (mx k).1 le_rfl
  exact fin U _ W cU cW ((gw U cU).1 fun o => n (o.le (Submodule.subset_span ⟨w, l, a, b, rfl⟩))) fun V O a b l u f m => l1 p Y D hD vu k k0 mx _ O tw b (ll p Y _ O tw.1 b.1 (dz O u b)) kx ((rs V O a.1 b l).1 f m).1
theorem noFixedClassOnDeepTowers_of_fixingNormalSubgroupKillsImage (gr : FixingNormalSubgroupKillsImage) (dm : D.NoFixedClassOnDeepTowers₂) : NoFixedClassOnDeepTowers := by
  intro p _ Y D hD vu k k0 mx X td kx
  obtain ⟨U, cU, w, l, a, b, n⟩ := (mx k).1 le_rfl
  have key (N : Subgroup Y.Q) (nN : N.Normal) (h : ∀ V : Subgroup Y.Q, V.Normal → IsOpen (V : Set Y.Q) → ∀ g ∈ N, ∀ y ∈ V, g * y * g⁻¹ * y⁻¹ ∈ X V) : N = ⊥ := by
    obtain ⟨F, e⟩ : ∃ F : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p], ∀ l, w.foldr (HyperbolicCurves.lg ·.1) l = F l := ⟨_, fun _ => rfl⟩
    refine by_contra fun o => n ((e l).trans (gr p Y (.single (w.map (·.1)) 1) F N (fun v m s u => ?_) (fun l => ?_) nN o (fun V nV oV l q g m => funext fun y => ?_) U cU.1 l b))
    · rw [((Finsupp.mem_support_single _ _ _).1 m).1] at u
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 u
      exact (hD _ s.2).1
    · rw [Finsupp.sum_single_index (by simp), one_smul, List.foldr_map, ← e]
    have f := rk_ho hD oV q w
    have z := kx V oV _ (Submodule.subset_span ⟨w, l, a, q, rfl⟩)
    rw [e] at f z
    by_cases u : y ∈ V
    · rw [Function.comp_apply, MulAut.conj_apply, ← inv_mul_cancel_right (g * y * g⁻¹) y, f.2.2 _ (mul_mem (nV.conj_mem y u g) (inv_mem u)) _ u, z _ (h V nV oV g m y u), zero_add]
    · exact (f.2.1 _ fun z => u (by simpa [mul_assoc] using nV.conj_mem' _ z g)).trans (f.2.1 y u).symm
  obtain _ | ⟨t, w⟩ := w
  · exact (k0 a.symm).elim
  rw [List.foldr_cons] at n
  exact dm p Y X t U _ td.1 (hD _ t.2).1 (hD _ t.2).2 (fun a b => vu a (Subgroup.zpowers_le.2 t.2 b)) (td.2 _ t.2).1 (td.2 _ t.2).2 cU (rk_ho hD cU.1 b w) n key
end ProPGrothendieck.SO.A
