import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Saturation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SO.F
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {D : Set (MulAut Y.Q)}
theorem isForm_indicator_of_le {U U' : Subgroup Y.Q} (o' : IsOpen (U' : Set Y.Q)) (le : U' ≤ U) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) : IsZeroExtendedHom U' ((U' : Set Y.Q).indicator l) :=
  ⟨continuous_indicator (by simp [IsClopen.frontier_eq ⟨U'.isClosed_of_isOpen o', o'⟩]) h.1.continuousOn, fun _ n => Set.indicator_of_notMem n l, fun x a y b => by
    rw [Set.indicator_of_mem (show x * y ∈ (U' : Set Y.Q) from mul_mem a b), Set.indicator_of_mem (show x ∈ (U' : Set Y.Q) from a), Set.indicator_of_mem (show y ∈ (U' : Set Y.Q) from b), h.2.2 x (le a) y (le b)]⟩
theorem Xk_mono (hD : ∀ k ∈ D, Continuous k) {U U' : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) (o' : IsOpen (U' : Set Y.Q)) (le : U' ≤ U) : LogarithmCommonKernel D U' ≤ LogarithmCommonKernel D U :=
  Subgroup.closure_mono fun y ⟨yU, a⟩ => ⟨le yU, fun k m => by
    obtain ⟨n, n0, e, g⟩ := a k m
    obtain ⟨n', n0', e'⟩ := exists_pow_keeps_open_subgroup o (hD k m)
    have i := Ke_and_form_fixed_pow_mul (hD k m) ⟨o', map_eq_iff_forall_apply_mem_iff.1 e⟩ g n'
    have e2 : IsOpenInvariant (k ^ (n * n')) U := by rw [mul_comm, pow_mul]; exact e'.pow n
    refine ⟨n * n', mul_ne_zero n0 n0', map_eq_iff_forall_apply_mem_iff.2 e2.2, fun l h => ?_⟩
    have := i.2 _ (isForm_indicator_of_le o' le h)
    rwa [Set.indicator_of_mem (show _ ∈ (U' : Set Y.Q) from (i.1.2 y).2 yU), Set.indicator_of_mem (show y ∈ (U' : Set Y.Q) from yU)] at this⟩
theorem Ks_Xk_of_normalizes {g : MulAut Y.Q} (c : Continuous g) (nz : ∀ k ∈ D, g⁻¹ * k * g ∈ D) : PreservesSubgroupFamily (LogarithmCommonKernel D) g := fun U _ y m => by
  refine (Subgroup.closure_le (K := (LogarithmCommonKernel D (U.map g.toMonoidHom)).comap g.toMonoidHom)).2 ?_ m
  rintro z ⟨zU, a⟩
  have mem : ∀ w, g w ∈ U.map g.toMonoidHom ↔ w ∈ U := fun w => Subgroup.mem_map_iff_mem g.injective
  refine Subgroup.subset_closure ⟨(mem z).2 zU, fun k mk => ?_⟩
  obtain ⟨n, n0, e, h⟩ := a _ (nz k mk)
  have cj : ∀ w, (k ^ n) (g w) = g (((g⁻¹ * k * g) ^ n) w) := fun w => by
    rw [show (g⁻¹ * k * g) ^ n = g⁻¹ * k ^ n * g by simpa using conj_pow (a := g⁻¹) (b := k) (i := n)]; simp
  refine ⟨n, n0, map_eq_iff_forall_apply_mem_iff.2 fun w => ?_, fun l hl => ?_⟩
  · obtain ⟨w, rfl⟩ := g.surjective w
    rw [cj, mem, mem]; exact map_eq_iff_forall_apply_mem_iff.1 e w
  · show l ((k ^ n) (g z)) = l (g z)
    rw [cj]
    exact h (l ∘ g) ⟨hl.1.comp c, fun w n => hl.2.1 _ (mt (mem w).1 n), fun u a v b => (congrArg l (map_mul g u v)).trans (hl.2.2 _ ((mem u).2 a) _ ((mem v).2 b))⟩
theorem node_of_le {G G' : Subgroup (MulAut Y.Q)} (le : G ≤ G') {x} (h : HoldsForPowersOnAllLayers p G' x) : HoldsForPowersOnAllLayers p G x := ⟨h.1, fun O n cr m =>
  let ⟨P', _, i, H⟩ := h.2 O n cr m
  ⟨P' ⊓ G, inf_le_right, by simpa [inf_eq_right.2 le] using Subgroup.relIndex_inter_ne_zero i G, fun k mk => H k mk.1⟩⟩
variable {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : SurfaceGroupOuterActions.Fam p Z.E}
variable (Z) in
theorem continuous_kappa (e : Z.E) : Continuous (Z.κ e) := (k_con Z).comp (.prodMk_right e)
theorem continuous_of_mem_Sd : ∀ k ∈ GeometricInertiaUnion 𝓦, Continuous k := by rintro _ ⟨_, _, e, _, _, rfl⟩; exact continuous_kappa Z e
theorem conj_mem_Sd (sw : IsInertiaFamily 𝓦 Θ) (e' : Z.E) : ∀ k ∈ GeometricInertiaUnion 𝓦, (Z.κ e')⁻¹ * k * Z.κ e' ∈ GeometricInertiaUnion 𝓦 := by
  rintro _ ⟨I, hI, e, he, pe, rfl⟩
  exact ⟨_, (sw.2.2.1 I hI).2.2.1 e'⁻¹, _, ⟨e, he, rfl⟩, by simp [pe], by simp⟩
theorem Hm_kappa_ch (h2 : ∀ e, Z.H2 e) (e : Z.E) : HasMultiplier₂ (Z.κ e) (ch e) := ⟨continuous_kappa Z e, (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (h2 e)⟩
theorem Hm_one_of_mem_Sd (h2 : ∀ e, Z.H2 e) : ∀ k ∈ GeometricInertiaUnion 𝓦, HasMultiplier₂ k 1 := by
  rintro _ ⟨_, _, e, _, pe, rfl⟩
  have := Hm_kappa_ch h2 e
  rwa [ch, pe, map_one] at this
theorem exists_Lg_pow_of_mem_zpowers {U : Subgroup Y.Q} {s : MulAut Y.Q} {G : Subgroup (MulAut Y.Q)} (u : IsNormalizedPowerSubgroup D s U G) {k} (m : k ∈ D) : ∀ k' ∈ Subgroup.zpowers k, ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm U (k' ^ n) N := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨n, n0, a⟩ := u.2.2.1 k m
  exact ⟨n, n0, (u.2.2.2.1 _ (by simpa [← zpow_natCast, ← zpow_mul, mul_comm] using G.zpow_mem a z)).2⟩
theorem proTwoSectionsEllipticCurve_of_logKernelRoots (vu : InertiaLongWordsVanish) (c6 : C6) (xp : InertiaLogKernelRoots) (f1 : F1) (uf : UF') : GeometricInertiaCommonNode := fun p _ Y Z 𝓦 Θ h2 sw so mo => by
  by_cases w : ∃ W, W2 (GeometricInertiaUnion 𝓦) W
  · have hD := continuous_of_mem_Sd (𝓦 := 𝓦)
    obtain ⟨x, hx⟩ := uf p Y (LogarithmCommonKernel (GeometricInertiaUnion 𝓦)) (GeometricInertiaUnion 𝓦) ⟨⟨fun U o => ⟨commonKernel_saturated hD o, fun U' le o' => Xk_mono hD o o' le⟩, by
        rintro _ ⟨q, rfl⟩
        rw [← k_j Z q]; exact Ks_Xk_of_normalizes (continuous_kappa Z _) (conj_mem_Sd sw _)⟩, fun k m => ⟨fun k' m' O cr => by
        obtain ⟨P, -, u⟩ := (vu p Y Z 𝓦 Θ h2 sw so).2 O cr
        exact exists_Lg_pow_of_mem_zpowers (u 1) m k' m', Hm_one_of_mem_Sd h2 k m, by
        obtain ⟨_, _, e, _, _, rfl⟩ := m
        exact Ks_Xk_of_normalizes (continuous_kappa Z _) (conj_mem_Sd sw _), xp p Y Z 𝓦 Θ h2 sw so mo k m⟩, c6 p Y Z 𝓦 Θ h2 sw so mo⟩ rfl w
    exact ⟨x, fun k m => node_of_le le_sup_left (hx k m)⟩
  · exact f1 p Y Z 𝓦 Θ h2 sw so mo (not_exists.1 w)
end ProPGrothendieck.SO.F
