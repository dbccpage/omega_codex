import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Ascent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootDualNorms.LayerNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
theorem l2_of (ro : RootsMapOntoRoots) (tw : SaturatedKernelRootTower) (t1 : SO.U.T1) (rt : SO.U.UnipotentRoots) : L2 := by
  intro p _ Y D hD vu k k0 mx rz O cr
  have td := tw p Y D hD vu k k0 mx
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨a1, a2, -⟩ := SO.U.t0_of p Y _ O td.1 cr.1
  choose n n0 q mq T using fun t : D => t1 p Y _ O t.1 td.1 cr.1 (hD _ t.2).2.1 (fun κ m => vu κ (Subgroup.zpowers_le.2 t.2 m)) (td.2 _ t.2).1 (td.2 _ t.2).2
  obtain ⟨u, hu⟩ : ∃ u : D → MulAut Y.Q, ∀ t, u t = t.1 ^ n t * conj (q t) := ⟨_, fun _ => rfl⟩
  replace T t := T t _ (hu t)
  have hm t : HasMultiplier₂ (u t) 1 := by simpa [← hu] using multiplier_Hm_mul (hasMultiplier_pow (hD _ t.2).2 (n t)) (hasMultiplier_conj_one (q t))
  have an := antitone_nat_of_succ_le fun i => (a1 i).2.2.1
  have ke : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → FrattiniTowerIntersection (SaturatedRootWordKernelSum D k) O ≤ V → V ≤ O → ∀ t, IsOpenInvariant (u t) V := fun V oV hV le t => ⟨oV, fun y => (em (y ∈ O)).elim
    (fun m => by rw [← inv_mul_cancel_right (u t y) y, V.mul_mem_cancel_left (hV (((T t).1.2 y).2 m))]) fun m => iff_of_false (fun w => m (((T t).1.2 y).1.1 (le w))) fun w => m (le w)⟩
  have G : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → FrattiniTowerIntersection (SaturatedRootWordKernelSum D k) O ≤ V → V ≤ O → ∀ t, HasMultiplier₂ (u t) 1 ∧ IsOpenInvariant (u t) V ∧ ∃ N, IsUnipotentLogarithm V (u t) N ∧ ∀ l, IsZeroExtendedHom V l → N l = (n t : ℂ_[p]) • lg t.1 l := fun V oV hV le t => by
    obtain ⟨i, hi⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (FrattiniTowerStep (SaturatedRootWordKernelSum D k) O i : Set Y.Q)) an.directed_ge (fun i => Subgroup.isClosed_of_isOpen _ (a1 i).1)
      (U := V) fun y w => oV.mem_nhds (hV (Subgroup.mem_iInf.2 (Set.mem_iInter.1 w)))
    obtain ⟨N, g⟩ := rk_up (show FrattiniTowerStep (SaturatedRootWordKernelSum D k) O i ≤ V from hi) (hm t).1 (ke V oV hV le t) (ke _ (a1 i).1 (iInf_le _ i) ((an i.zero_le).trans_eq rfl) t) ((T t).2 i)
    refine ⟨hm t, ke V oV hV le t, N, g, fun l h => ?_⟩
    have := P.log_pow_form_eq_smul g 1 h
    rw [pow_one, one_smul, hu, log_pow_mul_conj (hD _ t.2).1 oV _ _ h] at this
    exact this.symm
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, l, y, len, rd, ⟨hl, μ, dz, em'⟩, rfl⟩
  obtain ⟨t₀, mt₀, r, c, i, j, g₀, -, rt₀, rfl⟩ := rd
  have my : (c i).1 * (c j).1⁻¹ ∈ O := mul_mem (c i).2 (inv_mem (c j).2)
  generalize hy : (c i).1 * (c j).1⁻¹ = y at *
  obtain ⟨c₀, ec⟩ := (isPairingDual_iff hI cr.1 my μ).1 dz
  have el : l = zC p c₀ • (zC p ∘ I O y) := funext fun x => by
    by_cases m : x ∈ O
    · rw [em' ⟨x, m⟩, ec ⟨x, m⟩]; simp
    · rw [hl.2.1 x m, Pi.smul_apply, Function.comp_apply, (u_ho hI cr.1 my).2.1 x m]; simp
  have hoy := isForm_padicComplex_comp (p := p) (u_ho hI cr.1 my)
  rw [SetLike.mem_coe, el, word_lg_smul hD cr.1 hoy]
  refine Submodule.smul_mem _ _ ?_
  by_cases bo : SaturatedLogarithmImage D O = O
  · rw [rk_b0 hD cr.1 hI mx (bo.ge my) len]; exact zero_mem _
  have hO := G O cr.1 (iInf_le_of_le 0 le_rfl) le_rfl
  have my₀ : y ^ n ⟨t₀, mt₀⟩ ∈ O := pow_mem my _
  have nm : C.IsUniversalNormForm (FrattiniTowerIntersection (SaturatedRootWordKernelSum D k) O) O (w.foldr (fun t f => f ∘ u t - f) (I O (y ^ n ⟨t₀, mt₀⟩))) := fun V le oV hV => by
    obtain ⟨y', my', M, M0, y₁, rd₁, b1, b2⟩ := rk_tw hD vu rt ro le mt₀ (mq ⟨t₀, mt₀⟩) (hu ⟨t₀, mt₀⟩) (ke V oV hV le _) ((G V oV hV le ⟨t₀, mt₀⟩).2.2.imp fun _ => And.left) (Ke_of_Cr cr (hD _ mt₀).2.1) g₀ rt₀ i j bo
    rw [hy] at b2
    obtain ⟨l', co, z⟩ := exists_corestriction_foldr_comp_sub_pairing hD mx rz hI cr.1 oV le u n hO (G V oV hV le) w len M0 my₀ my' rd₁ b1 b2
    exact ⟨l', co, fun h mh => z h (a2 V oV hV mh)⟩
  have e := l2_st hD cr.1 (fun w h l a => logWord_eq_zero_of_lt_length hD cr.1 mx a h) u n (fun t => (hO t).2.2) w len (isForm_padicComplex_comp (p := p) (u_ho hI cr.1 my₀))
  have e2 : w.foldr (lg ·.1) (zC p ∘ I O (y ^ n ⟨t₀, mt₀⟩)) = (n ⟨t₀, mt₀⟩ : ℂ_[p]) • w.foldr (lg ·.1) (zC p ∘ I O y) := by
    rw [pairing_pow_left hI cr.1 my, show zC p ∘ ((n ⟨t₀, mt₀⟩ : ℤ_[p]) • I O y) = (n ⟨t₀, mt₀⟩ : ℂ_[p]) • (zC p ∘ I O y) from funext fun x => by simp, word_lg_smul hD cr.1 hoy]
  rw [← cast_comp_foldr_comp_sub, e2, smul_smul] at e
  have ne : (((w.map n).prod : ℕ) : ℂ_[p]) * (n ⟨t₀, mt₀⟩ : ℂ_[p]) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (List.prod_ne_zero fun a => by
    obtain ⟨t, -, b⟩ := List.mem_map.1 a
    exact n0 t b)) (Nat.cast_ne_zero.2 (n0 _))
  rw [← inv_smul_smul₀ ne (w.foldr (lg ·.1) (zC p ∘ I O y)), ← e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (foldr_comp_sub_pairing_eq_pairing hI cr.1 u (fun t => ⟨(hO t).1, (hO t).2.1⟩) w my₀).2 ▸ u_ho hI cr.1 (foldr_comp_sub_pairing_eq_pairing hI cr.1 u (fun t => ⟨(hO t).1, (hO t).2.1⟩) w my₀).1, nm, rfl⟩)
end ProPGrothendieck.SO.A
