import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem continuous_signedTranslation (s : ℤˣ) : Continuous (oo s) := by
  refine continuous_matrix ?_
  rintro (i | i) (j | j) <;> simp only [oo, aff, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply] <;> fun_prop

theorem oo_one_zero : oo 1 (zv 0) = 1 := by
  have : zv 0 = 0 := by ext k; simp [zv]
  rw [this, ← fromBlocks_one]; simp only [oo, aff, Units.val_one, one_smul, smul_zero]; rfl

theorem affineCompletion_loop (e : El) {K : Type} [Finite K] (x : X K) (u : K) (p : Path (fb0 x u) (fb0 x u)) :
    e.PointMovesAlone x u 1 0 (e.w (profinitePathMap (fb x u) (cls p))) :=
  ⟨_, p, by ext k; simp [rv, fb0], rfl⟩

theorem exists_nhds_one_oo_mem_imp_eq_one_and_nsmul (zd : ProfiniteRingProperties) (n : ℕ) (hn : 0 < n) :
    ∃ W ∈ 𝓝 (1 : M3), ∀ s t, oo s (zv t) ∈ W → s = 1 ∧ ∃ t0 : Fin 2 → ℤ, t = n • t0 := by
  obtain ⟨-, c4, d4, -⟩ := zd.2 4 (by norm_num)
  obtain ⟨-, c, d, -⟩ := zd.2 (2 * n) (by omega)
  refine ⟨{A | ((4 : ℕ) : ProfiniteIntegerRing₂) ∣ A (.inl 0) (.inl 0) - 1} ∩
    ⋂ k : Fin 2, {A | ((2 * n : ℕ) : ProfiniteIntegerRing₂) ∣ A (.inr ()) (.inl k)}, IsOpen.mem_nhds ?_ ?_, ?_⟩
  · refine IsOpen.inter (c4.isOpen.preimage (f := fun A : M3 => A (.inl 0) (.inl 0) - 1) (by fun_prop))
      (isOpen_iInter_of_finite fun k =>
        c.isOpen.preimage (f := fun A : M3 => A (.inr ()) (.inl k)) (by fun_prop))
  · refine ⟨by simp, Set.mem_iInter.2 fun k => by simp⟩
  · rintro s t ⟨h1, h2⟩
    constructor
    · rcases Int.units_eq_one_or s with h | h
      · exact h
      · subst h
        have : ((4 : ℕ) : ProfiniteIntegerRing₂) ∣ ((-2 : ℤ) : ProfiniteIntegerRing₂) := by
          convert h1.out using 1
          simp [oo, aff]; norm_num
        have := (d4 _).1 this
        omega
    · have : ∀ k, ∃ a : ℤ, t k = n * a := fun k => by
        have h := (Set.mem_iInter.1 h2 k).out
        have : ((2 * n : ℕ) : ProfiniteIntegerRing₂) ∣ ((2 * t k : ℤ) : ProfiniteIntegerRing₂) := by
          convert h using 1
          simp [oo, aff, zv]
        obtain ⟨a, ha⟩ := (d _).1 this
        exact ⟨a, by push_cast at ha; linarith⟩
      choose a ha using this
      exact ⟨a, by ext k; simp [ha]⟩

theorem mem_fibreImage_iff_monodromy_eq_one (L : BaseFacts) (k2 : K2) (zd : ProfiniteRingProperties) (e : El) (K : Type) [Finite K] (x : X K) (u : K)
    (y : G (MM K)) :
    y ∈ e.w '' (profinitePathMap (fb x u) '' ProfiniteFundamentalGroup (fb0 x u)) ↔ IsPointPushingLoop (e.Wm K x) (.inr u) y ∧ e.om x u y = 1 := by
  obtain ⟨ex, hm, hc⟩ := k2 e K x u
  have co : ContinuousOn (e.om x u) {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} :=
    (e.omega_compatibility K x u).1.mono fun y hy => hy.1
  have cw : Continuous (e.w (K := K)) := (profinitePathMap (e.Wm K)).continuous
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have cl := co.preimage_isClosed_of_isClosed (hc ▸ isClosed_closure) (isClosed_singleton (x := 1))
    refine P.ind (cl.preimage (cw.comp (profinitePathMap (fb x u)).continuous)) (fun p => ?_) (mem_Pi.1 hr)
    have h := affineCompletion_loop e x u p
    exact ⟨hc ▸ subset_closure ⟨_, _, h⟩, (hm _ _ _ h).1.trans oo_one_zero⟩
  · rintro ⟨hy, h1⟩
    have cp : IsCompact (ProfiniteFundamentalGroup (fb0 x u) : Set (G (MovingPointFibre x u))) :=
      (Subgroup.isClosed_topologicalClosure _).isCompact
    refine closure_minimal (s := {q | e.PointMovesAlone x u 1 0 q}) ?_
      ((cp.image (profinitePathMap (fb x u)).continuous).image cw).isClosed ?_
    · rintro _ ⟨z, p, hz, rfl⟩
      obtain rfl : z = fb0 x u := by
        refine Subtype.ext (Subtype.ext (Prod.ext z.2.1 (funext fun i => ?_)))
        by_cases h : i = u
        · subst h; rw [hz]; ext k; simp [rv, fb0]
        · exact z.2.2 i h
      exact ⟨_, ⟨_, mem_Pi.2 (cls_mem p), rfl⟩, rfl⟩
    refine ((L.p1.cl (G (MM K)) (G (MM K))).2.2.2.1 _ y).2 fun N => ?_
    have hn : 0 < N.toSubgroup.index := by
      have := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    obtain ⟨W, hW, hw⟩ := exists_nhds_one_oo_mem_imp_eq_one_and_nsmul zd _ hn
    have sub : {q | ∃ s t, e.PointMovesAlone x u s t q} ⊆ {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} := hc ▸ subset_closure
    have ne : (𝓝[{q | ∃ s t, e.PointMovesAlone x u s t q}] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hc ▸ hy)
    have e1 : ∀ᶠ q in 𝓝[{q | ∃ s t, e.PointMovesAlone x u s t q}] y, e.om x u q ∈ W :=
      ((co y hy).mono sub) (h1 ▸ hW)
    have e2 : ∀ᶠ q in 𝓝[{q | ∃ s t, e.PointMovesAlone x u s t q}] y, q⁻¹ * y ∈ N :=
      mem_nhdsWithin_of_mem_nhds ((N.isOpen.preimage (f := fun q => q⁻¹ * y) (by fun_prop)).mem_nhds
        (by simp))
    obtain ⟨q, ⟨h2, h3⟩, s, t, hq⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    rw [(hm _ _ _ hq).1] at h2
    obtain ⟨rfl, t0, rfl⟩ := hw _ _ h2
    obtain ⟨q0, h0⟩ := ex 1 t0
    have pw : ∀ m : ℕ, e.PointMovesAlone x u 1 (m • t0) (q0 ^ m) := fun m => by
      induction m with
      | zero =>
        have := affineCompletion_loop e x u (Path.refl _)
        simpa only [cls_refl, El.w, map_one, zero_smul, pow_zero] using this
      | succ m ih =>
        have := (hm _ _ _ ih).2.2 _ _ _ h0
        simpa only [mul_one, Units.val_one, one_smul, succ_nsmul, pow_succ] using this
    refine ⟨q * (q0 ^ N.toSubgroup.index)⁻¹, ?_, ?_⟩
    · have := (hm _ _ _ hq).2.2 _ _ _ (hm _ _ _ (pw N.toSubgroup.index)).2.1
      simpa only [Set.mem_ofPred_eq, mul_one, add_neg_cancel] using this
    · rw [_root_.mul_inv_rev, inv_inv, mul_assoc]
      exact mul_mem (Subgroup.pow_index_mem N.toSubgroup q0) h3

theorem monodromy_image_pointPushingLoops (k2 : K2) (zd : ProfiniteRingProperties) (e : El) (K : Type) [Finite K] (x : X K) (u : K) :
    e.om x u '' {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} = RaO := by
  obtain ⟨ex, hm, hc⟩ := k2 e K x u
  have co : ContinuousOn (e.om x u) {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} :=
    (e.omega_compatibility K x u).1.mono fun y hy => hy.1
  rw [hc] at co ⊢
  apply Set.Subset.antisymm
  · have hO : RaO = ⋃ s : ℤˣ, Set.range (oo s) := by
      ext A; simp only [RaO, Set.mem_iUnion, Set.mem_range, oo, Set.mem_ofPred_eq, eq_comm]
    have cO : IsClosed RaO := hO ▸ isClosed_iUnion_of_finite fun s =>
      (isCompact_range (continuous_signedTranslation s)).isClosed
    refine co.image_closure.trans (closure_minimal ?_ cO)
    rintro _ ⟨q, ⟨s, t, hq⟩, rfl⟩
    exact ⟨s, zv t, (hm _ _ _ hq).1⟩
  · rintro _ ⟨s, t, rfl⟩
    have cl := ((isClosed_closure.isCompact.image_of_continuousOn co).isClosed).preimage (continuous_signedTranslation s)
    have dz : DenseRange zv := DenseRange.piMap (f := fun _ : Fin 2 => (Int.cast : ℤ → ProfiniteIntegerRing₂)) fun _ => zd.1
    refine closure_minimal ?_ cl (dz t)
    rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := ex s t
    exact ⟨q, subset_closure ⟨s, t, hq⟩, (hm _ _ _ hq).1⟩

end PadicSections.GrothendieckTeichmullerTheory.R
