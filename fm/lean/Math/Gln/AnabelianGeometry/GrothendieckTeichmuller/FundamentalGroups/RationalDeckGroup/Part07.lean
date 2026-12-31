import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem df_punct (q : ℂ) {r : ℝ} (hr : 0 < r) : IsPathConnected (Metric.ball q r \ {q}) := by
  have c := ((convex_halfSpace_re_lt (Real.log r)).isPathConnected
    ⟨(Real.log r - 1 : ℝ), by simp⟩).image (f := fun z => q + Complex.exp z) (by fun_prop)
  convert c using 1
  ext w
  constructor
  · rintro ⟨h, n⟩
    have n' : w - q ≠ 0 := sub_ne_zero.2 n
    refine ⟨Complex.log (w - q), ?_, by simp [Complex.exp_log n']⟩
    show (Complex.log (w - q)).re < _
    rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 n') (mem_ball_iff_norm.1 h)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_ball_iff_norm.2 ?_, by simp⟩
    rw [add_sub_cancel_left, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hz

theorem umap_ucls_eq_ucls_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {a b : A}
    (p : Path a b) : umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ p
theorem ucls_eq_of_forall_eq {A : Type} [TopologicalSpace A] {x y x' y' : A} (p : Path x y) (q : Path x' y')
    (h : ∀ s, p s = q s) : discretePathClass p = discretePathClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  rw [Path.ext (funext h)]

theorem DF_of_Lib (L : BaseFacts) : DiscreteSetFilling := by
  intro Y Y' _ _ ζ ζ' i hζ hζ' hi ev
  have op : ∀ S : Set ℂ, Set.range ζ ⊆ S → IsOpen S := fun S hS => isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [eventually_nhdsWithin_iff.1 (ev z)] with w h
    by_cases e : w = z
    exacts [e ▸ hz, hS (h e)]
  have sub : Set.range ζ ⊆ Set.range ζ' := by rintro _ ⟨y, rfl⟩; exact ⟨i y, hi y⟩
  have oe : IsOpenEmbedding ζ' := ⟨hζ', op _ sub⟩
  let φ := hζ.toHomeomorph
  have ie : IsEmbedding i := IsEmbedding.of_comp i.continuous hζ'.continuous (by
    rwa [show ζ' ∘ i = ζ from funext hi])
  let W := Set.range i
  let h : Y ≃ₜ W := ie.toHomeomorph
  have hW : ∀ p, p ∈ W ↔ ζ' p ∈ Set.range ζ := fun p =>
    ⟨by rintro ⟨y, rfl⟩; exact ⟨y, (hi y).symm⟩, fun ⟨y, e⟩ => ⟨y, hζ'.injective ((hi y).trans e)⟩⟩
  have hs : ∀ w : W, ζ (h.symm w) = ζ' w := fun w => by
    rw [← hi]; exact congrArg (fun w : W => ζ' w) (h.apply_symm_apply w)
  have oW : IsOpen W := by
    rw [show W = ζ' ⁻¹' Set.range ζ from Set.ext hW]
    exact (op _ subset_rfl).preimage hζ'.continuous
  have n' : T.HasSimplyConnectedBasis Y' := (L.ta.hNiceOf _ (L.ta.hThin ℂ _ (op _ sub)).1).2.2 Y' _
    hζ'.toHomeomorph.isLocalHomeomorph
  have bl : ∀ p, ∀ U ∈ 𝓝 p, ∃ r > 0, ∀ z ∈ Metric.ball (ζ' p) r,
      z ∈ ζ' '' U ∧ (z ≠ ζ' p → z ∈ Set.range ζ) := fun p U hU =>
    Metric.mem_nhds_iff.1 (inter_mem (oe.image_mem_nhds.2 hU) (eventually_nhdsWithin_iff.1 (ev _)))
  have fat : T.IsLocallyNonseparatingDenseOpen W := ⟨oW, fun p U hU => by
    obtain ⟨r, hr, b⟩ := bl p U hU
    refine ⟨ζ' ⁻¹' Metric.ball (ζ' p) r, hζ'.continuous.continuousAt (Metric.ball_mem_nhds _ hr),
      fun z hz => (hζ'.injective.mem_set_image).1 (b _ hz).1, hζ'.isInducing.isPathConnected_iff.2 ?_⟩
    have : ζ' '' (ζ' ⁻¹' Metric.ball (ζ' p) r ∩ W) = Metric.ball (ζ' p) r ∩ Set.range ζ := by
      ext z
      constructor
      · rintro ⟨y, ⟨a, c⟩, rfl⟩; exact ⟨a, (hW y).1 c⟩
      · rintro ⟨a, y, rfl⟩; exact ⟨i y, ⟨by simpa [hi] using a, y, rfl⟩, hi y⟩
    rw [this]
    by_cases m : ζ' p ∈ Set.range ζ
    · rw [Set.inter_eq_left.2 fun z hz => by
        by_cases e : z = ζ' p
        exacts [e ▸ m, (b z hz).2 e]]
      exact Metric.isPathConnected_ball hr
    · convert df_punct (ζ' p) hr using 1
      ext z
      exact ⟨fun a => ⟨a.1, fun e => m (Set.mem_singleton_iff.1 e ▸ a.2)⟩, fun a => ⟨a.1, (b z a.1).2 a.2⟩⟩⟩
  refine ⟨?_, fun x => ⟨fun y g hg => ?_, fun N cN hN g hg e => ?_⟩⟩
  · have d : DiscreteTopology ((Set.range ζ)ᶜ : Set ℂ) := discreteTopology_subtype_iff.2 fun z _ =>
      inf_principal_eq_bot.2 (by rw [compl_compl]; exact ev z)
    have c : ((Set.range ζ)ᶜ : Set ℂ).Countable := countable_of_Lindelof_of_discrete
    have := c.isPathConnected_compl_of_one_lt_rank (by simp)
    rw [compl_compl, ← Set.image_univ] at this
    exact pathConnectedSpace_iff_univ.2 (hζ.isInducing.isPathConnected_iff.2 this)
  · obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := (L.ta.hFillOn Y' W (L.ta.hNiceOf _ n').1 fat (h x) (h y)).1 hg
    refine ⟨_, ⟨(p.map h.symm.continuous).cast (by simp) (by simp), rfl⟩, ?_⟩
    rw [umap_ucls_eq_ucls_map, umap_ucls_eq_ucls_map]
    exact ucls_eq_of_forall_eq _ _ fun s => congrArg Subtype.val (h.apply_symm_apply (p s))
  · have := L.ta.hFillKer Y' W (L.ta.hNiceOf _ n').1
      (L.ta.hNiceOf _ ((L.ta.hNiceOf _ n').2.1 W oW)).1 fat (h x)
      (N.comap (profinitePathMap (h.symm : C(W, Y))).toMonoidHom) (cN.preimage (profinitePathMap _).continuous) ?_
      (profinitePathMap (h : C(Y, W)) g) (P.map (h : C(Y, W)) hg) ((profinitePathMap_comp _ _ g).symm.trans e)
    · have e2 : profinitePathMap (h.symm : C(W, Y)) (profinitePathMap (h : C(Y, W)) g) = g := by
        rw [← profinitePathMap_comp]; convert gmap_id_apply g; ext; simp
      exact e2 ▸ this
    intro p hp
    obtain ⟨r, hr, b⟩ := bl p _ univ_mem
    refine ⟨ζ' ⁻¹' Metric.ball (ζ' p) r, hζ'.continuous.continuousAt (Metric.ball_mem_nhds _ hr),
      fun w γ t hγ => ?_⟩
    have R : ∀ z, ‖z - ζ' p‖ ∈ Set.Ioo 0 r → z ∈ Set.range ζ := fun z hz =>
      (b z (mem_ball_iff_norm.2 hz.2)).2 (sub_ne_zero.1 (norm_pos_iff.1 hz.1))
    have hR : ∀ s, ‖ζ (h.symm (γ s)) - ζ' p‖ ∈ Set.Ioo 0 r := fun s => by
      rw [hs]
      exact ⟨norm_pos_iff.2 (sub_ne_zero.2 fun e => hp (hζ'.injective e ▸ (γ s).2)),
        mem_ball_iff_norm.1 (hγ ⟨s, rfl⟩)⟩
    have h0 := hR 0
    rw [γ.source] at h0
    have nc : ∀ s : ℝ, ‖unitCirclePoint₂ s‖ = 1 := fun s => by simp [unitCirclePoint₂, Complex.norm_exp]
    let Γ : Path (φ (h.symm w)) (φ (h.symm w)) := ⟨⟨fun s => ⟨ζ' p + unitCirclePoint₂ s * (ζ (h.symm w) - ζ' p),
      R _ (by simpa [nc] using h0)⟩, by unfold unitCirclePoint₂; fun_prop⟩, Subtype.ext (by simp [unitCirclePoint₂, φ]),
      Subtype.ext (by simp [unitCirclePoint₂, φ])⟩
    obtain ⟨m, hm⟩ := L.ta.hRing1 (· ∈ Set.range ζ) (ζ' p) _ Set.ordConnected_Ioo (by simp) R _ Γ
      (γ.map (φ.continuous.comp h.symm.continuous)) (fun _ => rfl) hR
    let Γ' : Path (h.symm w) (h.symm w) := (Γ.map φ.symm.continuous).cast (by simp) (by simp)
    let t' : Path x (h.symm w) := (t.map h.symm.continuous).cast (by simp) rfl
    have e1 : profinitePathMap (h.symm : C(W, Y)) (cls γ) = cls Γ' ^ m := by
      have := congrArg (fun u => Hat.of (umap (φ.symm : C(_, Y)) u)) hm
      simp only [map_zpow, umap_ucls_eq_ucls_map] at this
      rw [gmap_cls_eq_cls_map, cls_cast]
      exact (cls_congr _ _ fun s => (φ.symm_apply_apply _).symm).trans this
    have e2 : profinitePathMap (h.symm : C(W, Y)) (cls t) = cls t' := by rw [gmap_cls_eq_cls_map, cls_cast]
    have := N.zpow_mem (hN _ ⟨p, rfl⟩ (fun a => hp ((hW p).2 a)) _ Γ' t'
      (fun z n l => R z ⟨norm_pos_iff.2 (sub_ne_zero.2 n), l.trans_lt h0.2⟩)
      fun s => congrArg Subtype.val (φ.apply_symm_apply (Γ s))) m
    show profinitePathMap (h.symm : C(W, Y)) _ ∈ N
    rw [map_mul, map_mul, map_inv, e1, e2]
    convert this using 1
    simpa using (conj_zpow (a := (cls t')⁻¹) (b := cls Γ') (i := m)).symm

end PadicSections.GrothendieckTeichmullerTheory.R
