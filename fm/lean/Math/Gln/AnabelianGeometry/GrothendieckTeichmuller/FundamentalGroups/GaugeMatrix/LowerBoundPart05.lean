import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.LowerBoundPart04

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem exists_path_lift_mk_eq_zz_sq {K : Type} [Finite K] (x : AuxiliaryTupleSpace K) (hn : ∀ i, ‖x.1 i‖ ≤ 1 / 2) (c : ℂ) (hc : c ≠ 0)
    (a : PlaneConfiguration (Option K)) (ha : ∀ o, a.1 o = c * o.elim 0 fun i => zz Complex.I (x.1 i) ^ 2)
    (q : Path a a) : ∃ (y : AuxiliaryTupleSpace K) (p : Path x y), (∀ i, y.1 i = x.1 i ∨ y.1 i = - x.1 i) ∧
      ∀ t (b : PlaneConfiguration (Option K)), (∀ o, b.1 o = c * o.elim 0 fun i => zz Complex.I ((p t).1 i) ^ 2) →
        mk (q t) = mk b := by
  have := Fintype.ofFinite K
  have hq : ∀ o, Continuous fun t => (q t).1 o := fun o =>
    (continuous_apply o).comp (continuous_subtype_val.comp q.continuous)
  have ea : ∀ i, (a.1 (some i) - a.1 none) / c = zz Complex.I (x.1 i) ^ 2 := fun i => by
    rw [ha, ha]; simp only [Option.elim]; field_simp; ring
  have nz : ∀ i t, ((q t).1 (some i) - (q t).1 none) / c ≠ 0 := fun i t =>
    div_ne_zero (sub_ne_zero.2 fun e => by simpa using (q t).2 e) hc
  choose η h0 hη using fun i => exists_continuous_zz_sq_lift ⟨fun t => ((q t).1 (some i) - (q t).1 none) / c,
    ((hq _).sub (hq _)).div_const c⟩ (nz i) (x.1 i) (by simpa using ea i)
  replace hη : ∀ i t, zz Complex.I (η i t) ^ 2 = ((q t).1 (some i) - (q t).1 none) / c := hη
  let ζ : unitInterval → K → V := fun t i => η i t
  have cζ : Continuous ζ := continuous_pi fun i => (η i).continuous
  have lin : ∀ t, dgeLin (ζ t) := fun t => by
    refine ⟨fun i e => nz i t (by rw [← hη, show η i t = 0 from e]; simp [zz]), fun i j ij => ?_⟩
    have : zz Complex.I (η i t) ^ 2 ≠ zz Complex.I (η j t) ^ 2 := by
      rw [hη, hη]
      intro e
      exact ij (Option.some.inj ((q t).2 (sub_left_inj.1 ((div_left_inj' hc).1 e))))
    refine ⟨fun e => this ?_, fun e => this ?_⟩
    · rw [show η i t = η j t from sub_eq_zero.1 e]
    · rw [show η i t = - η j t from eq_neg_of_add_eq_zero_left e]
      simp [zz]; ring
  let m : unitInterval → ℝ := fun t => max 1 (2 * ‖ζ t‖)
  have m0 : ∀ t, 0 < m t := fun t => lt_max_of_lt_left one_pos
  have cm : Continuous m := by fun_prop
  let Γ : C(unitInterval, AuxiliaryTupleSpace K) := ⟨fun t => ⟨(m t)⁻¹ • ζ t, lin_smul_of_ne_zero (lin t) (inv_pos.2 (m0 t)).ne', fun i => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 (m0 t)).le, inv_mul_lt_iff₀ (m0 t)]
    have := norm_le_pi_norm (ζ t) i
    have : 2 * ‖ζ t‖ ≤ m t := le_max_right _ _
    linarith [m0 t]⟩, ((cm.inv₀ fun t => (m0 t).ne').smul cζ).subtype_mk _⟩
  have sm : ∀ t, (∀ i, ‖ζ t i‖ ≤ 1 / 2) → (Γ t).1 = ζ t := fun t h => by
    have : ‖ζ t‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 h
    change (max 1 (2 * ‖ζ t‖))⁻¹ • ζ t = _
    rw [max_eq_left (by linarith)]; simp
  have e1 : ∀ i, ζ 1 i = x.1 i ∨ ζ 1 i = - x.1 i := fun i =>
    (sub_or_add_eq_zero_of_zz_sq_eq (v := η i 1) (w := x.1 i) (by rw [hη, q.target, ea])).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
  have e0 : ζ 0 = x.1 := funext h0
  refine ⟨Γ 1, ⟨Γ, Subtype.ext ((sm 0 (e0 ▸ hn)).trans e0), rfl⟩, ?_, fun t b hb => ?_⟩
  · rw [sm 1 fun i => by rcases e1 i with h | h <;> simpa [h] using hn i]
    exact e1
  · have mc : (((m t)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 (m0 t)).ne'
    refine conf_mk_eq_mk_of_affine ((((m t)⁻¹ : ℝ) : ℂ) ^ 2) (-((((m t)⁻¹ : ℝ) : ℂ) ^ 2 * (q t).1 none)) (pow_ne_zero 2 mc) fun o => ?_
    rw [hb]
    cases o with
    | none => simp
    | some i =>
      change c * zz Complex.I ((m t)⁻¹ • η i t) ^ 2 = _
      rw [complexCoord_smul, mul_pow, hη]
      field_simp
      ring

variable (e : El) {K : Type} [Finite K]

theorem exists_mem_dn_inter_ker_gmap_fg_optionLabelEmbedding_eq (hy : Hy) (x : AuxiliaryTupleSpace K) (hn : ∀ i, ‖x.1 i‖ ≤ 1 / 2) :
    ∀ c ∈ ProfiniteFundamentalGroup (fg (optionLabelEmbedding K) (e.Wm K (auxiliaryTupleMap K x))), ∃ d ∈ e.AuxiliaryModuliSubset (auxiliaryTupleMap K x) ∩ {d | profinitePathMap (fg (emptyLabelEmbedding K)) d = 1},
      profinitePathMap (fg (optionLabelEmbedding K)) d = c := by
  intro c hc
  refine P.ind (S := profinitePathMap (fg (optionLabelEmbedding K)) '' (e.AuxiliaryModuliSubset (auxiliaryTupleMap K x) ∩ {d | profinitePathMap (fg (emptyLabelEmbedding K)) d = 1}))
    ((isClosed_closure.inter (isClosed_eq (profinitePathMap _).continuous continuous_const)).isCompact.image
      (profinitePathMap _).continuous).isClosed (fun γ => ?_) (mem_Pi.1 hc)
  obtain ⟨C, c, hc, C0, C1, Ce⟩ := exists_sign_invariant_homotopy_gaugeLowerBound e (K := K)
  let f0 : C(AuxiliaryTupleSpace K, M (Option K)) := mk.comp (C.comp ⟨fun w => (0, w), by fun_prop⟩)
  let f1 : C(AuxiliaryTupleSpace K, M (Option K)) := (fg (optionLabelEmbedding K)).comp ((e.Wm K).comp (auxiliaryTupleMap K))
  let F : f0.Homotopy f1 := ⟨mk.comp C, fun _ => rfl, C1⟩
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (hy.tb.hMkK (Option K) (C (0, x)) (C (0, x)) (.refl _) (.refl _)).1
    ⟨((F.evalAt x).trans γ).trans (F.evalAt x).symm, rfl⟩
  have hq' : cls (q.map mk.continuous) = (cls (F.evalAt x))⁻¹ * (cls γ * cls (F.evalAt x)) := by
    rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls] at hq
    rw [← cls_symm]
    exact (congrArg Hat.of hq).trans ((cls_trans _ _).trans (congrArg _ (cls_trans _ _)))
  obtain ⟨y, p, hs, hp⟩ := exists_path_lift_mk_eq_zz_sq x hn c hc _ (C0 x) q
  have H := (hy.ta.homotopy_holds _ _ f0 f1 F x y).2 _ (cls_mem p)
  have e1 : cls (F.evalAt y) = cls (F.evalAt x) := cls_congr _ _ fun t => congrArg mk (Ce x y t hs)
  have e2 : profinitePathMap f0 (cls p) = cls (q.map mk.continuous) := by
    rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun t => (hp t _ (C0 _)).symm
  rw [e1, e2, hq', mul_inv_cancel_left, mul_left_inj, profinitePathMap_comp, profinitePathMap_comp, gmap_cls_eq_cls_map] at H
  refine ⟨_, ⟨w_cls_mem_dn_of_allScalingsAdmissible e (p.map (auxiliaryTupleMap K).continuous) (s := fun i => if y.1 i = x.1 i then 1 else -1)
    one_mem_levelTwo ?_ fun a => allScalingsAdmissible_of_lin_of_norm_lt_one (p a).2.1 (p a).2.2, ?_⟩, H⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · change I = (1 : SL(2, ℤ))⁻¹ • I
      simp
    · change y.1 i = (((if y.1 i = x.1 i then 1 else -1 : ℤˣ) : ℤ) : ℝ) • rm (x.1 i) 1
      rw [rm_one_eq_self]
      split_ifs with h
      · simpa using h
      · simpa using (hs i).resolve_left h
  · change profinitePathMap _ (profinitePathMap _ _) = 1
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, cls_congr _ (Path.refl (e.Wm Empty (emptyTuplePoint I))) fun t => fg_emptyLabelEmbedding_wm e _, cls_refl]

omit [Finite K] in
theorem rp_optionLabelEmbedding : IsChildRepresentative [({.inl 1, .inl 2}ᶜ : Set (Fin 3 ⊕ K))] ({.inl 1, .inl 2}ᶜ) (optionLabelEmbedding K) := by
  have k0 : optionLabelEmbedding K none = .inl 0 := rfl
  have k1 : ∀ i, optionLabelEmbedding K (some i) = .inr i := fun _ => rfl
  refine ⟨.inl (by simp), by rintro (_ | i) <;> simp [k0, k1], fun i hi => ?_⟩
  have : ∀ j, Sib [({.inl 1, .inl 2}ᶜ : Set (Fin 3 ⊕ K))] ({.inl 1, .inl 2}ᶜ) i j ↔ i = j := fun j => by
    simp [Sib]
  simp only [this]
  refine existsUnique_of_exists_of_unique ?_ fun a b h h' => (optionLabelEmbedding K).injective (h.symm.trans h')
  rcases i with i | i
  · fin_cases i
    · exact ⟨none, rfl⟩
    · simp at hi
    · simp at hi
  · exact ⟨some i, rfl⟩

omit [Finite K] in
theorem rp_univ_emptyLabelEmbedding : IsChildRepresentative [({.inl 1, .inl 2}ᶜ : Set (Fin 3 ⊕ K))] Set.univ (emptyLabelEmbedding K) := by
  refine ⟨.inr rfl, fun _ => trivial, fun i _ => ?_⟩
  have hA : ({.inl 1, .inl 2}ᶜ : Set (Fin 3 ⊕ K)) ⊂ Set.univ := by
    rw [Set.ssubset_univ_iff, Set.compl_ne_univ]; exact Set.insert_nonempty _ _
  have k : ∀ j, emptyLabelEmbedding K (.inl j) = .inl j := fun _ => rfl
  rcases i with i | i
  · refine ⟨.inl i, .inl rfl, ?_⟩
    rintro (j | j) h
    · fin_cases i <;> fin_cases j <;> simp [Sib, k] at h ⊢
    · exact j.elim
  · refine ⟨.inl 0, .inr ⟨_, by simp, hA, by simp, by simp [k]⟩, ?_⟩
    rintro (j | j) h
    · fin_cases j <;> simp [Sib, k] at h ⊢
    · exact j.elim

theorem centralizer_le_scalableLoops_of_le (hy : Hy) (x : X K) (hI : x.1.1 = I)
    (hn : ∀ i, ‖x.1.2 i‖ ≤ 1 / 2) (T : G (MM K)) (hT : e.IsHalfTurnLoop 1 x T)
    (tw : IsClusterTwist ({.inl 1, .inl 2}ᶜ) (e.Wm K x) T)
    (le : ∀ y ∈ e.AuxiliaryModuliSubset x, y ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ Commute y T) :
    ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x), Commute y T → y ∈ e.AuxiliaryModuliSubset x := by
  intro y hP hC
  have hn' : ∀ i, ‖x.1.2 i‖ < 1 := fun i => by linarith [hn i]
  obtain ⟨x0, rfl⟩ : ∃ x0, auxiliaryTupleMap K x0 = x :=
    ⟨⟨x.1.2, lin_of_ok x.2, hn'⟩, Subtype.ext (Prod.ext hI.symm rfl)⟩
  have pm : ∀ {J : Type} (k : J ↪ Fin 3 ⊕ K) {d}, d ∈ ProfiniteFundamentalGroup (e.Wm K (auxiliaryTupleMap K x0)) →
      profinitePathMap (fg k) d ∈ ProfiniteFundamentalGroup (fg k (e.Wm K (auxiliaryTupleMap K x0))) := fun k _ h => mem_Pi.2 (P.map _ (mem_Pi.1 h))
  obtain ⟨d1, m1, e1⟩ := exists_mem_dn_gmap_fg_emptyLabelEmbedding_eq e _ hn' _ (pm _ hP)
  have p1 := (ProfiniteFundamentalGroup _).mul_mem ((ProfiniteFundamentalGroup _).inv_mem (le _ m1).1) hP
  obtain ⟨d2, ⟨m2, k2⟩, e2⟩ := exists_mem_dn_inter_ker_gmap_fg_optionLabelEmbedding_eq e hy x0 hn _ (pm _ p1)
  have p2 := (ProfiniteFundamentalGroup _).mul_mem ((ProfiniteFundamentalGroup _).inv_mem (le _ m2).1) p1
  have c2 : Commute (d2⁻¹ * (d1⁻¹ * y)) T :=
    (le _ m2).2.inv_left.mul_left ((le _ m1).2.inv_left.mul_left hC)
  have r1 := rp_univ_emptyLabelEmbedding (K := K)
  have r2 := rp_optionLabelEmbedding (K := K)
  generalize ({.inl 1, .inl 2}ᶜ : Set (Fin 3 ⊕ K)) = A at tw r1 r2
  have lam : Lam [A] := fun B hB B' hB' => .inl (by simp_all)
  obtain ⟨o, ho⟩ := ((hy.p3.ord _).1 [A] lam).1
  obtain ⟨g, hg, rfl⟩ := (hy.p3.ro _ _ o).2 A T tw (ho A (by simp))
  have im : g '' {B | B ∈ [A]} = {g A} := by simp
  have := ((hy.p3.nd _ o [A] _ g ⟨hg, lam, ho⟩).2 (d2⁻¹ * (d1⁻¹ * y)) ⟨p2, by
    rw [im]; exact Subgroup.mem_centralizer_singleton_iff.2 c2⟩).2 (by
    rintro B (h | rfl)
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨_, _, r2, by rw [map_mul, map_inv, e2, inv_mul_cancel]⟩
    · exact ⟨_, _, r1, by rw [map_mul, map_mul, map_inv, map_inv, e1, show profinitePathMap _ d2 = 1 from k2]; simp⟩)
  rw [tor, im] at this
  simpa using mul_mem_dn e m1 (mul_mem_dn e m2 (mem_dn_of_mem_cl_singleton e hy _ (mem_Dn_of_norm_le_half e _ hI hn _ hT) _ this))

end PadicSections.GrothendieckTeichmullerTheory.R
