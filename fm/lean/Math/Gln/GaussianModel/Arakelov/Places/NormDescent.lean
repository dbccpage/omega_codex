import Gln.GaussianModel.Arakelov.Places.PascalTripodHeight
import Gln.GaussianModel.Arakelov.Places.DiagonalTransport
import Gln.GaussianModel.Foundations.Galois.NormalBasis.TameElements

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology GaussianVarieties GaussianVarieties.Pascal Function RankTwoForms.Planes Real Setting Ground
open GaussianFoundations.Motives (GalQ)
variable [Ground] {α ι : Type} [Finite α] [Finite ι] {ε b : ℝ} {X : L.Sub ι}

def numberField (H : Set GalQ) : SubField L :=
  let E σ := (translate matrices 0 σ).equalizer ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)
  { Mem X := field matrices X ∧ ∀ σ ∈ H, translate matrices 0 σ X = X
    top := by simp
    inf := by simp +contextual [Class.inf]
    map := by simp +contextual [Class.map]
    comap := by simp +contextual [Class.comap]
    closed ι _ := by
      convert ((field matrices).closed ι).inter (isClosed_biInter (s := H) fun σ _ => (E σ).closed ι) using 1
      ext; simp +contextual [E]
    perm_mem g _ h := ⟨(field matrices).perm_mem g h.1, fun σ m => by rw [PartialFieldEmb.map_perm _ g h.1, h.2 σ m]⟩ }

theorem constants_le_numberField (H) : constants L ≤ numberField H := fun _ _ _ h => ⟨le_invariants h, fun _ _ => translate_neutral _ _ h⟩

theorem exists_overNumbers (x : field matrices X) (pos : 0 < ε) : ∃ Y, OverNumbers Y ∧ dist X Y ≤ 2 * ε := by
  have near : ∀ᶠ σ in 𝓝 1, dist X (numberFields σ X) ≤ ε :=
    ((continuous_const.dist (numberFields.continuous x)).tendsto' 1 0 (by rw [numberFields.one_apply x, dist_self])).eventually_le_const pos
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ..).1 near
  obtain ⟨X, rfl⟩ := (field matrices).exists_incl x
  have : CompactSpace E.fixingSubgroup := isCompact_iff_compactSpace.1 E.fixingSubgroup_isClosed.isCompact
  let ρ : Action E.fixingSubgroup (field matrices).lin :=
    { toFun σ := numberFields.action σ.1
      one_apply := numberFields.action.one_apply
      mul_apply _ _ := numberFields.action.mul_apply _ _
      continuous X := (numberFields.action.continuous X).comp continuous_subtype_val }
  obtain ⟨Y, fix, d⟩ := Action.near_fixed (ρ := ρ) (X := X) (ε := ε) fun σ => by
    rw [← (field matrices).incl.dist_eq]; exact (le σ.2).trans_eq' (congrArg _ (numberFields.incl_action ..).symm)
  refine ⟨(field matrices).incl Y, ⟨SubField.incl_mem _ _, eventually_of_mem (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun σ m => ?_⟩, by simpa⟩
  have := (numberFields.incl_action ..).symm.trans (congrArg ((field matrices).incl ·) ((by simpa using fix : ∀ g, ρ g Y = Y) ⟨σ⁻¹, inv_mem m⟩))
  simpa [numberFields] using this

theorem exists_invariant {T : L.Sub ι} {Q : L.Sub Unit} (t : formulas (constants L) (lines matrices) T) (le : T ≤ (leg 0 Q).pow ι)
    (near : dist (base X ⊓ (leg 0 Q).pow ι) T < ε) : ∃ Z, field matrices Z ∧ dist (base Z ⊓ (leg 0 Q).pow ι) T < ε := by
  have e Z : dist (base Z ⊓ (leg 0 Q).pow ι) T = rk T - 2 * (rk (T ⊓ base Z) - rk Q / 2 * rk Z) := by
    rw [dist_comm, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_right_comm, inf_eq_left.2 le, rk_inf_pow (On.indep on_along on_along (disjoint_part (by simp)))]
    simp only [Emb.rk_eq]; ring
  obtain ⟨S, c, fix⟩ := Sited.exists_fixed X
  contrapose! near
  linarith [e X, le_of_invariants (s := rk Q / 2) (M := (rk T - ε) / 2) t c (fun Z z _ => by linarith [near Z z, e Z]) ⟨S, le_rfl, c, fix⟩]

local notation "𝐆" t:max => fun m => leg 0 (lines matrices (t, m))

theorem exists_formula (pos : 0 < ε) : ∃ (m w c : ℕ) (B : Option Qbar → ℕ → L.Sub Unit) (k₀ : L.Map Unit (Fin m)), 0 < c ∧ c ≤ m * w ∧ (∀ o k, Θ.field (B o k)) ∧
    Neutral k₀.graph ∧ k₀.ker = ⊥ ∧ ∀ t, ∃ (𝔉 : Frame matrices ((levels matrices).width (exp t))) (k : L.Map Unit (Fin m)), Injective k ∧ IsNearBoundedHeight 0 (2 * ε * exp t) k.graph ∧
      exc k.range k₀.range ≤ ε ∧ ∀ a, ∃ V, base V = k.image (step 𝔉.toActs a) ∧ dist (base V ⊓ (grid (𝐆 t) (m * w) none c).pow _)
        (transported (fun o k => base (flow t (B o k))) (grid (𝐆 t) (m * w)) m w c (leg 0 (lines matrices (t, a)))) ≤ ε * (c / (m * w : ℕ)) := by
  classical
  obtain ⟨w, c, c0, fit, η, ⟨η0, η1⟩, transport⟩ := exists_transport (W := matrices) pos
  have w0 : 0 < w := by omega
  obtain ⟨A, C, mem, coarse⟩ := exists_coarse (fun p : Option Bool × Fin (w + 1) => (p.1.map (cond · 0 1), p.2 / w)) (by rintro ⟨_ | _ | _, _⟩ <;> simp [tripod]) η0
  obtain ⟨m, m0, small, thin⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const pos).and
    ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (eventually_thin matrices pos)))).exists
  have δ : (m : ℝ)⁻¹ ∈ Set.Ioc 0 1 := ⟨by positivity, Nat.cast_inv_le_one m⟩
  obtain ⟨S, -, s, lies⟩ := On.exists_countable_family (S := .univ) (ι := fun _ => Unit) (X := A) fun a => let ⟨S, c, f⟩ := Sited.exists_fixed (A a); ⟨S, le_top, c, f⟩
  obtain ⟨𝔉₀, d₀⟩ := Frame.exists_fresh (.N τ) matrices s
  have size {M : Width τ} [M.Linear] (𝔉 : Frame matrices M) : rk (step 𝔉.toActs (none, (m : ℝ)⁻¹)) = (m : ℝ)⁻¹ := by simp [rk_step, clamp, δ.2]
  obtain ⟨Q, nq, rq, oq⟩ : ∃ Q : L.Sub Unit, Neutral Q ∧ rk Q = (m : ℝ)⁻¹ ∧ On Sᶜ Q := ⟨_, neutral_step 𝔉₀ (o := none) rfl _, size _, On.compl (on_step ..) d₀⟩
  obtain ⟨k₀, n₀, ker, range⟩ := exists_packing (k := constants L) (Q := base Q) le_rfl (along_mem.2 nq) m0 (by simpa)
  let idx (p : Option Qbar × ℕ) : Option Bool × Fin (w + 1) := (p.1.map (· = 0), ⟨min p.2 w, by omega⟩)
  have le : w ≤ m * w := by nlinarith
  refine ⟨m, w, c, fun o k => flow (log (m : ℝ)⁻¹) (A (idx (o, k))) ⊓ Q, k₀, c0, by omega, fun _ _ => Class.inf _ (flow_mem _ (mem _)) (Θ.constants_le nq), n₀, ker, fun t => ?_⟩
  have scale := (levels matrices).scale_width (exp_pos t); have scale' := (levels matrices).scale_width (exp_pos (log (m : ℝ)⁻¹ + t))
  obtain ⟨𝔉, d⟩ := Frame.exists_fresh ((levels matrices).width (exp t)) matrices (s.union ((levels matrices).frame (exp (log (m : ℝ)⁻¹ + t))).finite.countable)
  rw [Set.disjoint_union_left] at d
  have on' a : On S (flow (log (m : ℝ)⁻¹ + t) (A a)) := (flow _).on (galExt.le (mem a)) (lies a)
  have h₁ := conj_head 𝔉 _ d.2.symm δ (by rw [scale]; positivity) (by rw [scale, scale', exp_add, exp_log δ.1])
    (fun p : Option Qbar × ℕ => ((idx p).1.map (cond · 0 1), p.2 / w)) fun _ => by positivity
  have h₂ := (((coarse _).times (neutral_step 𝔉 (o := none) rfl (m : ℝ)⁻¹) 𝔉.finite.countable (on_step ..) (fun _ => On.compl (on_step ..) d.2.symm)
    fun a => On.compl (on' a) d.1.symm).trans (.spectators (neutral_step 𝔉 rfl _) nq ((size _).trans rq.symm) s (On.compl (on_step ..) d.1) oq on')).comp idx
  obtain ⟨u, bij, bdl, height, near⟩ := (h₁.trans (.of_dist (ε := 0) fun p => dist_le_zero.2 (by
    rw [line, ← step_clamp_eq_step, ← step_clamp_eq_step _ _ ((idx p).2 / w)]; congr 3
    simp [idx, clamp, ← min_div_div_right, w0.ne']))).trans h₂
  obtain ⟨𝔉', sub, e⟩ := exists_along_frame 𝔉 (part none); obtain ⟨G, sub', e'⟩ := exists_leg t
  have off {κ : Type} [Finite κ] {X : L.Sub κ} : On G.sitesᶜ (base X) := On.compl on_along ((disjoint_part (by simp)).mono_left sub')
  have flows a : flow t (flow (log (m : ℝ)⁻¹) (A a) ⊓ Q) = flow (log (m : ℝ)⁻¹ + t) (A a) ⊓ Q := by
    rw [PHom.map_inf _ (galExt.le (flow_mem _ (mem a))) (constants_le nq)]; exact congrArg₂ _ (flow_flow _ _ (mem a)) (flow_neutral _ nq)
  replace near o k (tri : (o, 0) ∈ tripod) :
      dist ((base.onMap u).image (head (grid (step 𝔉'.toActs) (m * w)) w o k)) (base (flow (log (m : ℝ)⁻¹ + t) (A (idx (o, k))) ⊓ Q)) ≤ η / m := by
    have := near (o, k)
    have p : (idx (o, k)).1.map (cond · 0 1) = o := by obtain rfl | rfl | rfl : o = _ ∨ o = _ ∨ o = _ := tri <;> simp [idx]
    have q (k : ℕ) : (k / (m * w : ℕ) : ℝ) = k / w * (m : ℝ)⁻¹ := by push_cast; ring
    rw [← base.dist_eq, Hom.map_image, Hom.map_inf, p, size] at this
    simp only [head, grid, e, q, div_self (Nat.cast_ne_zero.2 w0.ne' : (w : ℝ) ≠ 0), one_mul]; exact this.trans_eq (by ring)
  obtain ⟨k, inj, cheap, image⟩ := exists_coded 𝔉' m0 w0 (thin 𝔉')
  replace bij := Conj.bijective_onMap base.toHom bij
  have graph : (base.onMap u).graph = base u.graph := (Hom.map_graph ..).symm
  refine ⟨𝔉', (diag fun _ => base.onMap u).comp k, (bijective_diag bij).1.comp inj, ?_, ?_, fun a => ?_⟩
  · rw [Lin.Map.graph_comp]
    refine ((IsNearBoundedHeight.diag (u := base.onMap u) (graph.symm.subst (smallHeight_zero_iff.2 ⟨(bundle_along bdl).1, (bundle_along bdl).2.trans_le height⟩)) (Fin m)).relComp cheap).mono (by simp) ?_
    rw [scale, size, exp_add, exp_log δ.1, Nat.card_fin]; rw [div_le_iff₀ (by positivity)] at small
    simp only [comp_apply, zero_add, add_zero]; field_simp; linarith
  · refine (excess_mono₃ (c := (diag fun _ => base.onMap u).image ((head (grid (step 𝔉'.toActs) (m * w)) w none w).pow _)) ?_ le_rfl).trans ?_
    · rw [Lin.Map.range, Lin.Map.image_comp, image, head, inf_idem]; exact Lin.Map.image_mono _ inf_le_right
    have := (excess_mono₃ le_rfl (base.mono inf_le_right)).trans ((excess_le_dist₂ ..).trans (near none w (.inl rfl)))
    grw [image_diag_pow, range, excess_pow, this, Nat.card_fin, mul_div_cancel₀ _ (by positivity), η1]
  have lie a := On.mono (on_step 𝔉' a) sub
  obtain ⟨V, eq⟩ := exists_eq_along (e := part none) (X := (diag fun _ => base.onMap u).image (coded (grid (step 𝔉'.toActs) (m * w)) m w (step 𝔉'.toActs a)))
    (Class.HasMap.image (hasMap_diag (graph.symm.subst (motive := (On _ ·)) on_along)) (coded_mem (fun _ _ => lie _) (lie _)))
  refine ⟨V, by rw [Lin.Map.image_comp, image]; exact eq, ?_⟩
  have := transport m m0 𝔉' G _ _ ((disjoint_part (by simp)).mono sub sub') bij (graph ▸ off) (fun _ _ => off) near a
  rw [rk_grid G (by omega), ← eq, funext e'] at this
  simpa only [flows] using this

theorem exists_translates (m : α → Mark) (pb : 0 < b) (pos : 0 < ε) : ∃ A : α → L.Sub Unit, (∀ a, OverNumbers (A a)) ∧
    ∀ (t : ℝ) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), M.scale = b * exp t →
      Conj ε (ε * exp t) (fun a : GalQ × α => step 𝔉.toActs (conj a.1 (m a.2))) fun a => translate matrices t a.1 (A a.2) := by
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos (7 + 2 * b)
  obtain ⟨n, w, c, B, k₀, c0, fit, mem, n₀, ker, h⟩ := exists_formula e0
  have ρ : (0 : ℝ) < c / (n * w : ℕ) := div_pos (by positivity) (mod_cast c0.trans_le fit)
  have b₀ o k : formulas (constants L) (lines matrices) (base (flow (log b) (B o k))) := theta_le (flow_mem _ (mem o k))
  have y₀ o k : formulas (constants L) (lines matrices) (grid (𝐆 (log b)) (n * w) o k) := formulas_leg _ _
  have formula a := transported_mem (m := n) (w := w) (c := c) b₀ y₀ (formulas_leg 0 (log b, m a))
  obtain ⟨_, _, -, -, -, h₀⟩ := h (log b)
  choose Z z near using fun a => exists_invariant (formula a) inf_le_right ((h₀ (m a)).choose_spec.2.trans_lt (mul_lt_mul_of_pos_right (lt_two_mul_self e0) ρ))
  have z' a : field matrices (k₀.preimage (base (Z a))) := Class.HasMap.preimage (le_invariants n₀) (along_mem.2 (z a))
  choose A num close using fun a => exists_overNumbers (z' a) e0
  refine ⟨A, num, fun t M _ 𝔉 scale => ?_⟩
  obtain ⟨𝔉', k, inj, cheap, range, h⟩ := h (log b + t)
  have h₁ := (conj_frames 𝔉 𝔉' (by rw [scale]; positivity) (by rw [scale, Levels.scale_width _ (exp_pos _), exp_add, exp_log pb])).comp fun a : GalQ × α => conj a.1 (m a.2)
  refine ((h₁.trans (.of_images (ε := 4 * e) (Y := fun a => translate matrices t a.1 (k₀.preimage (base (Z a.2)))) inj (k₀.injective_iff.2 ker) cheap n₀ fun ⟨σ, a⟩ => ?_)).trans
    (.of_dist fun a => ((translate matrices t a.1).dist_eq (z' _) (num _).field).trans_le (close a.2))).mono (by nlinarith) (by rw [exp_add, exp_log pb]; nlinarith [exp_pos t])
  obtain ⟨V, eq, d⟩ := h (conj σ (m a))
  have d' := (((carry matrices t σ).all.dist_eq (Class.inf _ (z a) (Class.pow _ (y₀ none c))) (formula a)).trans_lt (near a)).le
  have legs m : (carry matrices t σ).all (leg 0 (lines matrices (log b, m))) = leg 0 (lines matrices (log b + t, conj σ m)) := Carry.all_leg ..
  rw [map_transported (B' := fun o k => base (flow (log b + t) (B o k))) (Y' := grid (𝐆 (log b + t)) (n * w)) _ b₀ y₀ (formulas_leg _ _) fun o k tri =>
    ⟨(Carry.all_base _ (b₀ o k)).trans (congrArg (base ·) ((translate_theta t σ (flow_mem _ (mem o k))).trans (flow_flow _ _ (mem o k)))),
      (legs _).trans (by obtain rfl | rfl | rfl : o = _ ∨ o = _ ∨ o = _ := tri <;> simp [grid, GaussianVarieties.Pascal.conj])⟩,
    (carry matrices t σ).all.map_inf (X := base (Z a)) (z a) (Class.pow _ (y₀ none c)), PHom.map_pow _ (y₀ none c)] at d'
  erw [Carry.all_base _ (z a), legs, legs] at d'
  have := (dist_triangle_right ..).trans (add_le_add d d')
  erw [dist_inf_pow (On.indep on_along on_along (disjoint_part (by simp))) (On.indep on_along on_along (disjoint_part (by simp))), Emb.rk_eq, Emb.rk_eq,
    rk_grid ((levels matrices).frame _) fit, ← add_mul] at this
  replace this := le_of_mul_le_mul_right this ρ
  have out := (excess_mono₃ (eq.trans_le (k.image_mono le_top)) le_rfl).trans range
  have moved : translate matrices t σ (k₀.preimage (base (Z a))) = k₀.preimage (base (translate matrices t σ (Z a))) :=
    (PHom.map_relPreimage _ (le_invariants n₀) (along_mem.2 (z a))).trans (congrArg₂ _ (translate_neutral _ _ n₀) (translate_base (z a) ..))
  dsimp only
  grw [← eq, moved, k₀.image_preimage, dist_triangle_left _ _ (k₀.range ⊓ base V), dist_of_le inf_le_right, dist_inf_inf, dist_self, inf_comm, ← excess_eq_rank_sub_rank_inf₂]
  linarith

end Arakelov.Places
