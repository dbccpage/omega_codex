import Gln.GaussianModel.AllRanks.Line.KernelRationality

noncomputable section
namespace Maass.Curve.Var
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology

variable {k F : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor F] {G : HaarGroup} {P ι : Type} [Finite ι] [MulAction G P] [Points G P] {C : Curve k G P}
  {T : Frame k G P} {e : ℝ} {Y : k.Sub ι} (v : C.Var) {σ : PartialFieldEmb v.const F} {p q : PPoint v.field F}

theorem eq_of_frames (x : p.Extends σ) (y : q.Extends σ) (h : ∀ T ∈ v.frames, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = q (T.K (ψ.about v.pt))) (f : v.field Y) :
    p Y = q Y := let ⟨T, m, l, o⟩ := v.wide 1; v.eq_of_K ⟨m, o⟩ (one_pos.trans_le l) x y (h T ⟨m, o⟩) f

variable [C.IsAdditive]

theorem infty_spec : (v.infty.Fixes v.const ∧ ∀ T ∈ v.frames, ∀ ψ : Profile G, v.infty (T.K (ψ.about v.pt)) = C.KernelAtInfinity T ψ.mass) ∧
    ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → v.const (v.infty Y) := by
  obtain ⟨p, f, c, h⟩ := (C.familyOver v.const v.base v.wide).exists_pPoint v fun T ⟨m, o, e⟩ => ⟨o, e ▸ Ground.const_kernelAtInfty ⟨m, o⟩⟩
  have K (T) (m : T ∈ v.frames) := h (lineFlaggedFrame m.1) ⟨m.1, m.2, rfl⟩
  have s : v.infty.Fixes v.const ∧ ∀ T ∈ v.frames, ∀ ψ : Profile G, v.infty (T.K (ψ.about v.pt)) = C.KernelAtInfinity T ψ.mass := by
    unfold infty
    exact Classical.epsilon_spec_aux _ (fun p : PPoint v.field k => p.Fixes v.const ∧ ∀ T ∈ v.frames, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = C.KernelAtInfinity T ψ.mass) ⟨p, f, K⟩
  exact ⟨s, fun ι _ Y y => v.eq_of_frames f.extends s.1.extends (fun T m ψ => (K T m ψ).trans (s.2 T m ψ).symm) y ▸ c ι Y y⟩

theorem fixes_infty : v.infty.Fixes v.const := v.infty_spec.1.1
theorem infty_K (m : T ∈ v.frames) (ψ : Profile G) : v.infty (T.K (ψ.about v.pt)) = C.KernelAtInfinity T ψ.mass := v.infty_spec.1.2 T m ψ
theorem const_infty (y : v.field Y) : v.const (v.infty Y) := v.infty_spec.2 ι Y y

theorem infty_tr (g : G) (y : v.field Y) : v.infty (v.tr g Y) = v.infty Y :=
  v.eq_of_frames (p := v.infty.comp (v.val (g • v.pt)) fun _ _ _ => v.field_tr g) ⟨v.const_le, fun c => (congrArg _ (v.val_const _ c)).trans (v.fixes_infty.eq c)⟩
    v.fixes_infty.extends (fun T m ψ => by
      change v.infty (v.val _ _) = _
      rw [v.val_K _ m, ← Divisor.about_about, v.infty_K m, v.infty_K m, Divisor.mass_about]) y

variable (σ) in
def inftyIn : PPoint v.field F := σ.toPPoint.comp v.infty fun _ _ _ => v.const_infty

theorem extends_inftyIn : (v.inftyIn σ).Extends σ := ⟨v.const_le, fun c => congrArg (σ ·) (v.fixes_infty.eq c)⟩

variable {v}

theorem isInfty_iff (e : p.Extends σ) : v.IsInfty p ↔ ∀ T ∈ v.frames, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = σ (C.KernelAtInfinity T ψ.mass) :=
  ⟨fun h T m ψ => by rw [h _ _ (v.field_K m ψ), v.infty_K m, e.eq (Ground.const_kernelAtInfty m _)], fun h _ _ _ y =>
    (v.eq_of_frames e v.extends_inftyIn (fun T m ψ => (h T m ψ).trans (congrArg (σ ·) (v.infty_K m ψ).symm)) y).trans (e.eq (v.const_infty y)).symm⟩

theorem IsInfty.tr (h : v.IsInfty p) (g : G) (y : v.field Y) : p (v.tr g Y) = p Y := by rw [h _ _ (v.field_tr g y), v.infty_tr g y, h _ _ y]

theorem rk_inf_kernelAtInfty (x : p.Extends σ) (n : ¬v.IsInfty p) (m : T ∈ v.frames) (ψ : Profile G) (z : 0 ≤ e) :
    rk (p (T.K (ψ.about v.pt)) ⊓ σ (C.KernelAtInfinity T e)) = T.unit * max (T.width - ψ.mass - e) 0 := by
  obtain ⟨φ, rfl⟩ := exists_profile_mass G z
  rw [← v.infty_K m]
  exact rk_inf_two x v.extends_inftyIn (fun g h => n fun ι _ Y y =>
    (moves_inv h ι Y y).trans ((congrArg (σ ·) (v.infty_tr _ y)).trans (x.eq (v.const_infty y)).symm)) m ψ φ

theorem le_rk_point_sup (x : p.Extends σ) (n : ¬v.IsInfty p) (m : T ∈ v.frames) {ψ φ : Profile G} (l : (ψ ⊔ φ).mass ≤ T.width) :
    rk (T.K ((ψ ⊓ φ).about v.pt)) ≤ rk (p (T.K (ψ.about v.pt)) ⊔ p (T.K (φ.about v.pt))) := by
  have t (ψ : Profile G) := p.tendsto (.of_forall fun _ => v.field_K m _) (v.field_K m ψ) (tendsto_K_lower T ψ v.pt)
  have c : Continuous fun X : F.Sub Unit × F.Sub Unit => rk (X.1 ⊔ X.2) := by fun_prop
  refine ge_of_tendsto ((c.tendsto (_, _)).comp ((t ψ).prodMk_nhds (t φ))) (eventually_nhdsWithin_of_forall fun δ q => le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨β, z, b, b'⟩ := (thin_mass_pos.and ((ψ.thin_isBox (P := P) q).and (φ.thin_isBox (P := P) q))).exists
  obtain ⟨W, h⟩ := v.fill (v.subbundle_kernel m (ψ ⊓ φ)) (β.mass + 2 * T.width) (mul_pos e z)
  obtain ⟨U, u, w, d⟩ := v.exists_frame (max W (β.mass + 2 * T.width + (ψ ⊓ φ).mass)) T.countable
  obtain ⟨w, w'⟩ := max_le_iff.1 w.ge
  have w0 : 0 ≤ 2 * T.width := by linarith [(ψ ⊔ φ).mass_nonneg]
  have := (ψ ⊓ φ).mass_nonneg
  have D := Ground.const_D m u d.symm; have I := Ground.const_kernelAtInfty u (2 * T.width)
  have r := rk_inf_kernelAtInfty x n u β w0
  have r₀ := rk_whole U (by linarith)
  have r₁ := rk_D_inf_kernelAtInfty m.1 u.1 d.symm (ψ ⊓ φ) w0
  have o {T} (m : T ∈ v.frames) (ψ) := p.on (v.field_K m ψ) (T.on_K _)
  rw [max_eq_left (by linarith)] at r
  rw [← σ.rk_eq (v.const.inf (D _) I), σ.map_inf (D _) I, max_eq_left (a := U.width - _ - _) (by linarith)] at r₁
  replace h := h U u w (On.compl (T.on_K _) d) σ _ (inf_le_left.trans (point_K_le x u β)) ((On _).inf (o u β) (σ.toPPoint.on I (on_kernelAtInfty u.1 _)))
    (by rw [PartialFieldEmb.toPPoint_apply]; linarith)
  have box := σ.mono (v.const.inf (D _) I) (v.const.sup (D ψ) (D φ)) (C.isInfinity.bezout m.1 u.1 d.symm l)
  grw [σ.map_inf (D _) I, σ.map_sup (D ψ) (D φ), point_box x m u d.symm (b v.pt), point_box x m u d.symm (b' v.pt), ← sup_sup_distrib_right] at box
  have up := rankExcess_le_rk_mul_sub ((On _).sup (o m _) (o m _)) (On.compl (o u β) d.symm) (On.compl (σ.toPPoint.on u.2.K_zero (U.on_K 0)) d.symm) (point_K_le x u β) box
    (inf_le_right.trans (σ.mono I u.2.K_zero (kernelAtInfty_le u.1 _)))
  rw [v.Γ_K u m d, Lin.Sub.pow_unit, PartialFieldEmb.toPPoint_apply, r, r₀, excess_eq_rank_sub_rank_inf₂, σ.rk_eq (D _), IsAdditive.rk_D m.1 u.1 d.symm, max_eq_left (a := U.width - _) (by linarith),
    inf_comm (p _), ← inf_assoc] at h
  rw [excess_eq_rank_sub_rank_inf₂, r₁, PartialFieldEmb.toPPoint_apply, σ.rk_eq u.2.K_zero, r₀, p.rk_eq (v.field_K u β), U.rk_K_of_le (by simp; linarith)] at up
  simp only [T.rk_K, Divisor.mass_about, Function.comp_apply] at h up ⊢
  exact le_of_mul_le_mul_left (by linarith) (mul_pos U.unit_pos z)

theorem point_K_sup (x : p.Extends σ) (n : ¬v.IsInfty p) (m : T ∈ v.frames) (ψ φ : Profile G) :
    p (T.K ((ψ ⊔ φ).about v.pt)) = p (T.K (ψ.about v.pt)) ⊓ p (T.K (φ.about v.pt)) := by
  have f := v.field_K m
  have anti {ψ φ : Profile G} (l : ψ ≤ φ) := p.mono (f φ) (f ψ) (T.K_anti (Divisor.about_mono l _))
  have wide {ψ φ : Profile G} (l : (ψ ⊔ φ).mass ≤ T.width) : rk (p (T.K (ψ.about v.pt)) ⊓ p (T.K (φ.about v.pt))) ≤ T.unit * (T.width - (ψ ⊔ φ).mass) := by
    have r {χ : Profile G} (h : χ ≤ ψ ⊔ φ) : rk (T.K (χ.about v.pt)) = T.unit * (T.width - χ.mass) := by simp [T.rk_K, (Divisor.mass_mono h).trans l]
    linarith [rk_sup_add_inf (p (T.K (ψ.about v.pt))) (p (T.K (φ.about v.pt))), le_rk_point_sup x n m l, p.rk_eq (f ψ), p.rk_eq (f φ), r le_sup_left, r le_sup_right,
      r inf_le_sup, congr(T.unit * $(ψ.mass_sup_add_inf φ))]
  refine p.eq_of_le (f _) (le_inf (anti le_sup_left) (anti le_sup_right)) ?_
  obtain l | l := le_or_gt (ψ ⊔ φ).mass T.width
  · simpa [T.rk_K, l] using wide l
  refine le_trans ?_ (rk_nonneg _)
  obtain z | z := le_total T.width 0
  · simp [K_of_nonpos T z]
  have q := z.trans_lt l; have c := div_nonneg z q.le
  have le (χ : Profile G) : (T.width / (ψ ⊔ φ).mass) • χ ≤ χ := Divisor.le_def.2 fun g => mul_le_of_le_one_left (χ.nonneg g) (by simp [div_le_one q, l.le])
  have e : ((T.width / (ψ ⊔ φ).mass) • ψ ⊔ (T.width / (ψ ⊔ φ).mass) • φ).mass = T.width := by
    rw [show ∀ c : ℝ, c • ψ ⊔ c • φ = c • (ψ ⊔ φ) from fun c => by ext; simp [mul_max_of_nonneg]]; simp [c, q.ne']
  exact (rk_mono (inf_le_inf (anti (le ψ)) (anti (le φ)))).trans ((wide e.le).trans (by simp [e]))

theorem isInfty_of_moves (e : p.Extends σ) {g : G} (n : g ≠ 1) (h : v.Moves g p p) : v.IsInfty p := by_contra fun f => by
  obtain ⟨ψ, a, s⟩ := C.exists_disjoint_about n
  obtain ⟨T, m, w, -⟩ := v.exists_frame 2 Set.countable_empty
  have := congrArg rk (point_K_sup e f m ψ (ψ.about g))
  rw [Divisor.about_about, ← v.val_K (g • v.pt) m, ← v.tr_apply, ← h _ _ (v.field_K m ψ), inf_idem, p.rk_eq (v.field_K m _), p.rk_eq (v.field_K m _)] at this
  norm_num [T.rk_K, Divisor.sup_eq_add s, a, w, T.unit_pos.ne] at this

theorem not_isInfty_val (y : P) : ¬v.IsInfty (v.val y) := fun h => by
  obtain ⟨g, n⟩ := frequently_orbit_iff.1 (Points.unbounded (G := G) y) {1} isCompact_singleton
  obtain ⟨T, m, w, -⟩ := v.exists_frame 1 Set.countable_empty
  exact n 1 rfl (Descent.Separation.eq_of_kernels (T := T) (w ▸ one_pos) fun ψ => by simpa [v.val_tr _ _ (v.field_K m ψ), v.val_K _ m] using (h.tr g (v.field_K m ψ)).symm)

end Maass.Curve.Var
