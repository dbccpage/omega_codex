import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Filter Topology

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P J : Type} [MulAction G P] [Points G P] {T T' : Frame k G P} {U U' : Frame k' G P}
  {E E' A B : Divisor G P} {ψ : Profile G} {D : k.Sub Unit} {V : Set G}

structure Meet (T T' : Frame k G P) : Prop where
  disjoint : Disjoint T.sites T'.sites
  le_rk (ψ : Profile G) : T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0) ≤ rk (T.D T' ψ)
  exc_le {α A E} : Margin α A E → α.mass < T.width → A.mass < T'.width →
    exc (T.box T' E A) (T.D T' α) ≤ T.unit * T'.unit * (α.mass * (T.width + T'.width - A.mass))

theorem rk_whole (T : Frame k G P) (p : 0 ≤ T.width) : rk (T.K 0) = T.unit * T.width := by simp [T.rk_K, p]

theorem K_of_nonpos (T : Frame k G P) (z : T.width ≤ 0) (E) : T.K E = ⊥ := T.K_eq_bot.2 (z.trans E.mass_nonneg)

theorem box_le (T T' : Frame k G P) (A B) : T.box T' A B ≤ T.K 0 ⊓ T'.K 0 := sup_le (inf_le_inf_right _ (T.K_le A)) (inf_le_inf_left _ (T'.K_le B))

theorem exists_sub_width (T : Frame k G P) {w : ℝ} (l : w ≤ T.width) (x : P) : ∃ ψ : Profile G, (T.sub (ψ.about x)).width = w :=
  (exists_profile_mass G (sub_nonneg.2 l)).imp fun _ h => by simp [h]

variable [Complete k] [Complete k']

theorem rk_D_le (d : Disjoint T.sites T'.sites) (ψ : Profile G) : rk (T.D T' ψ) ≤ T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0) := by
  simpa [inf_of_le_left (T.D_le T' ψ)] using Frame.rk_D_inf_le d ψ 0 0

theorem eq_D (d : Disjoint T.sites T'.sites) (l : D ≤ T.K 0 ⊓ T'.K 0) (b : ∀ A B, IsBox ψ A B → D ≤ T.K A ⊔ T'.K B)
    (r : T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0) ≤ rk D) : D = T.D T' ψ :=
  eq_of_le_of_rk_le ((T.le_D T').2 fun A B h => T.box_eq T' d A B ▸ le_inf (b A B h) l) ((rk_D_le d ψ).trans r)

namespace Meet
variable (h : Meet T T')
include h

theorem rk_D (ψ : Profile G) : rk (T.D T' ψ) = T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0) := (rk_D_le h.disjoint ψ).antisymm (h.le_rk ψ)

theorem of_boxes (d : Disjoint U.sites U'.sites) (w : U.width = T.width) (w' : U'.width = T'.width)
    (l : ∀ s, rk (boxes T T' s) / (T.unit * T'.unit) ≤ rk (boxes U U' s) / (U.unit * U'.unit)) : Meet U U' := by
  classical
  have p := mul_pos T.unit_pos T'.unit_pos; have q := mul_pos U.unit_pos U'.unit_pos
  have key (A B ψ) : rk (T.box T' A B ⊓ T.D T' ψ) / (T.unit * T'.unit) ≤ rk (U.box U' A B ⊓ U.D U' ψ) / (U.unit * U'.unit) := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨s, b, n⟩ := U.exists_boxes U' ψ (mul_pos e q)
    have := l (insert (A, B) s)
    simp only [boxes, Finset.inf_insert, inf_left_comm _ (Frame.box ..)] at this
    grw [D_le_boxes b, this, rk_le_rk_add_excess _ (U.box U' A B ⊓ U.D U' ψ), excess_inf_inf, n, excess_self₃, zero_add, add_div, mul_div_cancel_right₀ _ q.ne']
  refine ⟨d, fun ψ => ?_, fun {α A E} m a b => ?_⟩
  · have := key 0 0 ψ
    rwa [Frame.box, Frame.box, sup_idem, sup_idem, inf_of_le_right (T.D_le ..), inf_of_le_right (U.D_le ..), h.rk_D, mul_div_cancel_left₀ _ p.ne', le_div_iff₀' q, ← w, ← w'] at this
  · have e : rk (U.box U' E A) / (U.unit * U'.unit) = rk (T.box T' E A) / (T.unit * T'.unit) := by
      rw [div_eq_div_iff q.ne' p.ne']; simp only [rk_box d, rk_box h.disjoint, Frame.rk_K, w, w']; ring
    have := (div_le_iff₀' p).2 (h.exc_le m (w ▸ a) (w' ▸ b))
    rw [← div_le_iff₀' q, w, w']; rw [excess_eq_rank_sub_rank_inf₂, sub_div] at this ⊢; linarith [key E A α]

theorem of_copies [IsRich k] {U U' : Frame k G P} (c : T.IsCopy U) (c' : T'.IsCopy U') (d : Disjoint U.sites U'.sites) : Meet U U' :=
  h.of_boxes d c.width c'.width fun s => (c.rk_boxes c' h.disjoint d s).ge

theorem translate (g g' : G) : Meet (T.translate g) (T'.translate g') := ⟨h.disjoint, fun ψ => by simpa [Frame.D_translate] using h.le_rk (g • ψ.about g'⁻¹),
  fun {α A E} m a b => by
    have : Margin (g • α.about g'⁻¹) (g' • A) (g • E) := fun u x => by simpa [mul_smul] using m (g⁻¹ * u * g') (g'⁻¹ • x)
    simpa [Frame.D_translate, Frame.box] using h.exc_le this (by simpa) (by simpa)⟩

theorem rules (e : T.D T' ψ = D ⊓ (T.K 0 ⊓ T'.K 0)) (p : 0 ≤ T.width) (p' : 0 ≤ T'.width) : T.Rules 0 V T' ψ D := by
  have u := mul_pos T.unit_pos T'.unit_pos; have n := ψ.mass_nonneg
  have r : rk (T.K 0 ⊓ T'.K 0) = T.unit * T'.unit * (T.width * T'.width) := by
    rw [(On.indep (T.on_K 0) (T'.on_K 0) h.disjoint).rk_inf]; simp [Frame.rk_K, p, p']; ring
  refine ⟨fun b => (inf_comm ..).trans_le (e ▸ T.D_le_box T' b), ?_, fun {E A} _ a b l m => ?_⟩ <;> grw [← e.trans_le inf_le_left, zero_mul, add_zero]
  · rw [excess_of_ge₂ (T.D_le T' ψ), r, h.rk_D, ← mul_sub]; gcongr
    rcases max_cases (T.width - ψ.mass) 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases max_cases (T'.width - ψ.mass) 0 with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> nlinarith
  have := Divisor.mass_mono l
  obtain w | w := lt_or_ge ψ.mass T.width
  · grw [← h.exc_le (A := A) (E := E) (fun u x a b => (m u x a b).trans (min_le_left ..)) w (by linarith), Frame.box, Frame.box, T'.K_anti l]
  · grw [excess_le_rk₂, box_le, r]; gcongr _ * ?_; nlinarith

end Meet

theorem compatible_of_meet (h : ∀ E E', Meet (T.sub E) (T'.sub E')) : T.Compatible 0 V T' := fun ψ => ⟨T.D T' ψ, fun E E' l l' =>
  (h E E').rules (eq_of_le_of_rk_le (by simpa using T.D_sub_le T' E E' ψ) (le_trans (by simpa using Frame.rk_D_inf_le (T := T) (T' := T') (h E E').disjoint ψ E E') ((h E E').le_rk ψ)))
    (sub_pos.2 l).le (sub_pos.2 l').le⟩

variable [IsRich k]

theorem exists_curve_nhd (n : V ∈ 𝓝 1) (T : J → Frame k G P) (wide : ∀ w, ∃ j, w ≤ (T j).width) (h : ∀ i j, ∃ σ, ∀ E E', Meet ((T i).sub E) (((T j).move σ).sub E')) :
    ∃ C : Maass.Curve k G P, C.nhd = V ∧ C.bound = 0 ∧ C.IsFull ∧ ∀ j, T j ∈ C.frames := by
  have e (T : Frame k G P) (g E) : (T.translate g).sub E = (T.sub (g • E)).translate g := by apply Frame.ext <;> simp [funext_iff]
  obtain ⟨C, b, v, f⟩ := Maass.Curve.exists_of_diagonals T le_rfl n wide fun i j g g' => (h i j).imp fun σ h =>
    ⟨(h 0 0).disjoint, compatible_of_meet (T' := ((T j).move σ).translate g') fun E E' => by rw [e, e]; exact (h ..).translate g g'⟩
  exact ⟨C.full, v, b, C.isFull_full, fun j => ⟨_, f ▸ ⟨j, 1, 0, 1, by apply Frame.ext <;> simp [funext_iff]⟩, .refl _⟩⟩

theorem exists_curve (T : J → Frame k G P) (wide : ∀ w, ∃ j, w ≤ (T j).width) (h : ∀ i j, ∃ σ, ∀ E E', Meet ((T i).sub E) (((T j).move σ).sub E')) :
    ∃ C : Maass.Curve k G P, C.bound = 0 ∧ C.IsFull ∧ ∀ j, T j ∈ C.frames := (exists_curve_nhd univ_mem T wide h).imp fun _ => And.right

theorem mem_of_meet {C : Maass.Curve k G P} (T : J → Frame k G P) (wide : ∀ w, ∃ j, w ≤ (T j).width ∧ T j ∈ C.frames)
    (h : ∀ i j, ∃ σ, ∀ E E', Meet ((T i).sub E) (((T j).move σ).sub E')) (j) : T j ∈ C.full.frames := by
  obtain ⟨C', -, -, m⟩ := exists_curve T (fun w => (wide w).imp fun _ => And.left) h
  obtain ⟨i, l, n⟩ := wide (T j).width
  obtain ⟨ψ, e⟩ := exists_sub_width _ l (Points.nonempty G).some
  exact ⟨_, C.sub_mem n _, C'.isCopy (C'.sub_mem (m i) _) (m j) e.symm⟩

end Grand.Line
