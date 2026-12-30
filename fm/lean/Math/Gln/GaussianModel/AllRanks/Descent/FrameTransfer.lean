import Gln.GaussianModel.AllRanks.Descent.StepCoordinates

namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Line (Problem sol count MarksOn)

variable {k₀ k : Lin} [Tensor k₀] [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {c c' : ℝ} {V V' : Set G}

theorem rules_of_ranks {T U : Frame k₀ G P} {T' U' : Frame k G P} {ψ D D'} (h : Frame.Rules c V T U ψ D) (w : T'.width = T.width) (w' : U'.width = U.width)
    (r : ∀ A B, rk (T'.box U' A B ⊓ D') / (T'.unit * U'.unit) = rk (T.box U A B ⊓ D) / (T.unit * U.unit))
    (r' : ∀ A B, rk (T'.box U' A B) / (T'.unit * U'.unit) = rk (T.box U A B) / (T.unit * U.unit)) : Frame.Rules c V T' U' ψ D' := by
  have p := mul_pos T.unit_pos U.unit_pos
  have p' := mul_pos T'.unit_pos U'.unit_pos
  have key {A B x} (l : exc (T.box U A B) D ≤ T.unit * U.unit * x) : exc (T'.box U' A B) D' ≤ T'.unit * U'.unit * x := by
    rwa [← div_le_iff₀' p', excess_eq_rank_sub_rank_inf₂, sub_div, r, r', ← sub_div, ← excess_eq_rank_sub_rank_inf₂, div_le_iff₀' p]
  refine ⟨fun {A B} b => ?_, by simpa [Frame.box, w, w'] using key (A := 0) (B := 0) (by simpa [Frame.box] using h.exc_le), ?_⟩
  · refine (eq_of_le_of_rk_le (inf_le_inf_right D' (Frames.box_le T' U' A B)) ?_).ge.trans inf_le_left
    rw [← div_le_div_iff_of_pos_right p', r, ← sup_idem (T'.K 0 ⊓ _), ← Frame.box, r, Frame.box, sup_idem]
    gcongr 2; exact le_inf (h.le_box b) inf_le_right
  rw [w, w']; exact fun a b c d e => key (h.excess_box_le a b c d e)

theorem compatible_mono {T U : Frame k G P} (h : T.Compatible c V U) (l : c ≤ c') (s : V' ⊆ V) : T.Compatible c' V' U := fun ψ =>
  (h ψ).imp fun D h E E' a b => by
    have := T.unit_pos; have := U.unit_pos
    obtain ⟨x, y, z⟩ := h E E' a b
    exact ⟨x, y.trans (by simp only [Frame.sub_unit]; gcongr), fun a b c d e => (z (a.trans s) b c d e).trans (by simp only [Frame.sub_unit]; gcongr)⟩

variable [Complete k₀] [Complete k] [IsRich k₀] [IsRich k] {C₀ : Curve k₀ G P} {C : Curve k G P} {j : SitedFieldEmbedding k₀ k}

theorem tendsto_count_boxes {T U : Frame k G P} (m : T ∈ C.frames) (d : Disjoint T.sites U.sites) {H : Divisor G P} (l : T.width ≤ H.mass) (l' : U.width ≤ H.mass)
    (ψ E E' A B) : Tendsto (fun s : Finset (Frames.Boxes P ψ) => count C (Prod.map id U.K '' ({(E + A, E' + B), (E, H), (H, E')} ∪ Subtype.val '' (s : Set (Frames.Boxes P ψ)))) T.width)
      atTop (𝓝 (rk ((T.sub E).box (U.sub E') A B ⊓ T.D U ψ) / T.unit)) := by
  refine (((continuous_rk.tendsto _).comp (tendsto_const_nhds.inf_nhds (Frames.tendsto_D T U ψ))).div_const _).congr fun s => ?_
  rw [div_eq_iff T.unit_pos.ne', mul_comm, ← Line.rk_sol m (Set.forall_mem_image.2 fun _ _ => On.compl (U.on_K _) d)]
  refine congrArg rk (eq_of_forall_le_iff fun X => ?_)
  have a := fun h : X ≤ T.K E => h.trans (T.K_le E)
  have b := fun h : X ≤ U.K E' => h.trans (U.K_le E')
  simp only [Line.le_sol, Set.forall_mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_imp, forall_and, forall_eq, Prod.map_fst, Prod.map_snd, id,
    T.K_eq_bot.2 l, U.K_eq_bot.2 l', sup_bot_eq, bot_sup_eq, (T.sub E).box_eq (U.sub E') d, T.box_eq U d, le_inf_iff, Finset.le_inf_iff, Frame.sub_K, add_zero, Finset.mem_coe]
  tauto

theorem Rescales.mem_full (h : Rescales C₀ (.id k₀) C j 1) {U} (m : U ∈ C₀.frames) : U.map j ∈ C.full.frames := by
  have mixed {T U} (m : T ∈ C.frames) (u : U ∈ C₀.frames) (d : Disjoint T.sites U.sites) :
      T.Compatible C₀.bound C₀.nhd (U.map j) ∧ (U.map j).Compatible C₀.bound C₀.nhd T := by
    obtain ⟨T₀, m₀, w, d₀⟩ := C₀.exists_frame T.width U.countable
    obtain ⟨x⟩ := Points.nonempty G (P := P)
    obtain ⟨H, mass⟩ := exists_profile_mass G (le_max_left 0 (max T.width U.width))
    have r ψ E E' A B : rk ((T.sub E).box ((U.map j).sub E') A B ⊓ T.D (U.map j) ψ) / (T.unit * U.unit) =
        rk ((T₀.sub E).box (U.sub E') A B ⊓ T₀.D U ψ) / (T₀.unit * U.unit) := by
      rw [← div_div, ← div_div]; congr 1
      refine tendsto_nhds_unique ((tendsto_count_boxes (U := U.map j) (H := H.about x) m d (by simp [mass]) (by simp [mass]) ..).congr fun s => ?_)
        (tendsto_count_boxes (H := H.about x) m₀ d₀ (by simp [mass, w]) (by simp [mass]) ..)
      have := h (Prod.map id U.K '' ({(E + A, E' + B), (E, H.about x), (H.about x, E')} ∪ Subtype.val '' (s : Set (Frames.Boxes P ψ)))) T.width
      simp only [one_mul, scaled, Set.image_image] at this
      rw [w]; convert this using 3
      · exact Prod.ext (by ext; simp) rfl
      rfl
    have r' E E' A B : rk ((T.sub E).box ((U.map j).sub E') A B) / (T.unit * U.unit) = rk ((T₀.sub E).box (U.sub E') A B) / (T₀.unit * U.unit) := by
      have := r 0 E E' A B
      rwa [Frame.D_zero, Frame.D_zero, inf_eq_left.2 ((Frames.box_le (T.sub E) ((U.map j).sub E') A B).trans (inf_le_inf (T.K_le _) ((U.map j).K_le _))),
        inf_eq_left.2 ((Frames.box_le (T₀.sub E) (U.sub E') A B).trans (inf_le_inf (T₀.K_le _) (U.K_le _)))] at this
    refine ⟨fun ψ => ⟨T.D (U.map j) ψ, fun E E' a b => rules_of_ranks (Curve.obeys_D m₀ u d₀ ψ E E' (w ▸ a) b) (by simp [w]) rfl (r ψ E E') (r' E E')⟩,
      fun ψ => ⟨(U.map j).D T ψ, fun E' E b a => rules_of_ranks (Curve.obeys_D u m₀ d₀.symm ψ E' E b (w ▸ a)) rfl (by simp [w]) (fun B A => ?_) fun B A => ?_⟩⟩
    · simpa only [Frames.box_comm _ _ B A, Frame.D_symm, Frame.sub_unit, Frame.map_unit, mul_comm U.unit] using r ψ.star E E' A B
    · simpa only [Frames.box_comm _ _ B A, Frame.sub_unit, Frame.map_unit, mul_comm U.unit] using r' E E' A B
  have both {T T'} (m : T ∈ C.frames ∪ (C₀.map j).frames) (m' : T' ∈ C.frames ∪ (C₀.map j).frames) (d : Disjoint T.sites T'.sites) :
      T.Compatible (max C.bound C₀.bound) (C.nhd ∩ C₀.nhd) T' := by
    by_cases n : T ∈ C.frames ∧ T' ∈ C.frames
    · exact compatible_mono (C.compatible n.1 n.2 d) (by simp) (by simp)
    refine compatible_mono (c := C₀.bound) (V := C₀.nhd) ?_ (by simp) (by simp)
    obtain m | ⟨T, m, rfl⟩ := m <;> obtain m' | ⟨T', m', rfl⟩ := m'
    exacts [(n ⟨m, m'⟩).elim, (mixed m m' d).1, (mixed m' m d.symm).2, (C₀.map j).compatible ⟨_, m, rfl⟩ ⟨_, m', rfl⟩ d]
  obtain ⟨D, -, -, e⟩ := Curve.exists_of_diagonals (Subtype.val : ↥(C.frames ∪ (C₀.map j).frames) → _) (le_max_of_le_left (c := C₀.bound) C.bound_nonneg)
    (inter_mem C.nhd_mem C₀.nhd_mem) (fun w => let ⟨T, m, l⟩ := C.unbounded w; ⟨⟨T, .inl m⟩, l⟩) fun T T' g g' => by
    obtain ⟨σ, -, d⟩ := exists_perm_disjoint Set.countable_empty T'.1.countable T.1.countable (by simp)
    exact ⟨σ, d, both (T.2.imp (C.translate_mem · g) ((C₀.map j).translate_mem · g))
      (T'.2.imp (fun m => C.move_mem (C.translate_mem m g') σ) fun m => (C₀.map j).move_mem ((C₀.map j).translate_mem m g') σ) d⟩
  have mem {T} (m : T ∈ C.frames ∪ (C₀.map j).frames) : T ∈ D.frames := e ▸ ⟨⟨T, m⟩, 1, 0, 1, by apply Frame.ext <;> simp [funext_iff]⟩
  obtain ⟨T, t, w, -⟩ := C.exists_frame U.width Set.countable_empty
  exact ⟨T, t, D.isCopy (mem (.inl t)) (mem (.inr ⟨U, m, rfl⟩)) w.symm⟩

end Grand.Descent
