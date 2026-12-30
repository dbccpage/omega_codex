import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CompositumExtension
import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Field
import Gln.GaussianModel.Foundations.Laurent.Universes.Existence

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set

variable {k K F R R' I : Type} [OpField k] [OpField K] [OpField F] [OpField R] [OpField R'] [Consts k F] [Consts k K] {ε ω : ℝ} {T : Set Site}

theorem error_map {K' : Type} [OpField K'] {c : K →+* R} {c' : K' →+* R'} (j : K →+* K') (φ : R →+* R') (e : ∀ a, φ (c a) = c' (j a)) (z h Φ) :
    error c' ω (φ z) (φ h) (j Φ) ≤ error c ω z h Φ := le_ciInf fun a => (weight_le (j a)).trans_eq (by simp only [← e, ← map_mul, ← map_sub, norm_hom])

theorem error_copy (g : 𝔖) (z h : F) (Φ : k) : error (emb k F).toRingHom ω (g • z) (g • h) (g • Φ) ≤ error (emb k F).toRingHom ω z h Φ :=
  error_map (MulSemiringAction.toRingHom 𝔖 k g) (MulSemiringAction.toRingHom 𝔖 F g) (by simp) ..

structure IsFrame (ε : ℝ) (p : k) (z : F) : Prop where
  pos : 0 < ‖p‖
  dvd : emb k F p ∣ z
  rich (a : k) : ‖p‖ * (‖a‖ - ε) ≤ ‖z * emb k F a‖

theorem IsFrame.copy {p : k} {z : F} (h : IsFrame ε p z) (g : 𝔖) : IsFrame ε (g • p) (g • z) :=
  ⟨by simpa using h.pos, by simpa using map_dvd (MulSemiringAction.toRingHom 𝔖 F g) h.dvd, (MulAction.surjective g).forall.2 (by simpa [← smul_mul'] using h.rich)⟩

variable (k F) in
def IsAmenable : Prop := ∀ (S : Finset F) (T : Set Site), T.Countable → ∀ ε > 0, ∃ (p : k) (z : F), IsFrame ε p z ∧ Lies Tᶜ p ∧ Lies Tᶜ z ∧
  ∀ s ∈ S, ∃ Φ, error (emb k F).toRingHom ‖p‖ z s Φ ≤ ε

theorem isAmenable_of_halves (h : ∀ S : Finset F, ∀ ε > 0, ∃ (p : k) (z : F), IsFrame ε p z ∧ ∀ s ∈ S, ∃ Φ, error (emb k F).toRingHom ‖p‖ (od z) (ev s) Φ ≤ ε) :
    IsAmenable k F := fun S T c ε q => by
  obtain ⟨p, z, f, h⟩ := h S ε q
  obtain ⟨A, a, l⟩ := exists_lies ((↑) : S → F)
  obtain ⟨g, off⟩ := exists_copy_off (p, z) (c.union a)
  obtain ⟨⟨u, e⟩, v, o⟩ := And.intro (exists_move_eq TestsBoundedBy.even ((↑) : S → F)) (exists_move_eq TestsBoundedBy.odd (p, z))
  obtain ⟨γ, x, y⟩ := Apart.exists_glue (g := u⁻¹) (h := g * v⁻¹) ((lies_move TestsBoundedBy.even l).apart (lies_move TestsBoundedBy.odd (Nominal.lies (p, z)))
    (disjoint_halves.mono (image_subset_range ..) (image_subset_range ..))) <| by
      rw [e, o, mul_smul, inv_smul_smul, inv_smul_smul]; exact l.apart off (disjoint_compl_right.mono_left subset_union_right)
  replace off := lies_prod.1 (off.mono (compl_subset_compl.2 subset_union_left))
  refine ⟨_, _, f.copy g, off.1, off.2, fun s m => let ⟨Φ, h⟩ := h s m; ⟨γ • Φ, ((error_copy γ ..).trans h).trans' (le_of_eq ?_)⟩⟩
  conv_rhs at x => rw [e, inv_smul_smul]
  conv_rhs at y => rw [o, mul_smul, inv_smul_smul]
  rw [move_pair] at y
  rw [rank_smul, show γ • od z = g • z from congrArg Prod.snd y,
    show γ • ev s = s from (congrArg (γ • ·) (map_move _ (fun x : S → F => x ⟨s, m⟩) (fun _ _ => rfl) (↑)).symm).trans (congrFun x ⟨s, m⟩)]

def IsFresh (c : K →+* R) : Prop := ∀ h : R, ∃ T : Set Site, T.Countable ∧ ∀ t, Lies Tᶜ t → c t ⫫ h

variable (k) in
structure IsPair (a : F →+* R) (c : K →+* R) : Prop where
  const (x : k) : a (emb k F x) = c (emb k K x)
  free : IsFresh c
  rich {z : F} {ω r : ℝ} : 0 < ω → (∀ b : k, ω * (‖b‖ - r) ≤ ‖z * emb k F b‖) → ∀ t, ω * (‖t‖ - r) ≤ ‖a z * c t‖

theorem free_move (c : K →ₒ R) (J : Site ↪ Site) (h : R) : ∃ T : Set Site, T.Countable ∧ ∀ t, Lies Tᶜ t → c (move J t) ⫫ h := let ⟨_, n, l⟩ := exists_lies h
  ⟨_, n.preimage J.injective, fun _ o => c.apart ((lies_move J o).apart l (disjoint_left.2 (forall_mem_image.2 fun _ => id)))⟩

theorem free_hom (c : K →ₒ R) (h : R) : ∃ T : Set Site, T.Countable ∧ ∀ t, Lies Tᶜ t → c t ⫫ h :=
  (exists_lies h).imp fun _ => .imp_right fun l _ o => c.apart (o.apart l disjoint_compl_left)

variable (k F) in
theorem isPair_self : @IsPair k k F F _ _ _ _ _ ⟨.id k⟩ (.id F) (emb k F).toRingHom := letI : Consts k k := ⟨.id k⟩; ⟨fun _ => rfl, free_hom _, fun _ => id⟩

theorem IsFrame.beside {p : k} {z : F} (f : IsFrame ε p z) (a : F →+* R) {h : R} (o : a (emb k F p) ⫫ h) : Beside ‖p‖ (a z) h :=
  ⟨_, map_dvd a f.dvd, by simp, by simp [o.symm.rank_mul, mul_comm]⟩

namespace IsPair

variable {a : F →+* R} {c : K →+* R} {a' : F →+* R'} {c' : K →+* R'}

theorem _root_.FormsAsCovers.Summit.Diagonal.True.IsFresh.commute [Serves k K] (h : IsFresh c) (const : ∀ x, a (emb k F x) = c (emb k K x)) {s t} (o : t ⫫ s) :
    Commute (c t) (a s) := by
  obtain ⟨⟨T, n, free⟩, A, m, x, y⟩ := And.intro (h (a s)) o.exists_countable
  obtain ⟨B, sub, b, l⟩ := x.exists_countable
  obtain ⟨g, fix, off⟩ := Site.exists_move_off m b (n.mono (diff_subset (t := A))) disjoint_sdiff_right
  obtain ⟨θ, u, p, e⟩ := Serves.out (K := k) g A (fun _ => t) m fix
  have one : Commute (c (emb k K θ)) (a s) := const θ ▸ ((emb k F).apart (p.apart y disjoint_compl_left)).commute.map a
  have two := (free _ ((l.image g).mono (image_subset_iff.2 fun i k j =>
    disjoint_left.1 off ⟨j, fun a => sub k (g.injective (fix _ a) ▸ a)⟩ ⟨i, k, rfl⟩))).commute
  replace e : c (emb k K θ) * c t = c (g • t) * c (emb k K θ) := by simpa using congrArg c (e 0)
  exact ((u.map (emb k K)).map c).mul_left_cancel (by rw [← mul_assoc, e, (two.mul_left one).eq, ← e, one.left_comm])

theorem commute [Serves k K] (h : IsPair k a c) {s t} : t ⫫ s → Commute (c t) (a s) := h.free.commute h.const

theorem exists_hom [Serves k K] (am : IsAmenable k F) (h : IsPair k a c) (h' : IsPair k a' c') (top : field (range a ∪ range c) = ⊤) :
    ∃ φ : R →+* R', (∀ s, φ (a s) = a' s) ∧ ∀ t, φ (c t) = c' t := by
  classical
  let I := Finset F × Finset {T : Set Site // T.Countable} × ℕ
  choose p z f lp lz e using fun i : I => am i.1 (⋃ T ∈ i.2.1, T.1) (i.2.1.countable_toSet.biUnion fun T _ => T.2) _ (Nat.one_div_pos_of_nat (n := i.2.2))
  have off {T : Set Site} (n : T.Countable) : ∀ᶠ i : I in atTop, Lies Tᶜ (p i) ∧ Lies Tᶜ (z i) := (eventually_ge_atTop ((∅, {⟨T, n⟩}, 0) : I)).mono fun i l =>
    have sub := compl_subset_compl.2 (subset_biUnion_of_mem (u := Subtype.val) (l.2.1 (Finset.mem_singleton_self _)))
    ⟨(lp i).mono sub, (lz i).mono sub⟩
  have small {ε : ℝ} (q : 0 < ε) (s : F) : ∀ᶠ i : I in atTop, 1 / (i.2.2 + 1 : ℝ) ≤ ε ∧ s ∈ i.1 := let ⟨n, l⟩ := exists_nat_one_div_lt q
    (eventually_ge_atTop (({s}, ∅, n) : I)).mono fun i m => ⟨(Nat.one_div_le_one_div m.2.2).trans l.le, m.1 (by simp)⟩
  have frames {R} [OpField R] {a : F →+* R} {c : K →+* R} (h : IsPair k a c) : AreFrames c atTop (‖p ·‖) (a <| z ·) := ⟨fun i => (f i).pos,
    fun x => let ⟨T, n, o⟩ := h.free x; (off n).mono fun i l => (f i).beside a (h.const _ ▸ o _ (by simpa using l.1)),
    fun ε q => (small q 0).mono fun i l t => by grw [← l.1]; exact h.rich (f i).pos (f i).rich t⟩
  have one (s) : Paired c c' atTop (‖p ·‖) (a <| z ·) (a' <| z ·) (a s, a' s) := fun ε q => (small q s).mono fun i l => let ⟨Φ, e⟩ := e i s l.2
    ⟨_, (error_map (emb k K).toRingHom a h.const ..).trans (e.trans l.1), (error_map (emb k K).toRingHom a' h'.const ..).trans (e.trans l.1)⟩
  have two (t) : Paired c c' atTop (‖p ·‖) (a <| z ·) (a' <| z ·) (c t, c' t) := fun ε q => let ⟨T, n, l⟩ := exists_lies t; (off n).mono fun i o =>
    have o := l.apart o.2 disjoint_compl_right
    ⟨t, (error_const (h.commute o)).trans q.le, (error_const (h'.commute o)).trans q.le⟩
  exact (exists_hom_of_frames (frames h) (frames h') (top_unique (top ▸ field_mono (union_subset (range_subset_iff.2 (⟨_, one ·, rfl⟩))
    (range_subset_iff.2 (⟨_, two ·, rfl⟩)))))).imp fun φ e => ⟨(e _ <| one ·), (e _ <| two ·)⟩

end IsPair

theorem exists_eq_move {α : Type} [MulAction 𝔖 α] [Nominal α] {J : Site ↪ Site} {x : α} (l : Lies (range J) x) : ∃ y, move J y = x := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (c.preimage J.injective) J.injective.injOn
  refine ⟨g⁻¹ • x, (move_eq J (lies_smul_iff.2 (l.mono fun s m => ?_)) e).trans (smul_inv_smul ..)⟩
  obtain ⟨t, rfl⟩ := sub m
  rwa [mem_preimage, ← e t m, Equiv.Perm.inv_def, g.symm_apply_apply]


theorem exists_shadow_on (j : k →ₒ K) (J : Site ↪ Site) (a : K) (c : T.Countable) : ∃ (b : k) (W : Set Site), W.Countable ∧ Disjoint T W ∧ ‖b‖ = ‖a‖ ∧
    ∀ x, Lies Wᶜ x → ‖x * move J b‖ ≤ ‖j x * move J a‖ := by
  obtain ⟨σ, e⟩ : ∃ σ : GaussianFoundations.Galois.SitedFieldEmbedding (GaussianFoundations.Laurent.lin k) (GaussianFoundations.Laurent.lin K), ∀ x, OpHom.ofFEmb σ (toOp k x) = toOp K (j x) :=
    ⟨((toOp K).comp (j.comp (ofOp k))).toSitedFieldEmbedding, by simp⟩
  have big : ¬(range J).Countable := fun h => not_countable_univ (preimage_range J ▸ h.preimage J.injective)
  obtain ⟨S, sub, s, l⟩ := (image_univ ▸ lies_move J (Nominal.lies a)).exists_countable
  obtain ⟨W, le, w, inf⟩ := Infinite.exists_subset_countable_infinite (s := range J \ (S ∪ T)) fun f => big (f.countable.of_diff (s.union c))
  rw [subset_diff, disjoint_union_right] at le
  obtain ⟨Y, on, dom⟩ := Tuples.exists_dominates (X := (toOp K (move J a)).range) Products.out.packings σ (l.of fun g e => by
    conv_rhs => rw [← e, map_smul]
    simp; rfl) s inf le.2.1.symm
  obtain ⟨b, -, -, rfl⟩ := Products.out.exists_proj (show (⊤ : GaussianFoundations.Galois.SubField _) Y from trivial)
  obtain ⟨b, rfl⟩ := toOp_surjective b
  obtain ⟨g, fix, o⟩ := Companion.Blocks.exists_move (x := (toOp k b).range) (Lies.mono on (union_subset sub le.1)) big b
  obtain ⟨y, o⟩ := exists_eq_move o
  rw [show (toOp k b).range = (toOp k (move J y)).range by rw [o, ← fix, map_smul]; simp; rfl] at dom
  refine ⟨y, W, w, le.2.2.symm, by simpa [move] using dom.rk_eq, fun x l => ?_⟩
  have := dom.le (C := (toOp k x).ker) <| l.of fun g e => by
    conv_rhs => rw [← e, map_smul]
    simp; rfl
  rw [← (toOp k).rank_map, ← (toOp K).rank_map, map_mul, map_mul, ← Volume.exc_range_ker_eq_norm_mul, ← Volume.exc_range_ker_eq_norm_mul, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, dom.rk_eq, ← e]
  exact sub_le_sub_left (by rwa [show (OpHom.ofFEmb σ (toOp k x)).ker = σ (toOp k x).ker by simp [Op.ker]]) _

theorem hom_move (φ : F →ₒ R) (J) (s : F) : φ (move J s) = move J (φ s) := map_move J φ (map_smul φ) s

variable [Serves k K] [Countable I] (am : IsAmenable k F) {a : F →ₒ R} {c : K →ₒ R} (h : IsPair k a.toRingHom c.toRingHom)
include am h

theorem IsPair.exists_shadow (J : Site ↪ Site) (t : K) (s : I → F) : ∃ b : k, ‖b‖ = ‖t‖ ∧ ∀ i, ‖s i * emb k F (move J b)‖ ≤ ‖a (s i) * c (move J t)‖ := by
  obtain ⟨T, n, l⟩ := (lies_pi.2 (Nominal.lies <| s ·)).exists_countable
  obtain ⟨b, W, w, d, rank, le⟩ := exists_shadow_on (emb k K) J t l.1
  refine ⟨b, rank, fun i => le_of_forall_pos_le_add fun ε q => ?_⟩
  generalize move J b = b, move J t = t at le ⊢
  obtain ⟨A, n, o⟩ := exists_lies (s i, b, t)
  obtain ⟨p, z, f, lp, lz, e⟩ := am {s i} _ (n.union w) _ (div_pos q four_pos)
  obtain ⟨Φ, e⟩ := e (s i) (by simp)
  obtain ⟨g, fix, off⟩ := (lies_prod.2 ⟨(l.2.apply i).mono d.subset_compl_right, lz.mono (by simp)⟩).exists_copy w (Nominal.lies Φ)
  replace e := (error_copy g ..).trans e
  rw [show g • s i = s i from congrArg Prod.fst fix, show g • z = z from congrArg Prod.snd fix] at e
  have dis : Disjoint A (A ∪ W)ᶜ := disjoint_compl_right.mono_left subset_union_left
  simp only [lies_prod] at o
  have one := (f.beside (.id F) (h := s i * emb k F b) ((emb k F).apart ((o.1.apart lp dis).mul ((emb k F).apart (o.2.1.apart lp dis))).symm)).abs_le
    (c := (emb k F).toRingHom) f.pos f.rich (g • Φ * b)
  have two := (f.beside a.toRingHom (h := a (s i) * c t) (a.apart ((emb k F).apart ((a.apart (o.1.apart lp dis)).mul (c.apart (o.2.2.apart lp dis))).symm))).abs_le
    f.pos (h.rich f.pos f.rich) (emb k K (g • Φ) * t)
  replace one := one.trans (add_le_add le_rfl ((error_mul ..).trans (add_le_add e (error_const ((emb k F).apart (o.2.1.apart lz dis)).commute))))
  replace two := two.trans (add_le_add le_rfl ((error_mul ..).trans (add_le_add ((error_map (emb k K).toRingHom _ h.const ..).trans e)
    (error_const (h.commute (o.2.2.apart lz dis))))))
  linarith [le _ off, abs_le.1 one, abs_le.1 two]

theorem IsPair.exists_extension (top : field (range a ∪ range c) = ⊤) {U : Ultrafilter I} {J : Site ↪ Site} (e : F →+* UltraPower F U)
    (const : ∀ x, e (emb k F x) = UltraPower.diag U (move J (emb k F x))) :
    ∃ Θ : R →+* UltraPower R U, (∀ s, Θ (a s) = UltraPower.map U a (e s)) ∧ ∀ t, Θ (c t) = UltraPower.diag U (c (move J t)) := by
  refine h.exists_hom (a' := (UltraPower.map U a).toRingHom.comp e) (c' := ((UltraPower.diag U).comp c).toRingHom.comp (moveHom J)) am
    ⟨fun x => ?_, free_move ((UltraPower.diag U).comp c) J, fun {z ω r} _ rich t => ?_⟩ top
  · simpa [const, ← hom_move] using congrArg (UltraPower.diag U) (h.const (move J x))
  obtain ⟨s, eq⟩ := UltraPower.mk_surjective U (e z)
  obtain ⟨b, rank, le⟩ := h.exists_shadow am J t s
  grw [← rank, rich, ← norm_hom e]
  have := le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank U (s * fun _ => emb k F (move J b)))
    (UltraPower.tendsto_rank U ((a <| s ·) * fun _ => c (move J t))) le
  rw [map_mul, map_mul] at this
  simpa [const, ← eq, ← hom_move] using this

end FormsAsCovers.Summit.Diagonal.True
