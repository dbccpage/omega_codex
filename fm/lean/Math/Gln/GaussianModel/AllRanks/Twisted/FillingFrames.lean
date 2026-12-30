import Gln.GaussianModel.AllRanks.Twisted.Cancellation
import Gln.GaussianModel.AllRanks.Twisted.ThinDiagonalZeros

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P Λ : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {T T' U U' : Frame Ω G P}
  {w w' δ δ' : ℝ} {S A : Set Site} {E : Divisor G P}

structure Whole (C : Curve Ω G P) (w : ℝ) (T : Frame Ω G P) : Prop where
  mem : T ∈ C.frames
  width : T.width = w
  top : T.K 0 = ⊤

namespace Whole
variable (h : Whole C w T)
include h

theorem pos : 0 < w := not_le.1 fun l => by simpa [h.top, h.width, l] using T.rk_K 0

theorem unit : T.unit = w⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [h.top, h.width, h.pos.le] using (T.rk_K 0).symm)

theorem rk_K (E) : rk (T.K E) = max (1 - E.mass / w) 0 := by
  have := h.pos
  rw [T.rk_K, h.unit, h.width, mul_max_of_nonneg _ _ (by positivity), mul_zero]; congr 1; field_simp

theorem move (g) : Whole C w (T.move g) := ⟨C.move_mem h.mem g, h.width, by simp [h.top]⟩

variable [Complete Ω] [IsRich Ω]

omit [Complete Ω] [IsRich Ω] in
theorem map [Complete Ω'] [IsRich Ω'] (j : SitedFieldEmbedding Ω Ω') : Whole (C.map j).full w (T.map j) := ⟨⟨_, ⟨T, h.mem, rfl⟩, .refl _⟩, h.width, by simp [h.top]⟩

theorem exists_sites (f : C.IsFull) (c : S.Countable) (o : ∀ E, On S (T.K E)) : ∃ U, Whole C w U ∧ U.sites = S ∧ U.K = T.K :=
  ⟨{ T with sites := S, countable := c, on_K := o }, ⟨f T h.mem _ (.of_near rfl fun _ _ p => ⟨T, .refl T, by simp [p.le]⟩), h.width, h.top⟩, rfl, rfl⟩

theorem exists_smul (f : C.IsFull) (a : Auto Ω) (c : S.Countable) (o : On S a.1.graph) (l : T.sites ⊆ S) :
    ∃ U, Whole C w U ∧ U.sites = S ∧ ∀ E, U.K E = a • T.K E :=
  ⟨⟨(a • T.K ·), T.width, T.unit, S, T.unit_pos, c, fun E => Auto.smul_mem o (On.mono (T.on_K E) l), by simp [T.rk_K], by simp [T.K_sup, Auto.smul_inf]⟩,
    ⟨f T h.mem _ (.of_iso (Q := ⊤) (Θ := a.1.graph) rfl (Class.top _) (by simpa [h.top] using Auto.graphIso a) fun E => by rw [inf_top_eq]; rfl),
      h.width, by simp [h.top]⟩, rfl, fun _ => rfl⟩

theorem exists_smul_off (f : C.IsFull) (a : Auto Ω) (o : On Aᶜ a.1.graph) (d : Disjoint A T.sites) :
    ∃ U, Whole C w U ∧ Disjoint A U.sites ∧ ∀ E, U.K E = a • T.K E := by
  obtain ⟨S, l, c, o⟩ := exists_sites_in o
  exact (h.exists_smul f a (c.union T.countable) (On.inl o) (by simp)).imp fun U k => ⟨k.1, by rw [k.2.1]; sites, k.2.2⟩

theorem exists_down (f : C.IsFull) {N} (c : Cancel S ⊥ N) (e : T.K E = N) (s : S.Countable) (d : Disjoint c.new T.sites) :
    ∃ U, Whole C (w - E.mass) U ∧ U.sites = S ∪ c.new ∪ T.sites ∧ ∀ A, U.K A = c.down (T.K (E + A)) := by
  obtain ⟨U, a, -, b⟩ := Frame.IsCopy.exists_down (T := T.sub E) c s (by simp [e]) d
  obtain ⟨V, x, y, z⟩ := exists_sites (w := w - E.mass) ⟨f _ (C.sub_mem h.mem E) U a, by simp [a.width, h.width], by
    simpa [b, e] using c.down_source (κ := Unit)⟩ f ((s.union c.countable).union T.countable) fun A => b A ▸ c.on_down (T.on_K _)
  exact ⟨V, x, y, z ▸ b⟩

theorem exists_near_D (h' : Whole C w' T') (d : Disjoint T.sites T'.sites) (ψ : Profile G) (p : 0 < δ) : ∃ s : Finset (Divisor G P), ∃ η > 0,
    ∀ ⦃U U'⦄, Whole C w U → Whole C w' U' → Disjoint U.sites U'.sites → (∀ E ∈ s, dist (U.K E) (T.K E) ≤ η) → (∀ E ∈ s, dist (U'.K E) (T'.K E) ≤ η) →
      dist (U.D U' ψ) (T.D T' ψ) ≤ δ := by
  classical
  obtain ⟨s, b, l⟩ := T.exists_boxes T' ψ (show 0 < δ / 4 by positivity)
  obtain ⟨η, z, k⟩ := exists_pos_mul_lt p (8 * s.card)
  refine ⟨s.image (·.1) ∪ s.image (·.2), η, z, fun U U' u u' dj x y => ?_⟩
  have r := Curve.rk_D_eq h.mem h'.mem d u.mem u'.mem dj (u.width.trans h.width.symm) (u'.width.trans h'.width.symm) ψ
  rw [u.unit, u'.unit, ← h.unit, ← h'.unit, div_left_inj' (mul_pos T.unit_pos T'.unit_pos).ne'] at r
  have : exc (U.D U' ψ) (s.inf fun p => T.box T' p.1 p.2) ≤ s.card • (η + η) := by
    refine (excess_mono₃ (Finset.le_inf fun p m => U.D_le_box U' (b p m)) le_rfl).trans ((exc_finsetInf_le_sum₂ ..).trans (Finset.sum_le_card_nsmul _ _ _ fun p m => ?_))
    simp only [Frame.box, u.top, u'.top, h.top, h'.top, top_inf_eq, inf_top_eq]
    grw [excess_le_dist₂, dist_sup_sup, x _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m)), y _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))]
  rw [h.top, h'.top, top_inf_eq, top_inf_eq] at l; rw [nsmul_eq_mul] at this
  rw [dist_eq_two_mul_excess]; linarith [excess_triangle₄ (U.D U' ψ) (s.inf fun p => T.box T' p.1 p.2) (T.D T' ψ)]

end Whole

variable [Complete Ω]

theorem smul_D (a : Auto Ω) (e : ∀ E, U.K E = a • T.K E) (e' : ∀ E, U'.K E = a • T'.K E) (ψ) : U.D U' ψ = a • T.D T' ψ := eq_of_forall_le_iff fun X => by
  have l (X Y : Ω.Sub Unit) : a • X ≤ a • Y ↔ X ≤ Y := (Auto.toEmb a).le_iff
  rw [← smul_inv_smul a X, l]; simp only [Frame.le_D, Frame.box, e, e', ← Auto.smul_inf, ← Auto.smul_sup, l]

def Like (C : Curve Ω G P) (w : ℝ) (s : Finset Λ) (δ : ℝ) (E : Λ → Divisor G P) (X : Λ → Ω.Sub Unit) : Prop :=
  ∃ U, Whole C w U ∧ ∀ i ∈ s, dist (U.K (E i)) (X i) ≤ δ

variable {s t : Finset Λ} {E : Λ → Divisor G P} {X Y : Λ → Ω.Sub Unit}

theorem Like.mono (h : Like C w s δ E X) (l : t ⊆ s) (l' : δ ≤ δ') : Like C w t δ' E X := h.imp fun _ h => ⟨h.1, fun i m => (h.2 i (l m)).trans l'⟩

theorem Like.off (h : Like C w s δ E X) (c : A.Countable) (o : ∀ i ∈ s, On Aᶜ (X i)) :
    ∃ U, Whole C w U ∧ Disjoint A U.sites ∧ ∀ i ∈ s, dist (U.K (E i)) (X i) ≤ δ := by
  obtain ⟨U, u, d⟩ := h
  choose S l cS oS using fun i : s => o i i.2
  obtain ⟨g, f, dj⟩ := exists_perm_disjoint (Set.countable_iUnion cS) U.countable c (Set.subset_compl_iff_disjoint_left.1 (Set.iUnion_subset l))
  refine ⟨_, u.move g, dj, fun i m => ?_⟩
  rw [← oS ⟨i, m⟩ g fun x h => f x (Set.mem_iUnion_of_mem _ h)]; simpa using d i m

variable [IsRich Ω]

theorem Like.smul (h : Like C w s δ E X) (f : C.IsFull) (a : Auto Ω) (l : ∀ i ∈ s, dist (a • X i) (Y i) ≤ δ') : Like C w s (δ + δ') E Y := by
  obtain ⟨U, u, d⟩ := h
  obtain ⟨V, v, -, e⟩ := u.exists_smul_off (A := ∅) f a (by simp) (by simp)
  exact ⟨V, v, fun i m => by grw [e, dist_triangle _ (a • X i), dist_smul, d i m, l i m]⟩

end Grand.Twisted
