import Gln.GaussianModel.AllRanks.Base.SpanningFrames
import Gln.GaussianModel.AllRanks.AmbientModel.MixtureInvarianceVote

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' L : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [World L] {ι : Type} [Finite ι] {S R : Set Site} {u : Label Ω ℝ} {X : Ω.Sub ι} {s δ w Λ : ℝ}

theorem exists_ballot {F k : SubField Ω} {k' : Class Ω'} (b : IsUniformDisjointLabel u S R) (σ : PartialFieldEmb F Ω') (m : u.In k.toClass) (l : k ≤ F)
    (into : ∀ X : Ω.Sub Unit, k X → k' (σ X)) : ∃ u', IsUniformDisjointLabel u' S R ∧ u'.In k' ∧ ∀ X : Ω.Sub ι, F X → σ (subspaceMixtureVote u S X) = subspaceMixtureVote u' S (σ X) := by
  have h (V) : F (u V) := l (m V)
  let u₀ : Label F.lin ℝ := ⟨fun V => F.toLin (u V), u.law, u.prob, fun a b => by rw [u.union a b, F.toLin.map_sup (h _) (h _)],
    fun a => by rw [F.toLin.rk_eq (h _), u.rk_eq a], fun a => by simp [u.junk a]⟩
  have e (V) : F.incl (u₀ V) = u V := F.incl_toLin (h V)
  have e₀ : u₀.image F.incl.toEmb = u := by cases u; simp only [Label.image, e]; rfl
  have b₀ : IsUniformDisjointLabel u₀ S R := ⟨b.uniform, b.shared, b.countable, b.disjoint, fun V => F.toLin.on (h V) (b.on V)⟩
  refine ⟨_, b₀.image (σ.after F.incl fun _ _ => F.incl_mem), fun V => into (F.incl (u₀ V)) ((e V).symm ▸ m V), fun X x => ?_⟩
  obtain ⟨X, rfl⟩ := F.exists_incl x
  exact (congrArg (σ ·) ((b₀.map_subspaceMixtureVote F.incl X).trans (by rw [e₀]))).symm.trans (b₀.map_subspaceMixtureVote (σ.after F.incl fun _ _ => F.incl_mem) X)

theorem vote_tiltHt_coordInvariant_le {u : Label L ℝ} (b : IsUniformDisjointLabel u S R) (m : u.In Neutral) (p : 0 ≤ Λ) (X : L.Sub ι) : tiltHt Λ (subspaceMixtureVote u S X) ≤ tiltHt Λ X := by
  obtain ⟨B, bdl, -, e⟩ := exists_tiltHt' p X
  have h := b.vote_bdl_mixture_and_ht_le m bdl
  grw [tiltHt_le p h.1, h.2, b.dist_subspaceMixtureVote_le, e]

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {H : General v L}

theorem vote_bounded_coordInvariant (b : IsUniformDisjointLabel u S R) (m : u.In v.const.toClass) (x : v.Subbundle₃ X) : v.Subbundle₃ (subspaceMixtureVote u S X) := by
  obtain ⟨L, _, j, h⟩ := exists_presents v
  have le : v.const ≤ j.range := h.range_eq ▸ v.const_le
  obtain ⟨u', b', m', e⟩ := exists_ballot (ι := ι) (k' := Neutral) b j.invOn m le fun X c => h.const_iff.1 (by rwa [j.apply_invOn (le c)])
  rw [← j.apply_invOn (b.vote_mixture_mem_subField (fun V => le (m V)) (h.range_eq ▸ x.1)), h.bdl_iff, e X (h.range_eq ▸ x.1)]
  exact (b'.vote_bdl_mixture_and_ht_le m' (h.bdl_iff.1 (by rwa [j.apply_invOn (h.range_eq ▸ x.1)]))).1

variable (v) in
structure Near (A : Ω.Sub ι) (c : P → Ω.Sub ι) : Prop where
  field : v.field A
  tendsto : Tendsto (fun y => dist (v.val y A) (c y)) (far G P) (𝓝 0)

namespace Near
variable {A B : Ω.Sub ι} {c d : P → Ω.Sub ι} {X : ℕ → Ω.Sub ι}

theorem const (a : v.const A) : Near v A fun _ => A := ⟨v.const_le a, by simp [v.val_const _ a]⟩

protected theorem sup (a : Near v A c) (b : Near v B d) : Near v (A ⊔ B) fun y => c y ⊔ d y := ⟨v.field.sup a.1 b.1, squeeze_zero (fun _ => dist_nonneg)
  (fun y => (dist_triangle ..).trans (add_le_add le_rfl (dist_sup_sup (v.val y A) (v.val y B) ..))) (by simpa using (v.tendsto_val_sup a.1 b.1).add (a.2.add b.2))⟩

protected theorem inf (a : Near v A c) (b : Near v B d) : Near v (A ⊓ B) fun y => c y ⊓ d y := ⟨v.field.inf a.1 b.1, squeeze_zero (fun _ => dist_nonneg)
  (fun y => (dist_triangle ..).trans (add_le_add le_rfl (dist_inf_inf (v.val y A) (v.val y B) ..))) (by simpa using (v.tendsto_val_inf a.1 b.1).add (a.2.add b.2))⟩

protected theorem sorted (x : ∀ i, v.field (X i)) (n r : ℕ) : Near v (sorted X n r) fun y => sorted (fun i => v.val y (X i)) n r := by
  induction n generalizing r with
  | zero => cases r <;> simp only [sorted_zero, sorted_nil] <;> exact const (by simp)
  | succ n ih =>
    cases r <;> simp only [sorted_zero, sorted_succ]
    exacts [const (by simp), (ih _).sup ((ih _).inf ⟨x n, by simp⟩)]

protected theorem near_sortedMixture (m : u.In v.const.toClass) (x : ∀ i, v.field (X i)) (n : ℕ) : Near v (sortedMixture u n X) fun y => sortedMixture u n fun i => v.val y (X i) := by
  have c (r) : v.const (equalLabelPartition u n r) := m _
  simp only [sortedMixture, Partition.mix]
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.cons_induction with
  | empty => simp only [Finset.sup_empty]; exact const (by simp)
  | cons r t _ ih => simp only [Finset.sup_cons]; exact ((Near.sorted x ..).inf (const (v.const.pow (c r)))).sup ih

end Near

theorem vote_size_coordInvariant {k : SubField Ω} (b : IsUniformDisjointLabel u S R) (m : u.In k.toClass) (l : k ≤ v.const) (n : ∀ X : Ω.Sub Unit, k X → Neutral (H.emb X)) (x : H.Size X s δ) :
    H.Size (subspaceMixtureVote u S X) s δ := H.size_of_forall fun ε p => by
  obtain ⟨u', b', m', e⟩ := exists_ballot (ι := ι) b H.emb m l n
  have c : u.In v.const.toClass := fun V => l (m V)
  have f : u.In v.field.toClass := fun V => v.const_le (c V)
  obtain ⟨T, cT, o⟩ := exists_on X
  replace o : On (S ∪ T \ S) X := On.mono o (by simp)
  obtain ⟨g, copies, d⟩ := exists_copies ℕ b.shared (cT.mono Set.sdiff_subset) b.countable Set.disjoint_sdiff_right
  obtain ⟨N, small⟩ := ((tendsto_const_nhds (x := (Nat.card ι : ℝ)).div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).eventually_le_const (half_pos p)).exists
  have near {X : Ω.Sub ι} (o : On (S ∪ T \ S) X) := (b.dist_sortedMixture_le copies d o N).trans small
  have copy (i) := v.field.perm_mem (g i) x.field
  refine (General.Size.move (s := s) (δ := δ + ε / 2) ⟨sortedMixture_mem f copy N, fun Λ z => ?_⟩ (b.vote_mixture_mem_subField f x.field) (near o)).mono (by linarith) (by linarith)
  refine H.le_of_near (sortedMixture_mem f copy N) z (((x.le Λ z).add_const (Λ * (ε / 2))).trans (by linarith)) (Near.near_sortedMixture c copy N).2 fun y r => ?_
  have cX := v.const_val r x.field
  have cT := sortedMixture_mem c (fun i => v.const.perm_mem (g i) cX) N
  simp only [(v.val y).map_perm _ x.field]
  refine ⟨cT, ?_⟩
  grw [tiltHt_le_add z _ (H.emb (subspaceMixtureVote u S (v.val y X))), H.emb.dist_eq cT (b.vote_mixture_mem_subField c cX), near ((v.val y).on x.field o), e _ cX, vote_tiltHt_coordInvariant_le b' m' z, General.tilt]

theorem Whole.alike {T T' : Frame Ω G P} (h : Whole v w T) (h' : Whole v w T') : Grand.Alike T.K T'.K := .of_near fun s ε p => by
  have := (C.isCopy h.mem.1 h'.mem.1 (h'.width.trans h.width.symm)).nearIso (fun E : s => E.1) p
  rw [h.top, h'.top] at this
  obtain ⟨Θ, θ, d⟩ := Maass.Descent.Limit.exists_turn this
  exact ⟨_, _, .turn θ _, .refl _, d⟩

end Grand.Base
