import Gln.GaussianModel.AllRanks.Base.NearbyFrame

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent.Limit (Congruent isOpen_congruent exists_list exists_turn)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {I : Type*} {w δ : ℝ}
  {T T' : Frame Ω G P} {B : Ω.Sub Unit} {R : Set Site}

variable [IsRich Ω] {N : Net v I} (m : N.Model T)
include m

theorem tracks_congruent {J : Type} {s : Finset J} {u} {X Y : J → Ω.Sub Unit} {X' : J → I → _} {D D'} (x : ∀ j, N.Tracks T (X j) (X' j))
    (y : ∀ j, N.Tracks T (Y j) fun _ => Y j) (d : N.Tracks T D D') (c : Congruent s u δ X Y D) : ∀ᶠ i in N.l, Congruent s u δ (X' · i) Y (D' i) := by
  have sup {X : Ω.Sub Unit} {X' : I → Ω.Sub Unit} (a : N.Tracks T X X') := (m.sup_inf a d).1
  have unit := (m.rank (y u)).const_mul δ
  have c₁ := (m.rank (m.sup_inf (y u) d).2).eventually_lt unit c.2.1
  have c₂ := (m.rank (m.sup_inf (x u) d).2).eventually_lt unit c.2.2.1
  have c₃ := (m.dist (sup (y u)) (sup (x u))).eventually_lt unit c.2.2.2.1
  have c₄ (j : s) := (m.dist (sup (m.sup_inf (x j) (y u)).2) (sup (m.sup_inf (y j) (x u)).2)).eventually_lt unit (c.2.2.2.2 j)
  exact ((m.rank (x u)).eventually_const_lt c.1).and (c₁.and (c₂.and (c₃.and (eventually_all.2 c₄))))

theorem exists_tracked {V} (n : V ∈ 𝓝 fun ψ : Profile G => T.K (ψ.about v.base)) (c : R.Countable) :
    ∃ X ∈ V, ∃ (Y : Profile G → I → Ω.Sub Unit) (U : Set Site), U.Countable ∧ Disjoint U R ∧ (∀ ψ, N.Tracks T (X ψ) (Y ψ)) ∧
      ∀ ψ i, v.const (Y ψ i) ∧ On (N.sites ∪ U) (Y ψ i) := by
  classical
  obtain ⟨s, ε, p, near⟩ := exists_list n
  choose E b o d using fun ψ => Whole.exists_sections ⟨m.mem, m.width, m.top⟩ ψ p (N.countable.union c)
  choose U l c oU using fun ψ => On.exists_countable (o ψ)
  choose Y r oY using fun ψ => N.exists_rel (b ψ) (On.mono (o ψ) (Set.compl_subset_compl.2 Set.subset_union_left))
  refine ⟨fun ψ => if ψ ∈ s then (v.Γ T (E ψ)).map .snd else ⊤, near _ fun ψ h => by simpa [h] using d ψ, fun ψ i => if ψ ∈ s then (Y ψ i).map .snd else ⊤,
    ⋃ ψ ∈ s, U ψ, s.countable_toSet.biUnion fun ψ _ => c ψ,
    Set.disjoint_iUnion₂_left.2 fun ψ _ => (Set.subset_compl_iff_disjoint_right.1 (l ψ)).mono_right Set.subset_union_right, fun ψ => ?_, fun ψ i => ?_⟩ <;>
    by_cases h : ψ ∈ s <;> simp only [h, ite_true, ite_false]
  exacts [⟨_, _, _, _, _, r ψ, rfl, rfl⟩, m.const (Class.top _) (Class.top _),
    ⟨v.const.map ((r ψ).const i), (On _).map (oY ψ _ (On.mono (oU ψ) (Set.subset_iUnion₂ (s := fun ψ _ => U ψ) ψ h)) i)⟩, ⟨Class.top _, Class.top _⟩]

theorem eventually_frame (full : C.IsFull) (b : v.Subbundle₃ B) (cR : R.Countable) (oB : On R B) (dR : Disjoint R N.sites) (p : 0 < δ) :
    ∀ᶠ i in N.l, ∃ T, Whole v 1 T ∧ Disjoint R T.sites ∧ ∃ X, v.const X ∧ exc (v.Γ T B) X ≤ 3 * δ ∧ N.mult i * exc X (N.kernel i ⊔ B) ≤ δ := by
  classical
  have h : Whole v 1 T := ⟨m.mem, m.width, m.top⟩
  obtain ⟨RB, rB, -⟩ := N.exists_rel b (On.compl oB dR.symm)
  obtain ⟨n, ψ, y, ry, model, cloud⟩ := h.exists_orbit_points_exc_le (m.dom rB) p
  obtain ⟨T', h', dT⟩ : ∃ T', Whole v 1 T' ∧ Disjoint N.sites T'.sites := let ⟨g, d⟩ := Site.exists_disjoint T.countable N.countable; ⟨_, h.move g, d⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (n * 200)
  obtain ⟨α, u, -, c⟩ := (eventually_congruent v one_pos ((Finset.range n).image ψ) η0).exists
  replace c := c h h' (dT.mono_left m.sites).symm
  obtain ⟨RD, rD, -⟩ := N.exists_rel (v.subbundle_kernel h'.mem α) (On.compl (T'.on_K _) dT)
  obtain ⟨Z, eZ⟩ : ∃ Z : (Profile G → Ω.Sub Unit) → Ω.Sub Unit, Z = fun X => (Finset.range n).inf fun j => X (ψ j) ⊔ v.val (y j) B := ⟨_, rfl⟩
  have cont : Continuous Z := eZ ▸ Continuous.finset_inf_apply fun _ _ => by fun_prop
  have n₁ := (isOpen_congruent (s := (Finset.range n).image ψ) (u := u) (δ := η) continuous_id (continuous_const (y := fun ψ : Profile G => T'.K (ψ.about v.base)))
    (continuous_const (y := T'.D T α))).mem_nhds (x := fun ψ : Profile G => T.K (ψ.about v.base)) c
  have n₂ := ((show Continuous fun X => exc (Z X) (v.Γ T B) by fun_prop).tendsto fun ψ => T.K (ψ.about v.base)).eventually_lt_const (u := δ) (by rwa [eZ])
  obtain ⟨X, ⟨c, model⟩, Y, U, cU, dU, tX, mem⟩ := exists_tracked m (inter_mem n₁ n₂) (T'.countable.union cR)
  rw [Set.disjoint_union_right] at dU
  have tD : N.Tracks T (T'.D T α) RD := ⟨_, _, 1, _, _, rD, by simp [v.Γ_K m.mem h'.mem (dT.mono_left m.sites)], by simp⟩
  have tB : N.Tracks T (v.Γ T B) RB := ⟨_, _, 1, _, _, rB, by simp, by simp⟩
  have tZ : N.Tracks T (Z X) fun i => Z (Y · i) := by
    rw [eZ]
    induction Finset.range n using Finset.cons_induction with
    | empty => simpa only [Finset.inf_empty] using m.const (ι := Unit) (Class.top _) (Class.top _)
    | cons j t _ ih =>
      simpa only [Finset.inf_cons] using (m.sup_inf (m.sup_inf (tX (ψ j)) (m.const (v.const_val (ry j) b.1) ((v.val _).on b.1 rB.off))).1 ih).2
  filter_upwards [tracks_congruent m tX (fun ψ => m.const (h'.mem.2 ψ) (On.compl (T'.on_K _) dT)) tD c, (m.exc tZ tB).eventually_lt_const (u := δ) model,
    rB.share.eventually_le_const p] with i c model share
  obtain ⟨T, h, d, near⟩ := exists_frame_near full h' (fun ψ => (mem ψ i).1) (rD.const i) η0 c (N.countable.union cU) cR (fun ψ => (mem ψ i).2)
    (Set.disjoint_union_left.2 ⟨dT, dU.1⟩) (Set.disjoint_union_right.2 ⟨dR, dU.2.symm⟩)
  refine ⟨T, h, d, _, rB.const i, ?_, by simpa using share⟩
  have h₁ : exc (v.Γ T B) (Z fun ψ => T.K (ψ.about v.base)) ≤ δ := by rw [eZ]; exact cloud T h (On.compl oB d.symm)
  have h₂ : dist (Z fun ψ => T.K (ψ.about v.base)) (Z (Y · i)) ≤ (Finset.range n).card • (200 * η) := by
    rw [eZ]
    exact (dist_finsetInf ..).trans (Finset.sum_le_card_nsmul _ _ _ fun j l => (dist_sup_sup ..).trans (by simpa using near _ (Finset.mem_image_of_mem ψ l)))
  rw [Finset.card_range, nsmul_eq_mul] at h₂
  linarith [(excess_le_dist₂ ..).trans h₂, excess_triangle₄ (v.Γ T B) (Z fun ψ => T.K (ψ.about v.base)) (Z (Y · i)), excess_triangle₄ (v.Γ T B) (Z (Y · i)) (RB i)]

end Grand.Base
