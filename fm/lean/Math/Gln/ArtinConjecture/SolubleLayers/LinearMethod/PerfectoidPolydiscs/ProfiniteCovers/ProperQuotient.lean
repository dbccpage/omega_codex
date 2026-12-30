import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.InvariantPrimitives
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.Tr
open SoftComplexes (meq)
open SubquotientSheaf
variable {X Y W W₀ Γ : Type} [AddCommGroup W] [AddCommGroup W₀] [TopologicalSpace X] [TopologicalSpace Y] [T3Space X] [T3Space Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MulAction Γ X] [ProperSMul Γ X]
  [DistribMulAction Γ W] {F F' : SubquotientSheaf X W} {F₀ : SubquotientSheaf Y W₀} {f : C(X, Y)} {j : W₀ →+ W} {G : Subgroup Γ} {a b t : AlexanderSpanierCochain X W} {k : ℤ} {x : X}

theorem tubes (fib : ∀ x y, f x = f y ↔ ∃ γ : Γ, γ • x = y) (ho : IsOpen (G : Set Γ)) (hc : IsCompact (G : Set Γ)) : Tubes G f := by
  intro x O o le
  have op : IsOpen {γ : Γ | ∃ σ ∈ G, σ • x = γ • x} := isOpen_iff_eventually.2 fun γ ⟨σ, m, e⟩ =>
    ((ho.preimage (continuous_mul_const γ⁻¹)).eventually_mem (by simp)).mono fun τ k => ⟨_, G.mul_mem k m, by simp [mul_smul, e]⟩
  have cl := ((ProperSMul.isProperMap_smul_pair (G := Γ) (X := X)).isClosedMap _ (op.isClosed_compl.prod isClosed_univ)).preimage (Continuous.prodMk_left x)
  obtain ⟨K, cK, a, b⟩ := exists_compact_between (hc.image (f := (· • x)) (by fun_prop)) (o.sdiff cl) (by
    rintro _ ⟨σ, m, rfl⟩
    refine ⟨le ⟨σ, m⟩, fun ⟨⟨γ, y⟩, n, e⟩ => ?_⟩
    obtain ⟨e', rfl⟩ := Prod.mk.inj e
    exact n.1 ⟨σ, m, e'.symm⟩)
  have oU : IsOpen {z | ∀ σ ∈ G, σ • z ∈ interior K} := isOpen_iff_eventually.2 fun z h =>
    hc.eventually_forall_of_forall_eventually (P := fun z σ => σ • z ∈ interior K) fun σ m =>
      (isOpen_interior.preimage (continuous_snd.smul continuous_fst)).mem_nhds (h σ m)
  obtain ⟨V, n, cV, dj⟩ := exists_mem_nhds_isClosed_subset (((cK.diff oU).image f.continuous).isClosed.compl_mem_nhds (x := f x) (by
    rintro ⟨z, ⟨m, n⟩, e⟩
    obtain ⟨γ, rfl⟩ := (fib _ _).1 e.symm
    exact (b m).2 ⟨(γ, x), ⟨fun ⟨σ, m, e⟩ => n fun τ k => a ⟨_, G.mul_mem k m, (mul_smul ..).trans (congrArg _ e)⟩, trivial⟩, rfl⟩))
  have key (z) (m : z ∈ K ∩ f ⁻¹' V) : ∀ σ ∈ G, σ • z ∈ interior K := by_contra fun n => dj m.2 ⟨z, ⟨m.1, n⟩, rfl⟩
  have st (σ : G) (z) (m : z ∈ K ∩ f ⁻¹' V) : σ • z ∈ K ∩ f ⁻¹' V :=
    ⟨interior_subset (key z m σ σ.2), mem_of_eq_of_mem (s := V) ((fib z _).2 ⟨σ, rfl⟩).symm m.2⟩
  have cS := cK.inter_right (cV.preimage f.continuous)
  refine ⟨K ∩ f ⁻¹' V, inter_mem (mem_interior_iff_mem_nhds.1 (a ⟨1, G.one_mem, one_smul ..⟩)) (f.continuousAt x n), cS, fun _ m => (b m.1).1,
    fun z => ?_, fun σ z => ⟨fun m => inv_smul_smul σ z ▸ st σ⁻¹ _ m, st σ z⟩⟩
  by_cases m : z ∈ K ∩ f ⁻¹' V
  · exact ⟨V, (isOpen_interior.eventually_mem (one_smul Γ z ▸ key z m 1 G.one_mem)).mono fun _ h => and_iff_right (interior_subset h)⟩
  · exact ⟨∅, (cS.isClosed.isOpen_compl.eventually_mem m).mono fun _ h => iff_false_intro h⟩

theorem light [TotallyDisconnectedSpace Γ] (fib : ∀ x y, f x = f y ↔ ∃ γ : Γ, γ • x = y) (ho : IsOpen (G : Set Γ)) [CompactSpace G] (x U)
    (h : U ∈ 𝓝 x) : ∃ S ∈ 𝓝 x, closure S ⊆ U ∧ Flat f S := by
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((isOpen_interior (s := U)).preimage (f := fun σ : G => σ.1 • x)
    (by fun_prop)) (by simpa [mem_interior_iff_mem_nhds])
  obtain ⟨S, n, c, s, g⟩ := tubes (G := N.toSubgroup.map G.subtype) fib (ho.isOpenMap_subtype_val _ N.isOpen)
    (N.isClosed.isCompact.image continuous_subtype_val) x (interior U) isOpen_interior (by rintro ⟨_, σ, m, rfl⟩; exact le m)
  exact ⟨S, n, c.isClosed.closure_subset.trans (s.trans interior_subset), g.1⟩

variable (F G) in
def sums (x : X) : AddSubgroup (AlexanderSpanierCochain X W × AlexanderSpanierCochain X W) := .ofSub {a | ∀ᶠ s : Finset (Γ ⧸ G) in atTop, ∑ q ∈ s, act q.out a.1 - a.2 ∈ F.N x}
  ⟨0, by simp⟩ fun _ h _ k => (h.out.and k.out).mono fun _ h => meq (sub_mem h.1 h.2) (by simp [Finset.sum_add_distrib]; abel)

theorem mem_sums : (a, t) ∈ sums F G x ↔ ∀ᶠ s : Finset (Γ ⧸ G) in atTop, ∑ q ∈ s, act q.out a - t ∈ F.N x := .rfl

theorem sums_iff (s : Finset (Γ ⧸ G)) (n : ∀ q ∉ s, act q.out a ∈ F.N x) : (a, t) ∈ sums F G x ↔ ∑ q ∈ s, act q.out a - t ∈ F.N x := by
  classical
  refine mem_sums.trans ((eventually_congr ((eventually_ge_atTop s).mono fun u le => ?_)).trans eventually_const)
  rw [← Finset.sum_sdiff le, add_sub_assoc]
  exact add_mem_cancel_left (sum_mem fun q m => n q (Finset.mem_sdiff.1 m).2)

theorem sums_null (n : ∀ γ : Γ, act γ a ∈ F.N x) : (a, t) ∈ sums F G x ↔ t ∈ F.N x := (sums_iff ∅ fun _ _ => n _).trans (by simp)

theorem sums_unique (m : (a, t) ∈ sums F G x) : (a, b) ∈ sums F G x ↔ t - b ∈ F.N x := by
  rw [← neg_mem_iff, ← add_mem_cancel_left m, ← sub_eq_add_neg]; exact sums_null (by simp)

theorem Acts.sums (h : Acts Γ F f) (inv : ∀ (σ : G) x, act σ.1 a - a ∈ F.N x) (m : (a, t) ∈ sums F G x) (γ : Γ) : (a, act γ t) ∈ sums F G (γ • x) := by
  classical
  rw [mem_sums] at m ⊢
  filter_upwards [(tendsto_finset_preimage_atTop_atTop (MulAction.injective (β := Γ ⧸ G) γ)).eventually m] with s m
  rw [← Finset.sum_preimage (γ • ·) s (MulAction.injective γ).injOn _ fun q _ n => (n (MulAction.surjective γ q)).elim]
  generalize s.preimage _ _ = s at m ⊢
  have (q : Γ ⧸ G) : (γ • q).out⁻¹ * (γ * q.out) ∈ G := QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out G γ q).symm)
  exact meq (sub_mem ((h.N γ).2 m) (sum_mem (t := s) fun q _ => h.N' (γ • q).out (inv ⟨_, this q⟩ _))) (by simp)

variable (Γ F F' F₀ f j) in
structure Base : Prop where
  isOpen : IsOpenMap f
  onto : Function.Surjective f
  fib : ∀ x y, f x = f y ↔ ∃ γ : Γ, γ • x = y
  acts : Acts Γ F f
  acts' : Acts Γ F' f
  fix : ∀ (γ : Γ) w, γ • j w = j w
  reg : ∀ x, ∀ w ∈ F₀.reg (f x), j w ∈ F.reg x
  le : ∀ x, F.null x ≤ F'.null x
  null : ∀ x, ∀ w ∈ F₀.reg (f x), j w ∈ F'.null x ↔ w ∈ F₀.null (f x)
  ax : ∀ x, ∀ w ∈ F.reg x, (∀ γ : Γ, γ • x = x → γ • w - w ∈ F.null x) → ∃ v ∈ F₀.reg (f x), w - j v ∈ F'.null x

namespace Base
variable (h : Base Γ F F' F₀ f j)
include h

theorem N_le (n : a ∈ F.N x) : a ∈ F'.N x := Eventually.mono n fun _ n => h.le x n

theorem N_iff {α} (r : α ∈ F₀.R (f x)) : pull f j α ∈ F'.N x ↔ α ∈ F₀.N (f x) :=
  ⟨fun n => ((loc_of_pull h.isOpen n).and r).mono fun _ k => (h.null x _ k.2).1 k.1,
    fun n => loc_pull (f.continuousAt x) n fun w n => (h.null x w (F₀.le _ n)).2 n⟩

theorem descend (m : t ∈ F.B f k x) (inv : ∀ γ : Γ, γ • x = x → t - act γ t ∈ F.N x) : ∃ α ∈ deg k, α ∈ F₀.R (f x) ∧ t - pull f j α ∈ F'.N x := by
  obtain ⟨β, ⟨⟨u, fin, m⟩, z⟩, r, n⟩ := mem_B.1 m
  have (w : W) : ∃ v ∈ F₀.reg (f x), (w = 0 → v = 0) ∧ ∀ᶠ s in nearbySimplices (f x), β s = w → w - j v ∈ F'.null x := by
    by_cases w0 : w = 0; exact ⟨0, by simp [w0]⟩
    by_cases fr : ∃ᶠ s in nearbySimplices (f x), β s = w
    swap; exact ⟨0, zero_mem _, fun _ => rfl, (not_frequently.1 fr).mono fun _ n e => (n e).elim⟩
    have (P : W → Prop) (k : ∀ᶠ s in nearbySimplices (f x), P (β s)) : P w := let ⟨_, e, k⟩ := (fr.and_eventually k).exists; e ▸ k
    refine (h.ax x w (this _ r) fun γ e => this (fun w => γ • w - w ∈ F.null x) (loc_of_pull (g := DistribSMul.toAddMonoidHom W γ - AddMonoidHom.id W) h.isOpen ?_)).imp
      fun v k => ⟨k.1, by simp [w0, k.2]⟩
    have := (h.acts.N γ).2 n
    rw [e] at this
    exact meq (sub_mem (sub_mem n this) (inv γ e)) (by ext; simp [h.acts.act_pull]; abel)
  choose v r v0 hv using this
  exact ⟨v ∘ β, ⟨⟨_, fin.image v, fun s => ⟨_, m s, rfl⟩⟩, fun s e => v0 _ (z s e)⟩, Eventually.of_forall fun _ => r _,
    meq (add_mem (h.N_le n) (loc_pull (a := fun s => β s - j (v (β s))) (g := .id W) (f.continuousAt x)
      ((fin.eventually_all.2 fun w _ => hv w).mono fun s k => k _ (m s) rfl) fun _ => id)) (by ext; simp)⟩

theorem exists_sum (ho : IsOpen (G : Set Γ)) (m : b ∈ F.M f k) (inv : ∀ (σ : G) x, act σ.1 b - b ∈ F.N x) :
    ∃ α ∈ F₀.C k, ∀ x, (b, pull f j α) ∈ sums F' G x := by
  let P y (α : AlexanderSpanierCochain Y W₀) := α ∈ F₀.R y ∧ ∀ x, f x = y → (b, pull f j α) ∈ sums F' G x
  have Pi x α : P (f x) α ↔ α ∈ F₀.R (f x) ∧ (b, pull f j α) ∈ sums F' G x := and_congr_right' ⟨(· x rfl), fun k y e => by
    obtain ⟨γ, rfl⟩ := (h.fib _ _).1 e.symm
    exact meq (h.acts'.sums (fun σ x => h.N_le (inv σ x)) k γ) (congrArg _ (by ext; simp [h.acts.act_pull, h.fix]))⟩
  have un y α β (k : P y α) : P y β ↔ α - β ∈ F₀.N y := by
    obtain ⟨x, rfl⟩ := h.onto y
    rw [Pi, sums_unique (k.2 x rfl), ← map_sub]
    exact (and_congr_right fun r => h.N_iff (sub_mem k.1 r)).trans (and_iff_right_of_imp fun n => meq (sub_mem k.1 (F₀.N_le n)))
  have sp := SoftComplexes.supp F.soft m.1
  obtain ⟨K, cK, le⟩ := exists_compact_superset (sp.image f.continuous)
  obtain ⟨α, dg, H⟩ := F₀.glue (k := k) (P := P) cK (fun y _ => un y) <| h.onto.forall.2 fun x _ => by
    obtain ⟨V, cV, nV⟩ := exists_compact_mem_nhds x
    have := QuotientGroup.discreteTopology ho
    obtain ⟨s, hs⟩ := ((ProperSMul.isCompact_setOf_inter_nonempty sp cV).image (QuotientGroup.continuous_mk (N := G))).finite_of_discrete.exists_finset
    have nl (z) (k : z ∈ V) (q) (n : q ∉ s) : act q.out b ∈ F.N z := h.acts.N' _ (by_contra fun c =>
      n ((hs q).2 ⟨q.out, ⟨z, ⟨_, ⟨trivial, c⟩, smul_inv_smul ..⟩, k⟩, q.out_eq'⟩))
    have t := (sums_iff s (nl x (mem_of_mem_nhds nV)) (t := ∑ q ∈ s, act q.out b)).2 (by simp)
    obtain ⟨α, dg, r, n⟩ := h.descend (sum_mem fun (q : Γ ⧸ G) _ => (h.acts.M q.out m).2 x)
      fun γ e => (sums_unique t).1 (by simpa only [e] using h.acts.sums inv t γ)
    refine ⟨α, dg, ?_⟩
    filter_upwards [F₀.ev_R dg r, h.isOpen.image_mem_nhds (inter_mem nV (F'.ev_N (sub_mem (sum_mem fun _ _ => deg_pull m.1.1) (deg_pull dg)) n))]
    rintro _ r ⟨z, k, rfl⟩
    exact (Pi z α).2 ⟨r, (sums_iff s fun q n => h.N_le (nl z k.1 q n)).2 k.2⟩
  have out {y} (n : y ∉ K) : cut K α ∈ F₀.N y := cut_out (by rwa [cK.isClosed.closure_eq])
  suffices ∀ y, P y (cut K α) from ⟨_, ⟨deg_cut dg, fun y _ => (this y).1, K, subset_univ _, cK, fun _ n => out n.2⟩, fun x => (this _).2 x rfl⟩
  intro y
  by_cases i : y ∈ interior K
  · exact (un y _ _ (H y (interior_subset i))).2 (cut_in _ (mem_interior_iff_mem_nhds.1 i))
  have z := fun β => un y 0 β ⟨zero_mem _, fun x e =>
    (sums_null fun γ => h.N_le <| h.acts.N' γ (by_contra fun c => i (le ⟨_, ⟨trivial, c⟩, (h.acts.inv _ _).trans e⟩))).2 (by simp)⟩
  simp only [zero_sub, neg_mem_iff] at z
  exact (z _).2 ((em (y ∈ K)).elim (fun m => loc_cut ((z _).1 (H y m))) out)

theorem exact [TotallyDisconnectedSpace Γ] (ho : IsOpen (G : Set Γ)) (hc : IsCompact (G : Set Γ)) {p k : ℕ} (pt : Parts G F p)
    (deep : ∀ j < (k : ℤ), F.cx.Vanishes univ j) {I : Type} [Fintype I] {U : I → Set X} (sh : ∀ i (γ : Γ), ∀ x ∈ U i, γ⁻¹ • x ∈ U i ↔ γ ∈ G)
    {z : I → AlexanderSpanierCochain X W} {φ : I → AlexanderSpanierCochain Y W₀} (dg : ∀ i, φ i ∈ deg k) (reg : ∀ i y, φ i ∈ F₀.R y) (φ0 : ∀ i, ∀ y ∉ f '' U i, φ i ∈ F₀.N y)
    (z1 : ∀ i, ∀ x ∈ U i, z i - pull f j (φ i) ∈ F.N x) (z0 : ∀ i, ∀ x ∉ U i, z i ∈ F.N x) (ex : F.cx.Exact univ k (∑ i, z i)) :
    F₀.cx.Exact univ k (p ^ k • ∑ i, φ i) := by
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.1 hc
  have A : Acts G F f := ⟨(h.acts.inv ·), (h.acts.reg ·), (h.acts.null ·), fun x w r =>
    ((continuous_subtype_val.prodMap continuous_id).tendsto ((1 : G), x)).eventually (h.acts.cont x w r)⟩
  have zγ i (γ : Γ) x (m : γ⁻¹ • x ∈ U i) : act γ (z i) - pull f j (φ i) ∈ F.N x := meq (h.acts.N' γ (z1 i _ m)) (by ext; simp [h.acts.act_pull, h.fix])
  obtain ⟨b, m, inv, e⟩ := A.primitive (tubes h.fib ho hc) pt (light h.fib ho) deep ex (fun x => sum_mem fun i _ =>
    if m : x ∈ U i then mem_B.2 ⟨pull id j (φ i), deg_pull (dg i), loc_pull tendsto_id (reg i _) (h.reg x), meq (z1 i x m) (by ext; simp)⟩
    else B_null (z0 i x m)) fun σ x => by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact sum_mem fun i _ => if m : x ∈ U i then meq (sub_mem (zγ i σ x ((sh i σ x m).2 σ.2)) (z1 i x m)) (sub_sub_sub_cancel_right ..)
        else sub_mem (h.acts.N' σ (z0 i _ fun k => m (by simpa using (sh i σ⁻¹ _ k).2 σ⁻¹.2))) (z0 i x m)
  obtain ⟨α, c, H⟩ := h.exists_sum ho m inv
  refine ⟨nsmul_mem (sum_mem fun i _ => dg i) _, α, c, h.onto.forall.2 fun x _ =>
    (h.N_iff (sub_mem (nsmul_mem (sum_mem fun i _ => reg i _) _) (loc_d (c.2 _ trivial)))).1 ?_⟩
  have s1 : (d b, pull f j (d α)) ∈ sums F' G x := (mem_sums.1 (H x)).mono fun s n => meq (loc_d n) (by simp [act, d_pull])
  have s2 i : (z i, pull f j (φ i)) ∈ sums F' G x := by
    by_cases m : f x ∈ f '' U i
    · obtain ⟨y, m, e⟩ := m
      obtain ⟨γ, rfl⟩ := (h.fib _ _).1 e
      have (q : Γ ⧸ G) : q.out⁻¹ • γ • y ∈ U i ↔ q ∈ ({↑γ} : Finset (Γ ⧸ G)) := by
        simpa [mul_smul, ← QuotientGroup.eq, eq_comm] using sh i (γ⁻¹ * q.out) y m
      rw [sums_iff {↑γ} fun q n => h.N_le (h.acts.N' _ (z0 i _ (mt (this q).1 n))), Finset.sum_singleton]
      exact h.N_le (zγ _ _ _ ((this _).2 (by simp)))
    · exact (sums_null fun γ => h.N_le (h.acts.N' γ (z0 i _ fun k => m ⟨_, k, h.acts.inv _ _⟩))).2 ((h.N_iff (reg i _)).2 (φ0 i _ m))
  refine (sums_null (G := G) fun γ => h.N_le (h.acts.N' γ (neg_mem (e _)))).1 (meq (sub_mem (nsmul_mem (sum_mem (t := .univ) fun i _ => s2 i) (p ^ k)) s1) ?_)
  simp [← prod_mk_sum]

end Base
end ArtinSoluble.L.BerkovichSpaces.Tr
