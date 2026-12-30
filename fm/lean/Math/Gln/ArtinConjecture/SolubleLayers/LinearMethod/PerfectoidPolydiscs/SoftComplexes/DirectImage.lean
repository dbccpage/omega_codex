import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.CompactSupportSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichSpectrum
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.SoftComplexes
set_option linter.unusedSectionVars false
variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup A] {𝒞 : Cx X A} {Z U V K : Set X} {k : ℤ} {a b : A} {g : X → Y} {y : Y}

variable (𝒞 Z k) in
def chains : AddSubgroup A := .ofSub {a | 𝒞.Chain Z k a} ⟨0, zero_mem _, fun _ _ => zero_mem _, ∅, by simp [Cx.NullOn]⟩
  fun _ ⟨d, r, _, s, c, n⟩ _ ⟨d', r', _, s', c', n'⟩ => ⟨add_mem d (neg_mem d'), fun x h => add_mem (r x h) (neg_mem (r' x h)), _, union_subset s s', c.union c',
    fun x h => add_mem (n x ⟨h.1, h.2 ∘ .inl⟩) (neg_mem (n' x ⟨h.1, h.2 ∘ .inr⟩))⟩

theorem chain_zero : 𝒞.Chain Z k 0 := (chains 𝒞 Z k).zero_mem
theorem chain_add (h : 𝒞.Chain Z k a) (h' : 𝒞.Chain Z k b) : 𝒞.Chain Z k (a + b) := (chains 𝒞 Z k).add_mem h h'
theorem chain_sub (h : 𝒞.Chain Z k a) (h' : 𝒞.Chain Z k b) : 𝒞.Chain Z k (a - b) := (chains 𝒞 Z k).sub_mem h h'
theorem chain_neg (h : 𝒞.Chain Z k a) : 𝒞.Chain Z k (-a) := (chains 𝒞 Z k).neg_mem h

theorem chain_res (h : 𝒞.Chain Z k a) (hV : ClosedIn V Z) : 𝒞.Chain V k a := by
  obtain ⟨F, hF, rfl⟩ := hV
  obtain ⟨d, r, K, s, c, n⟩ := h
  exact ⟨d, fun x h => r x h.1, _, inter_subset_inter_left _ s, c.inter_right hF, fun x h => n x ⟨h.1.1, fun k => h.2 ⟨k, h.1.2⟩⟩⟩

theorem exact_congr (h : 𝒞.Exact Z k a) (d : b ∈ 𝒞.deg k) (e : 𝒞.NullOn Z (a - b)) : 𝒞.Exact Z k b :=
  ⟨d, h.prim.imp fun _ h => ⟨h.1, fun x m => meq (sub_mem (h.2 x m) (e x m))⟩⟩

theorem null_fibres : (∀ y, 𝒞.NullOn (Z ∩ g ⁻¹' {y}) a) ↔ 𝒞.NullOn Z a := ⟨fun h x m => h _ x ⟨m, rfl⟩, fun h _ x m => h x m.1⟩

theorem fibre [T1Space Y] (hg : Continuous g) (y) : ClosedIn (Z ∩ g ⁻¹' {y}) Z := ⟨_, isClosed_singleton.preimage hg, rfl⟩

variable (h𝒞 : 𝒞.IsSoft)
include h𝒞

theorem supp (h : 𝒞.Chain Z k a) : IsCompact {x ∈ Z | a ∉ 𝒞.null x} := by
  obtain ⟨d, -, K, s, c, n⟩ := h
  convert c.diff (h𝒞.isOpen_null k a d) using 1
  exact Subset.antisymm (fun x h => ⟨of_not_not fun k => h.2 (n x ⟨h.1, k⟩), h.2⟩) fun x h => ⟨s h.1, h.2⟩

theorem chain_d (h : 𝒞.Chain Z k a) : 𝒞.Chain Z (k + 1) (𝒞.d a) :=
  ⟨h𝒞.d_deg _ _ h.deg, fun x m => h𝒞.d_reg _ _ (h.reg x m), h.supp.imp fun _ h => ⟨h.1, h.2.1, fun x m => h𝒞.d_null _ _ (h.2.2 x m)⟩⟩

theorem closed_d (h : 𝒞.Chain Z (k - 1) a) : 𝒞.Closed Z k (𝒞.d a) := ⟨by simpa using chain_d h𝒞 h, by simp [h𝒞.d_d, Cx.NullOn]⟩

theorem chain_extend (hU : U ⊆ Z) (h : 𝒞.Chain U k a) (h0 : 𝒞.NullOn (Z \ U) a) : 𝒞.Chain Z k a :=
  ⟨h.deg, fun x m => (em _).elim (h.reg x) fun n => h𝒞.le x (h0 x ⟨m, n⟩),
    h.supp.imp fun _ h => ⟨h.1.trans hU, h.2.1, fun x m => (em _).elim (h.2.2 x ⟨·, m.2⟩) (h0 x ⟨m.1, ·⟩)⟩⟩

theorem cut_in {x} (a) (h : U ∈ 𝓝 x) : a - 𝒞.cut U a ∈ 𝒞.null x :=
  meq (h𝒞.cut_out Uᶜ x a (by simpa [mem_interior_iff_mem_nhds])) (eq_sub_of_add_eq' (h𝒞.cut_compl U a))

theorem chain_cut (h : 𝒞.Chain Z k a) : 𝒞.Chain Z k (𝒞.cut U a) :=
  ⟨h𝒞.cut_deg _ _ _ h.deg, fun x m => h𝒞.cut_reg _ _ _ (h.reg x m), h.supp.imp fun _ h => ⟨h.1, h.2.1, fun x m => h𝒞.cut_null _ _ _ (h.2.2 x m)⟩⟩

variable (Z) in
def image (hg : Continuous g) : Fine Y A where
  d := 𝒞.d
  C := chains 𝒞 Z
  N y := .ofSub {a | 𝒞.NullOn (Z ∩ g ⁻¹' {y}) a} ⟨0, fun _ _ => zero_mem _⟩ fun _ a _ b x m => add_mem (a x m) (neg_mem (b x m))
  cut S := 𝒞.cut (g ⁻¹' S)
  d_mem := chain_d h𝒞
  d_d _ _ _ := by simp [h𝒞.d_d]
  d_null _ n x m := h𝒞.d_null _ _ (n x m)
  supp h := by convert (supp h𝒞 h).image hg using 1; ext; simp [AddSubgroup.ofSub, Cx.NullOn]; grind
  cut_mem := chain_cut h𝒞
  cut_null n x m := h𝒞.cut_null _ _ _ (n x m)
  cut_out := by rintro S _ a n x ⟨-, rfl⟩; exact h𝒞.cut_out _ _ _ fun m => n (hg.closure_preimage_subset _ m)
  cut_in := by rintro S _ a n x ⟨-, rfl⟩; exact cut_in h𝒞 a (hg.continuousAt n)

variable (hg : Continuous g)
theorem from_zero : (image Z h𝒞 hg).From 0 := fun j l _ h => (h𝒞.deg_neg j l).le h.deg

theorem of_ex (d : a ∈ 𝒞.deg k) (h : (image Z h𝒞 hg).IsGlobalBoundary k a) : 𝒞.Exact Z k a := ⟨d, h.imp fun _ h => ⟨h.1, null_fibres.1 h.2⟩⟩

variable [T3Space X] [T3Space Y]

theorem null_of_iInter {ι : Type} [Nonempty ι] {V : ι → Set X} (hV : ∀ i, ClosedIn (V i) Z) (hd : Directed (· ⊇ ·) V)
    (h : 𝒞.Chain Z k a) (z : 𝒞.NullOn (⋂ i, V i) a) : ∃ i, 𝒞.NullOn (V i) a := by
  have c := supp h𝒞 h
  refine (c.elim_directed_family_closed (fun i => {x ∈ Z | a ∉ 𝒞.null x} ∩ V i) (fun i => ?_)
    (Set.disjoint_iff_inter_eq_empty.2 <| eq_empty_of_forall_notMem fun x m => m.1.2 (z x (iInter_mono (fun _ => inter_subset_right) m.2)))
    (hd.mono_comp _ fun _ _ => inter_subset_inter_right _)).imp fun i e x m => ?_ <;> obtain ⟨F, hF, eq⟩ := hV i
  · convert c.isClosed.inter hF using 1; grind
  · exact of_not_not fun n => e.inter_eq.subset ⟨⟨(eq.le m).1, n⟩, ⟨(eq.le m).1, n⟩, m⟩

theorem exists_cut (h : 𝒞.Chain V k a) (o : IsOpen U) (s : {x ∈ V | a ∉ 𝒞.null x} ⊆ U) :
    ∃ b, 𝒞.Chain V k b ∧ 𝒞.NullOn V (a - b) ∧ 𝒞.NullOn Uᶜ b ∧ ∀ x, b ∈ 𝒞.reg x := by
  obtain ⟨S, o, s, t⟩ := (supp h𝒞 h).exists_isOpen_closure_subset ((o.inter (h𝒞.isOpen_reg k a h.deg)).mem_nhdsSet.2 fun x m => ⟨s m, h.reg x m.1⟩)
  exact ⟨𝒞.cut S a, chain_cut h𝒞 h, fun x m => (em _).elim (fun n => sub_mem n (h𝒞.cut_null _ _ _ n)) fun n => cut_in h𝒞 _ (o.mem_nhds (s ⟨m, n⟩)),
    fun x n => h𝒞.cut_out _ _ _ fun m => n (t m).1, fun x => (em _).elim (fun m => h𝒞.cut_reg _ _ _ (t m).2) fun n => h𝒞.le _ (h𝒞.cut_out _ _ _ n)⟩

variable {h𝒞 hg} in
theorem of_cyc (h : (image Z h𝒞 hg).Cyc y k a) : 𝒞.Closed (Z ∩ g ⁻¹' {y}) k a := ⟨chain_res h.1 (fibre hg y), h.2⟩

variable (hZ : IsSpace Z)
include hZ
theorem lift (hV : V ⊆ Z) (h : 𝒞.Chain V k a) : ∃ b, 𝒞.Chain Z k b ∧ 𝒞.NullOn V (a - b) := by
  choose! K s c n using hZ
  choose! U o m u using fun x h => mem_nhdsWithin.1 (n x h)
  obtain ⟨t, z, cov⟩ := (supp h𝒞 h).elim_nhds_subcover U fun x h => (o x (hV h.1)).mem_nhds (m x (hV h.1))
  replace z x h := hV (z x h).1
  obtain ⟨b, hb, e, n, r⟩ := exists_cut h𝒞 h (isOpen_biUnion fun x h => o x (z x h)) cov
  refine ⟨b, ⟨hb.deg, fun x _ => r x, _, iUnion₂_subset fun x h => s x (z x h), t.isCompact_biUnion fun x h => c x (z x h), fun x h => n x fun k => h.2 ?_⟩, e⟩
  obtain ⟨i, hi, k⟩ := mem_iUnion₂.1 k
  exact mem_iUnion₂.2 ⟨i, hi, u i (z i hi) ⟨k, h.1⟩⟩

theorem bd_iff (h : 𝒞.Chain Z k a) : (image Z h𝒞 hg).Bd y k a ↔ 𝒞.Exact (Z ∩ g ⁻¹' {y}) k a :=
  ⟨fun ⟨b, c, e⟩ => ⟨h.deg, b, chain_res c (fibre hg y), e⟩, fun ⟨_, _, c, e⟩ => (lift h𝒞 hZ inter_subset_left c).imp fun b h =>
    ⟨h.1, fun x m => meq (b := a - 𝒞.d b) (add_mem (e x m) (h𝒞.d_null _ _ (h.2 x m)))⟩⟩

theorem van (h : ∀ y, 𝒞.Vanishes (Z ∩ g ⁻¹' {y}) k) : (image Z h𝒞 hg).Van k := fun y _ c => (bd_iff h𝒞 hg hZ c.1).2 (h y _ (of_cyc c))

theorem bd_shift {n} (h : 𝒞.Chain Z (k + n) a) : ((image Z h𝒞 hg).shift n).Bd y k a ↔ 𝒞.Exact (Z ∩ g ⁻¹' {y}) (k + n) a := by
  simp only [← bd_iff h𝒞 hg hZ h, Fine.Bd, Fine.shift, sub_add_eq_add_sub]

end ArtinSoluble.L.BerkovichSpaces.SoftComplexes
