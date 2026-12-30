import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.SoftComplexes
set_option linter.unusedSectionVars false
variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {𝒞 : Cx X A} {Z U V : Set X} {k : ℤ} {a b : A}

theorem open_diff (h : ClosedIn V Z) : OpenIn (Z \ V) Z := let ⟨_, c, e⟩ := h; ⟨_, c.isOpen_compl, by grind⟩
theorem subset_of (h : ClosedIn V Z) : V ⊆ Z := fun _ m => (h.choose_spec.2.le m).1

variable [T3Space X] (h𝒞 : 𝒞.IsSoft) (hZ : IsSpace Z)
include h𝒞
theorem closed_diff (hV : ClosedIn V Z) (h : 𝒞.Closed Z k a) (z : 𝒞.NullOn V a) : 𝒞.Closed (Z \ V) k a :=
  ⟨h𝒞.chain_open (open_diff hV) h.1 fun x m => z x (by grind), fun x m => h.2 x m.1⟩

include hZ
theorem exists_prim (hV : V ⊆ Z) (h : 𝒞.Exact V k a) : ∃ b, 𝒞.Chain Z (k - 1) b ∧ 𝒞.NullOn V (a - 𝒞.d b) :=
  let ⟨_, _, c, e⟩ := h; (lift h𝒞 hZ hV c).imp fun _ h => ⟨h.1, fun x m => meq (add_mem (e x m) (h𝒞.d_null _ _ (h.2 x m)))⟩

theorem exists_open (hV : ClosedIn V Z) (h : 𝒞.Closed Z k a) (e : 𝒞.Exact V k a) : ∃ b, 𝒞.Closed (Z \ V) k b ∧ 𝒞.NullOn V b ∧ 𝒞.Exact Z k (a - b) := by
  obtain ⟨b, c, z⟩ := exists_prim h𝒞 hZ (subset_of hV) e
  exact ⟨_, closed_diff h𝒞 hV (h.sub (closed_d h𝒞 c)) z, z, meq (closed_d h𝒞 c).deg, b, c, by simp [Cx.NullOn]⟩

theorem exact_of_closed (hV : ClosedIn V Z) (v : 𝒞.Vanishes (Z \ V) k) (h : 𝒞.Closed Z k a) (e : 𝒞.Exact V k a) : 𝒞.Exact Z k a := by
  obtain ⟨b, c, z, e⟩ := exists_open h𝒞 hZ hV h e
  simpa using e.add (h𝒞.exact_extend (open_diff hV) (v b c) fun x m => z x (by grind))

theorem exact_diff (hV : ClosedIn V Z) (v : 𝒞.Vanishes V (k - 1)) (h : 𝒞.Exact Z k a) (z : 𝒞.NullOn V a) : 𝒞.Exact (Z \ V) k a := by
  obtain ⟨d, b, c, e⟩ := h
  obtain ⟨f, hf, z⟩ := exists_prim h𝒞 hZ (subset_of hV) (v b ⟨chain_res c hV, fun x m => meq (sub_mem (z x m) (e x (subset_of hV m)))⟩)
  exact ⟨d, _, h𝒞.chain_open (open_diff hV) (chain_sub c (closed_d h𝒞 hf).1) fun x m => z x (by grind), fun x m => by simpa [h𝒞.d_d] using e x m.1⟩

theorem exists_closed (hV : ClosedIn V Z) (v : 𝒞.Vanishes (Z \ V) (k + 1)) (h : 𝒞.Closed V k a) : ∃ b, 𝒞.Closed Z k b ∧ 𝒞.NullOn V (a - b) := by
  obtain ⟨b, c, e⟩ := h𝒞.exists_lift hZ hV h.1
  have z : 𝒞.NullOn V (𝒞.d b) := fun x m => meq (sub_mem (h.2 x m) (h𝒞.d_null _ _ (e x m)))
  obtain ⟨-, f, hf, e1⟩ := v _ (closed_diff h𝒞 hV (closed_d h𝒞 (by simpa)) z)
  obtain ⟨g, hg, e2, e3⟩ := h𝒞.exists_extend (open_diff hV) hf
  have e4 : 𝒞.NullOn V g := fun x m => e3 x ⟨subset_of hV m, (·.2 m)⟩
  refine ⟨b - g, ⟨chain_sub c (chain_extend h𝒞 sdiff_le (by simpa using hg) e3), fun x m => ?_⟩, fun x m => meq (add_mem (e x m) (e4 x m))⟩
  by_cases n : x ∈ V
  exacts [meq (sub_mem (z x n) (h𝒞.d_null _ _ (e4 x n))), meq (add_mem (e1 x ⟨m, n⟩) (h𝒞.d_null _ _ (e2 x ⟨m, n⟩)))]

theorem closed_of_iInter {ι : Type} [Nonempty ι] {V : ι → Set X} (hV : ∀ i, ClosedIn (V i) Z) (hd : Directed (· ⊇ ·) V)
    (h : 𝒞.Closed (⋂ i, V i) k a) : ∃ i b, 𝒞.Closed (V i) k b ∧ 𝒞.NullOn (⋂ i, V i) (a - b) := by
  obtain ⟨b, c, e⟩ := lift h𝒞 hZ (iInter_subset_of_subset (Classical.arbitrary ι) (subset_of (hV _))) h.1
  exact (null_of_iInter h𝒞 hV hd (chain_d h𝒞 c) fun x m => meq (sub_mem (h.2 x m) (h𝒞.d_null _ _ (e x m)))).imp fun i z => ⟨b, ⟨chain_res c (hV i), z⟩, e⟩

theorem glue (hU : ClosedIn U Z) (hV : ClosedIn V Z) (ha : 𝒞.Chain U k a) (hb : 𝒞.Chain V k b) (z : 𝒞.NullOn (U ∩ V) (a - b)) :
    ∃ c, 𝒞.Chain Z k c ∧ 𝒞.NullOn U (a - c) ∧ 𝒞.NullOn V (b - c) := by
  obtain ⟨a', ha', ea⟩ := h𝒞.exists_lift hZ hU ha
  obtain ⟨b', hb', eb⟩ := h𝒞.exists_lift hZ hV hb
  obtain ⟨U, hU, rfl⟩ := hU
  obtain ⟨V, hV, rfl⟩ := hV
  obtain ⟨c, hc, u, v⟩ := Fine.glue₂ (P := image Z h𝒞 continuous_id) (k := k) hU hV ha' hb' <| by
    rintro _ u v x ⟨m, rfl⟩; exact meq (sub_mem (add_mem (z x ⟨⟨m, u⟩, m, v⟩) (eb x ⟨m, v⟩)) (ea x ⟨m, u⟩))
  exact ⟨c, hc, fun x m => meq (add_mem (ea x m) (u x m.2 x ⟨m.1, rfl⟩)), fun x m => meq (add_mem (eb x m) (v x m.2 x ⟨m.1, rfl⟩))⟩

theorem exact_union (hU : ClosedIn U Z) (hV : ClosedIn V Z) (s : Z ⊆ U ∪ V) (v : 𝒞.Vanishes (U ∩ V) (k - 1)) (h : 𝒞.Exact U k a) (h' : 𝒞.Exact V k a) : 𝒞.Exact Z k a := by
  obtain ⟨b, hb, e⟩ := exists_prim h𝒞 hZ (subset_of hU) h
  obtain ⟨b', hb', e'⟩ := exists_prim h𝒞 hZ (subset_of hV) h'
  have i : ClosedIn (U ∩ V) Z := let ⟨_, c, e⟩ := hU; let ⟨_, c', e'⟩ := hV; ⟨_, c.inter c', by rw [e, e', ← inter_inter_distrib_left]⟩
  obtain ⟨f, hf, z⟩ := exists_prim h𝒞 hZ (subset_of i) (v _ ⟨chain_res (chain_sub hb hb') i, fun x m => meq (sub_mem (e' x m.2) (e x m.1))⟩)
  obtain ⟨c, hc, u, v⟩ := glue h𝒞 hZ hU hV (chain_res hb hU) (chain_res (chain_add hb' (closed_d h𝒞 hf).1) hV) (by rwa [← sub_sub])
  exact ⟨h.deg, c, hc, fun x m => (s m).elim (fun m => meq (add_mem (e x m) (h𝒞.d_null _ _ (u x m))))
    fun m => meq (add_mem (e' x m) (h𝒞.d_null _ _ (v x m))) (by simp [h𝒞.d_d])⟩

end ArtinSoluble.L.BerkovichSpaces.SoftComplexes
