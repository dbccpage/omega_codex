import Mathlib
namespace ArtinSoluble
variable {G : Type*} [Group G] [TopologicalSpace G] (p : ℕ)

structure IsGalPExt (H U : Subgroup G) : Prop where
  isOpen : IsOpen (U : Set G)
  le : U ≤ H
  conj_mem : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U
  pow_mem : ∃ n : ℕ, ∀ h ∈ H, h ^ p ^ n ∈ U

def proPKer (H : Subgroup G) : Subgroup G := ⨅ (U : Subgroup G) (_ : IsGalPExt p H U), U

variable {p} {H U U' : Subgroup G}

theorem mem_proPKer {g : G} : g ∈ proPKer p H ↔ ∀ U, IsGalPExt p H U → g ∈ U := by
  simp [proPKer, Subgroup.mem_iInf]

theorem IsGalPExt.refl (h : IsOpen (H : Set G)) : IsGalPExt p H H :=
  ⟨h, le_rfl, fun _ a _ b => mul_mem (mul_mem a b) (inv_mem a), 0, by simp⟩

theorem IsGalPExt.inf (h : IsGalPExt p H U) (h' : IsGalPExt p H U') : IsGalPExt p H (U ⊓ U') := by
  obtain ⟨n, hn⟩ := h.pow_mem
  obtain ⟨m, hm⟩ := h'.pow_mem
  refine ⟨h.isOpen.inter h'.isOpen, inf_le_left.trans h.le,
    fun a ha u hu => ⟨h.conj_mem a ha u hu.1, h'.conj_mem a ha u hu.2⟩, n + m, fun a ha => ⟨?_, ?_⟩⟩
  · rw [pow_add, pow_mul]; exact U.pow_mem (hn a ha) _
  · rw [pow_add, pow_mul']; exact U'.pow_mem (hm a ha) _

theorem IsGalPExt.proPKer_le (h : IsGalPExt p H U) : proPKer p H ≤ U :=
  fun _ hg => mem_proPKer.1 hg U h

theorem proPKer_le (h : IsOpen (H : Set G)) : proPKer p H ≤ H := (IsGalPExt.refl h).proPKer_le

variable [IsTopologicalGroup G]

theorem isClosed_proPKer : IsClosed (proPKer p H : Set G) := by
  simp only [proPKer, Subgroup.coe_iInf]
  exact isClosed_iInter fun U => isClosed_iInter fun h => U.isClosed_of_isOpen h.isOpen

theorem conj_mem_proPKer {g : G} (hg : ∀ h, g * h * g⁻¹ ∈ H ↔ h ∈ H) {x : G}
    (hx : x ∈ proPKer p H) : g * x * g⁻¹ ∈ proPKer p H := by
  rw [mem_proPKer] at hx ⊢
  intro U hU
  obtain ⟨n, hn⟩ := hU.pow_mem
  refine hx (U.comap (MulAut.conj g).toMonoidHom) ⟨?_, fun u hu => (hg u).1 (hU.le hu), ?_, n, ?_⟩
  · exact hU.isOpen.preimage (f := fun x => g * x * g⁻¹) (by fun_prop)
  · intro h hh u hu
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hU.conj_mem _ ((hg h).2 hh) _ hu
  · intro h hh
    rw [Subgroup.mem_comap, map_pow]
    exact hn _ ((hg h).2 hh)

theorem exists_isGalPExt_subset [CompactSpace G] (hH : IsOpen (H : Set G)) {O : Set G}
    (hO : IsOpen O) (h : (proPKer p H : Set G) ⊆ O) : ∃ U, IsGalPExt p H U ∧ (U : Set G) ⊆ O := by
  have : Nonempty {U // IsGalPExt p H U} := ⟨⟨H, .refl hH⟩⟩
  obtain ⟨U, hU⟩ := exists_subset_nhds_of_compactSpace (U := O)
    (V := fun U : {U // IsGalPExt p H U} => (U.1 : Set G))
    (fun a b => ⟨⟨_, a.2.inf b.2⟩, fun _ h => h.1, fun _ h => h.2⟩)
    (fun U => U.1.isClosed_of_isOpen U.2.isOpen)
    (mem_nhdsSet_iff_forall.2 fun x hx => hO.mem_nhds (h (mem_proPKer.2 fun U hU => Set.mem_iInter.1 hx ⟨U, hU⟩)))
  exact ⟨U.1, U.2, hU⟩

theorem isGalPExt_of_proPKer_le [CompactSpace G] (hU : IsOpen (U : Set G)) (hle : U ≤ H)
    (hn : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) (h : proPKer p H ≤ U) : IsGalPExt p H U := by
  obtain ⟨U', h1, h2⟩ := exists_isGalPExt_subset (p := p) (Subgroup.isOpen_mono hle hU) hU h
  obtain ⟨n, h3⟩ := h1.pow_mem
  exact ⟨hU, hle, hn, n, fun a ha => h2 (h3 a ha)⟩

omit [IsTopologicalGroup G] in
theorem IsGalPExt.normal (h : IsGalPExt p H U) : (U.subgroupOf H).Normal :=
  ⟨fun u hu g => h.conj_mem g g.2 u hu⟩

omit [IsTopologicalGroup G] in
theorem IsGalPExt.isPGroup (h : IsGalPExt p H U) [(U.subgroupOf H).Normal] :
    IsPGroup p (H ⧸ U.subgroupOf H) := by
  obtain ⟨n, hn⟩ := h.pow_mem
  intro x
  induction x using QuotientGroup.induction_on with | H x =>
  exact ⟨n, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hn x x.2⟩

end ArtinSoluble
