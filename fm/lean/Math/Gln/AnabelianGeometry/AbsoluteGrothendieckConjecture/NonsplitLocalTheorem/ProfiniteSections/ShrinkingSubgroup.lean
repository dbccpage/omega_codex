import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.CosetFibredSets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Clopen

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
open Set

variable {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_isClosedCosetFibred_ssubset {π : E →* G} {C : Set G} {s0 : C → E} (hπ : Continuous π) (hC : IsClosed C)
    (hs0 : Continuous s0) (hs0π : ∀ c : C, π (s0 c) = c) {Z : Set E} {N : Subgroup E}
    (h : IsClosedCosetFibred π C s0 Z N) (V : Subgroup E) (hV : IsOpen (V : Set E)) {n : E} (hn : n ∈ N)
    (hnV : n ∉ V) : ∃ Z' : Set E, ∃ N' : Subgroup E, IsClosedCosetFibred π C s0 Z' N' ∧ Z' ⊆ Z ∧ ¬ Z ⊆ Z' := by
  obtain ⟨hZ, hN, hNk, h0, hf, h1, h2⟩ := h
  have : Finite (E ⧸ V) := V.quotient_finite_of_isOpen hV
  have hk : ∀ m ∈ N, ∀ x : E, π (x * m) = π x := fun m hm x => by
    rw [map_mul, hNk hm, mul_one]
  have hcs : ∀ q : E ⧸ V, IsClopen {y : E | (y : E ⧸ V) = q} := by
    intro q
    obtain ⟨e0, rfl⟩ := QuotientGroup.mk_surjective q
    have he : {y : E | (y : E ⧸ V) = (e0 : E ⧸ V)} = (fun y => e0⁻¹ * y) ⁻¹' (V : Set E) := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe]
      rw [eq_comm, QuotientGroup.eq]
    rw [he]
    exact (show IsClopen (V : Set E) from ⟨V.isClosed_of_isOpen hV, hV⟩).preimage (continuous_const.mul continuous_id)
  let W : E ⧸ V → Set G := fun q => π '' (Z ∩ {y : E | (y : E ⧸ V) = q})
  have hW : ∀ q, IsClopen (W q) := by
    intro q
    refine ⟨((hZ.inter (hcs q).isClosed).isCompact.image hπ).isClosed, ?_⟩
    let O : Set E := ⋃ m ∈ (N : Set E), (fun y => y * m) ⁻¹' {y : E | (y : E ⧸ V) = q}
    have hO : IsOpen O := isOpen_biUnion fun m _ =>
      (hcs q).isOpen.preimage (continuous_id.mul continuous_const)
    have he : (W q)ᶜ = π '' (Z \ O) := by
      ext g
      constructor
      · intro hg
        obtain ⟨z, hz, hzg⟩ := hf g
        refine ⟨z, ⟨hz, fun hzO => hg ?_⟩, hzg⟩
        obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hzO
        exact ⟨z * m, ⟨h2 z hz m hm, hzm⟩, by rw [hk m hm, hzg]⟩
      · rintro ⟨y, ⟨hyZ, hyO⟩, rfl⟩ ⟨x, ⟨hxZ, hxq⟩, hxy⟩
        have hxy' := h1 x hxZ y hyZ hxy
        refine hyO (mem_iUnion₂.2 ⟨(x⁻¹ * y)⁻¹, N.inv_mem hxy', ?_⟩)
        show ((y * (x⁻¹ * y)⁻¹ : E) : E ⧸ V) = q
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
        exact hxq
    rw [← isClosed_compl_iff, he]
    exact ((hZ.sdiff hO).isCompact.image hπ).isClosed
  let K : E ⧸ V → Set G := fun q => Subtype.val '' {c : C | ((s0 c : E) : E ⧸ V) = q}
  obtain ⟨P, hPc, hPcov, hPd, hPW, hKP⟩ := exists_clopen_partition_refining W K hW
    (fun g => by
      obtain ⟨z, hz, hzg⟩ := hf g
      exact ⟨z, z, ⟨hz, rfl⟩, hzg⟩)
    (fun q => hC.isClosedEmbedding_subtypeVal.isClosedMap _ ((hcs q).isClosed.preimage hs0))
    (fun q => by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨s0 c, ⟨h0 c, hc⟩, hs0π c⟩)
    (fun i j x => by
      rintro ⟨c, hc, rfl⟩ ⟨c', hc', hcc⟩
      rw [Subtype.ext hcc] at hc'
      exact hc.symm.trans hc')
  have hZ'e : {y : E | π y ∈ P (y : E ⧸ V)} =
      ⋃ q, {y : E | (y : E ⧸ V) = q} ∩ π ⁻¹' P q := by
    ext y; simp
  refine ⟨Z ∩ {y : E | π y ∈ P (y : E ⧸ V)}, N ⊓ V, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, inter_subset_left, ?_⟩
  · rw [hZ'e]
    exact hZ.inter (isClosed_iUnion_of_finite fun q => (hcs q).isClosed.inter ((hPc q).preimage hπ))
  · rw [Subgroup.coe_inf]
    exact hN.inter (V.isClosed_of_isOpen hV)
  · exact inf_le_left.trans hNk
  · intro c
    refine ⟨h0 c, ?_⟩
    show π (s0 c) ∈ P _
    rw [hs0π c]
    exact hKP _ ⟨c, rfl, rfl⟩
  · intro g
    obtain ⟨q, hq⟩ := hPcov g
    obtain ⟨x, ⟨hxZ, hxq⟩, hxg⟩ := hPW q hq
    refine ⟨x, ⟨hxZ, ?_⟩, hxg⟩
    show π x ∈ P _
    rw [hxg, hxq]
    exact hq
  · rintro x ⟨hxZ, hxP⟩ y ⟨hyZ, hyP⟩ hxy
    refine Subgroup.mem_inf.2 ⟨h1 x hxZ y hyZ hxy, ?_⟩
    have hq := hPd _ _ _ hxP (show π x ∈ P (y : E ⧸ V) from hxy ▸ hyP)
    exact QuotientGroup.eq.1 hq
  · rintro x ⟨hxZ, hxP⟩ m hm
    obtain ⟨hmN, hmV⟩ := Subgroup.mem_inf.1 hm
    refine ⟨h2 x hxZ m hmN, ?_⟩
    have hq : ((x * m : E) : E ⧸ V) = (x : E ⧸ V) := by
      rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact hmV
    show π (x * m) ∈ P _
    rw [hq, hk m hmN]
    exact hxP
  · intro hsub
    obtain ⟨z, ⟨hzZ, hzP⟩, -⟩ := (show ∃ z ∈ Z ∩ {y : E | π y ∈ P (y : E ⧸ V)}, True from by
      obtain ⟨q, hq⟩ := hPcov 1
      obtain ⟨x, ⟨hxZ, hxq⟩, hxg⟩ := hPW q hq
      exact ⟨x, ⟨hxZ, by show π x ∈ P _; rw [hxg, hxq]; exact hq⟩, trivial⟩)
    obtain ⟨hznZ, hznP⟩ := hsub (h2 z hzZ n hn)
    have hq : ((z * n : E) : E ⧸ V) = (z : E ⧸ V) :=
      hPd _ _ _ hznP (show π (z * n) ∈ P (z : E ⧸ V) by rw [hk n hn]; exact hzP)
    rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left] at hq
    exact hnV hq

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
