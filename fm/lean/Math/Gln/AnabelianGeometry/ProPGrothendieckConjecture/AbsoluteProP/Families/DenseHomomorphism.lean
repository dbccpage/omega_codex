import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

theorem fg_hom {W A : Type} [Group W] [Group A] [Finite A] (h : Group.FG W) : Finite (W →* A) := by
  obtain ⟨T, hT⟩ := h.out
  refine Finite.of_injective (fun (f : W →* A) (t : T) => f t) fun f g e => ?_
  exact MonoidHom.eq_of_eqOn_dense hT fun t ht => congrFun e ⟨t, ht⟩

section
variable {E : Type} [Group E] [TopologicalSpace E]

theorem fg_index [IsTopologicalGroup E] [CompactSpace E] {Q V : Subgroup E} (hQ : IsClosed (Q : Set E))
    (hV : IsOpen (V.subgroupOf Q : Set Q)) : Finite (Q ⧸ V.subgroupOf Q) := by
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ.isCompact
  exact Subgroup.quotient_finite_of_isOpen _ hV

theorem fg_fin {A : Type} [Group A] [Finite A] {Q V D : Subgroup E} (hV : IsOpen (V.subgroupOf Q : Set Q)) (hVQ : V ≤ Q)
    (hi : V.relIndex Q ≠ 0) (hD : D ≤ Q) (hd : (Q : Set E) ⊆ _root_.closure (D : Set E)) (hf : Group.FG D) :
    Finite {f : V →* A // IsLocallyConstant f} := by
  have : (V.subgroupOf D).FiniteIndex := ⟨fun h => hi (relIndex_eq_zero_of_le_right hD h)⟩
  have := fg_hom (A := A) (fg_of_index_ne_zero (V.subgroupOf D))
  let φ : V.subgroupOf D →* V := ((D.subtype.comp (V.subgroupOf D).subtype)).codRestrict V fun x => x.2
  refine Finite.of_injective (fun f : {f : V →* A // IsLocallyConstant f} => f.1.comp φ) fun f g e => ?_
  ext v
  obtain ⟨O, hO, eO⟩ := isOpen_induced_iff.mp hV
  obtain ⟨O', hO', eO'⟩ := isOpen_induced_iff.mp ((f.2.isOpen_fiber (f.1 v)).inter (g.2.isOpen_fiber (g.1 v)))
  have h1 : v.1 ∈ O := (Set.ext_iff.mp eO ⟨v.1, hVQ v.2⟩).mpr v.2
  have h2 : v.1 ∈ O' := (Set.ext_iff.mp eO' v).mpr ⟨rfl, rfl⟩
  obtain ⟨d, ⟨d1, d2⟩, d3⟩ := mem_closure_iff.mp (hd (hVQ v.2)) _ (hO.inter hO') ⟨h1, h2⟩
  have d4 : d ∈ V := (Set.ext_iff.mp eO ⟨d, hD d3⟩).mp d1
  obtain ⟨a, b⟩ := (Set.ext_iff.mp eO' ⟨d, d4⟩).mp d2
  have c : f.1 ⟨d, d4⟩ = g.1 ⟨d, d4⟩ := DFunLike.congr_fun e (⟨⟨d, d3⟩, d4⟩ : V.subgroupOf D)
  exact a.symm.trans (c.trans b)

theorem fg_open {Q V : Subgroup E} (hV : IsOpen (V.subgroupOf Q : Set Q)) (U : Subgroup V) (hU : IsOpen (U : Set V)) :
    IsOpen ((U.map V.subtype).subgroupOf Q : Set Q) := by
  obtain ⟨O, hO, eO⟩ := isOpen_induced_iff.mp hU
  convert hV.inter (hO.preimage continuous_subtype_val) using 1
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    have e' : y.1 = x.1 := e
    exact ⟨show x.1 ∈ V from e' ▸ y.2, show x.1 ∈ O from e' ▸ (Set.ext_iff.mp eO y).mpr hy⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨x.1, a⟩, (Set.ext_iff.mp eO ⟨x.1, a⟩).mp b, rfl⟩
end

theorem fg_dense (hB : BU) (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (Q : Subgroup E)
    (hQ : IsClosed (Q : Set E)) (h : IsFinitelyGeneratedProP p Q) : ∃ D ≤ Q, Group.FG D ∧ (Q : Set E) ⊆ _root_.closure (D : Set E) := by
  have := fg_index hQ h.2
  let T : Set E := Set.range fun c : Q ⧸ (CharacterKernelMod p Q).subgroupOf Q => c.out.1
  have hT : Subgroup.closure T ≤ Q := (closure_le _).mpr (by rintro _ ⟨c, rfl⟩; exact c.out.2)
  have hS : (Subgroup.closure T).topologicalClosure ≤ Q := topologicalClosure_minimal _ hT hQ
  refine ⟨Subgroup.closure T, hT, (Group.fg_iff_subgroup_fg _).mpr ((fg_iff _).mpr ⟨T, rfl, Set.finite_range _⟩), ?_⟩
  have := (hB p E Q hQ).2.2.2.2.2.1 h.1 _ hS (isClosed_topologicalClosure _) (le_antisymm (sup_le hS (map_subtype_le _)) fun x hx => ?_)
  · exact fun x hx => this.ge hx
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((CharacterKernelMod p Q).subgroupOf Q) ⟨x, hx⟩
  have e : x = (QuotientGroup.mk (s := (CharacterKernelMod p Q).subgroupOf Q) ⟨x, hx⟩).out.1 * (k.1.1)⁻¹ := by rw [hk]; simp
  rw [e]
  exact mul_mem (mem_sup_left (le_topologicalClosure _ (Subgroup.subset_closure ⟨_, rfl⟩))) (mem_sup_right (inv_mem k.2))

theorem fg_of : BU → OpenSubgroupGeneration := by
  intro hB p _ E _ _ _ Q hQ h V hVQ hV n hn
  have : NeZero n := ⟨hn⟩
  obtain ⟨D, hD, hf, hd⟩ := fg_dense hB p E Q hQ h
  have := fg_index hQ hV
  have := fg_fin (A := Multiplicative (ZMod n)) hV hVQ (index_ne_zero_of_finite) hD hd hf
  refine fg_open hV _ ?_
  rw [coe_iInf]
  exact isOpen_iInter_of_finite fun f => f.2.isOpen_fiber 1
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
