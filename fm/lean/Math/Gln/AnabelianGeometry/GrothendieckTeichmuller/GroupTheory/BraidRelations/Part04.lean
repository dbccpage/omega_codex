import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem a4_graph {P R : Type} [Group P] [TopologicalSpace P] [Group R] [TopologicalSpace R]
    [CompactSpace R] (S : Subgroup (P × R)) (c : IsClosed (S : Set (P × R)))
    (e : ∀ g, ∃ r, (g, r) ∈ S) (u : ∀ r, (1, r) ∈ S → r = 1) :
    ∃ D : P →ₜ* R, ∀ g r, D g = r ↔ (g, r) ∈ S := by
  choose d hd using e
  have un : ∀ g r, (g, r) ∈ S → d g = r := fun g r h => by
    have := S.mul_mem (S.inv_mem (hd g)) h
    simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel] at this
    exact inv_mul_eq_one.1 (u _ this)
  refine ⟨⟨MonoidHom.mk' d fun a b => un _ _ (S.mul_mem (hd a) (hd b)), ?_⟩,
    fun g r => ⟨fun h => h ▸ hd g, un g r⟩⟩
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have := isClosedMap_fst_of_compactSpace _ (c.inter (hC.preimage continuous_snd))
  convert this using 1
  ext g
  constructor
  · intro h; exact ⟨(g, d g), ⟨hd g, h⟩, rfl⟩
  · rintro ⟨⟨g', r⟩, ⟨h1, h2⟩, rfl⟩
    show d g' ∈ C
    rw [un _ _ h1]; exact h2

theorem a4_D (h3 : ThreeStrandFact) (hE : ErE) (hU : ErU) :
    ∃ D : AuxiliaryBraidTypeOfRank 3 →ₜ* F2, ∀ g w, D g = w ↔ (g.1, e3 w) ∈ EraseStrandGraphQuotient 2 := by
  refine a4_graph ((EraseStrandGraphQuotient 2).comap ((AuxiliaryBraidTypeOfRank 3).subtype.prodMap e3.toMonoidHom)) ?_ ?_ ?_
  · exact (Subgroup.isClosed_topologicalClosure _).preimage
      (continuous_subtype_val.prodMap e3.continuous)
  · intro g
    obtain ⟨h, hh, hg⟩ := hE 2 g.1 g.2
    obtain ⟨w, -, rfl⟩ := h3.surjOn hh
    exact ⟨w, hg⟩
  · intro r hr
    have : e3 r = 1 := hU 2 _ hr
    exact h3.injOn trivial trivial (this.trans (map_one e3).symm)

theorem satisfiesBraidRelations_sd (n : ℕ) : SatisfiesBraidRelations n (sd n) := by
  constructor
  · intro i hi
    have h0 : i < n := by omega
    simp only [sd, dif_pos hi, dif_pos h0]
    have := PresentedGroup.one_of_mem (rels := artinBraidRelations n)
      ⟨⟨i, h0⟩, ⟨i + 1, hi⟩, Or.inl ⟨rfl, rfl⟩⟩
    simp only [map_mul, map_inv] at this
    exact mul_inv_eq_one.1 this
  · intro i j hi hj
    have h0 : i < n := by omega
    simp only [sd, dif_pos hj, dif_pos h0]
    have := PresentedGroup.one_of_mem (rels := artinBraidRelations n)
      ⟨⟨i, h0⟩, ⟨j, hj⟩, Or.inr ⟨hi, rfl⟩⟩
    simp only [map_mul, map_inv] at this
    exact mul_inv_eq_one.1 this

theorem braid_relations_quotient_generators (n : ℕ) : SatisfiesBraidRelations n (sq n) := by
  constructor
  · intro i hi
    simp only [sq, sb, ← map_mul, (satisfiesBraidRelations_sd n).1 i hi]
  · intro i j hi hj
    exact (((satisfiesBraidRelations_sd n).2 i j hi hj).map _).map _

theorem om_sq_two_three_eq_one₂ (hK : Ker) : om (sq 2) 3 = 1 := by
  have := ((hK 2).2.1 (om (sb 2) 3)).2 ⟨o, zp_o_eq_self _⟩
  simpa [om, yy, sq] using this

section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

instance a4_normal (σ : ℕ → Q) : (PureBraidSubgroup σ).Normal :=
  Subgroup.is_normal_topologicalClosure _

instance a4_compact [CompactSpace Q] (σ : ℕ → Q) : CompactSpace (PureBraidSubgroup σ) :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact

theorem a4_sq_mem (σ : ℕ → Q) (i : ℕ) : σ i ^ 2 ∈ PureBraidSubgroup σ :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

def normalSubgroupConj (N : Subgroup Q) [N.Normal] (b : Q) : N →ₜ* N :=
  ⟨(MulAut.conjNormal b).toMonoidHom, continuous_induced_rng.2
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)⟩

theorem normalSubgroupConj_val (N : Subgroup Q) [N.Normal] (b : Q) (g : N) :
    (normalSubgroupConj N b g).1 = b * g.1 * b⁻¹ := rfl

def subgroupInclusionContinuousHom (N : Subgroup Q) : N →ₜ* Q := ⟨N.subtype, continuous_subtype_val⟩

variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem coe_zp_subgroup (N : Subgroup Q) [CompactSpace N] (g : N) (m : ProfiniteInt₃) :
    (zp g m).1 = zp g.1 m := map_profinitePow (subgroupInclusionContinuousHom N) g m
theorem a4_lp_val (N : Subgroup Q) [CompactSpace N] (g : N) (m : ProfiniteInt₃) :
    (lp g m).1 = lp g.1 m := lp_map (subgroupInclusionContinuousHom N) g m
theorem a4_ev_val (N : Subgroup Q) [CompactSpace N] (g h : N) (w : F2) :
    (ev g h w).1 = ev g.1 h.1 w := ev_map (subgroupInclusionContinuousHom N) g h w
end

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
