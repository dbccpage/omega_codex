import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.OpenSubgroupRestriction.TwoLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.AutomorphismImages

namespace AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {N0 : OpenSubgroup F} {T : SubgroupTreeData F} {g : ℕ}
variable {E : Type} [Group E] (κ : E →* MulAut F)

variable (N0) in
def E0 : Subgroup E where
  carrier := {e : E | PreservesSubgroup (κ e) N0}
  one_mem' := by show PreservesSubgroup (κ 1) _; rw [map_one]; exact SubgroupGraphs.preserves_subgroup_one _
  mul_mem' := fun {e e' : E} h h' => by show PreservesSubgroup (κ _) _; rw [map_mul]; exact SubgroupGraphs.preserves_subgroup_mul h h'
  inv_mem' := fun {e : E} h => by show PreservesSubgroup (κ _) _; rw [map_inv]; exact SubgroupGraphs.preserves_subgroup_inv h
def rs1 (e : E0 N0 κ) : MulAut (N0 : Subgroup F) where
  toFun := fun y => ⟨κ e y, (e.2 y).2 y.2⟩
  invFun := fun y => ⟨κ (e⁻¹ : E0 N0 κ) y, ((e⁻¹).2 y).2 y.2⟩
  left_inv := fun y => Subtype.ext (by simp)
  right_inv := fun y => Subtype.ext (by simp)
  map_mul' := fun y z => Subtype.ext (map_mul (κ e) _ _)
def κ0 : E0 N0 κ →* MulAut (N0 : Subgroup F) where
  toFun := rs1 κ
  map_one' := MulEquiv.ext fun y => Subtype.ext (by show κ 1 _ = _; rw [map_one]; rfl)
  map_mul' := fun e e' => MulEquiv.ext fun y => Subtype.ext (by show κ (_ * _) _ = _; rw [map_mul]; rfl)
omit [IsTopologicalGroup F] in
theorem coe_restrictedOperator_apply (e : E0 N0 κ) (y : (N0 : Subgroup F)) : ((κ0 κ e y : (N0 : Subgroup F)) : F) = κ e y := rfl
omit [IsTopologicalGroup F] in
theorem up_restrictedOperator_image (e : E0 N0 κ) (X : Subgroup (N0 : Subgroup F)) : up N0 (cA (κ0 κ e) X) = cA (κ e) (up N0 X) := by
  unfold cA up
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl
omit [IsTopologicalGroup F] in
theorem preserves_up_iff_restricted {e : E0 N0 κ} {X : Subgroup (N0 : Subgroup F)} : PreservesSubgroup (κ e) (up N0 X) ↔ PreservesSubgroup (κ0 κ e) X := by
  rw [SubgroupGraphs.preserves_iff_autImage_eq, SubgroupGraphs.preserves_iff_autImage_eq, ← up_restrictedOperator_image, up_eq_up_iff]
variable {κ} {ι : F →* E}
def ι0 (o : OperatorSystem E κ ι) : (N0 : Subgroup F) →* E0 N0 κ :=
  (ι.comp (N0 : Subgroup F).subtype).codRestrict _ fun y => (SubgroupGraphs.preserves_operator_inclusion_iff o).2 (le_normaliser_self _ y.2)

theorem subgroupGraphEquivariance_res (o : OperatorSystem E κ ι) {σ : E0 N0 κ} {u : ℤ_[p]} {N : Subgroup (N0 : Subgroup F)}
    (b : SubgroupGraphEquivariance p T κ ι σ u (up N0 N)) (a : T.Ax1 p (nil F) g (up N0 N)) :
    SubgroupGraphEquivariance p (res T N0) (κ0 κ) (ι0 o) σ u N where
  eV := fun e he V hV => by rw [mem_res_vertices_iff, up_restrictedOperator_image]; exact b.eV e ((preserves_up_iff_restricted κ).2 he) _ hV
  eE := fun e he V hV => by rw [mem_res_edges_iff, up_restrictedOperator_image]; exact b.eE e ((preserves_up_iff_restricted κ).2 he) _ hV
  ends := fun C hC => by
    obtain ⟨V1, V2, h⟩ := b.ends _ hC
    obtain ⟨V1, rfl⟩ := exists_up_eq_of_mem_vertices a h.2.1
    obtain ⟨V2, rfl⟩ := exists_up_eq_of_mem_vertices a h.2.2.1
    exact ⟨V1, V2, (res_ends_iff_up T).2 h⟩
  flag := fun V hV => by
    obtain ⟨C, h1, h2⟩ := b.flag _ hV
    obtain ⟨C, rfl⟩ := exists_up_eq_of_mem_edges a h1
    exact ⟨C, h1, up_le_up_iff.1 h2⟩
  ne := by
    obtain ⟨V, h⟩ := b.ne
    obtain ⟨V, rfl⟩ := exists_up_eq_of_mem_vertices a h
    exact ⟨V, h⟩
  rk := fun V hV => by rw [← rank_up_iff, up_op_eq_op_up]; exact b.rk _ hV
  cl := fun V hV => by
    rw [← up_subgroupOf V]
    exact (b.cl _ hV).preimage continuous_subtype_val
  cyc := fun C V1 V2 hE A hA hle => by
    obtain ⟨_, ⟨⟨⟨ν, h1, rfl⟩, h2⟩, h3⟩, h⟩ := b.cyc _ _ _ ((res_ends_iff_up T).1 hE) (up N0 A) (upO N0 ⟨A, hA⟩).isOpen (by
      rintro _ ⟨y, hy, rfl⟩
      exact coe_mem_normalizer_up_iff.2 (hle hy))
    refine ⟨ν, ⟨⟨h1, coe_mem_normalizer_up_iff.1 h2⟩, coe_mem_normalizer_up_iff.1 h3⟩, fun s hs => ?_⟩
    obtain ⟨c, hc, hk⟩ := h s ⟨⟨coe_mem_up_iff.2 hs.1.1, coe_mem_normalizer_up_iff.2 hs.1.2⟩, coe_mem_normalizer_up_iff.2 hs.2⟩
    have hcl : IsClosed ((up N0 (Cyc ν) : Subgroup F) : Set F) :=
      N0.isClosed.isClosedMap_subtype_val (Cyc ν : Set (N0 : Subgroup F))
        (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers ν))
    obtain ⟨c, hc', rfl⟩ := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2
      (coe_mem_up_iff.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)))) hcl hc
    exact ⟨c, hc', (kc_up_iff N0 _ _ _).1 hk⟩
  sm := by
    obtain ⟨j, h1, h2⟩ := b.sm
    refine ⟨j, fun f => coe_mem_up_iff.1 (h1 f), fun C V1 V2 hE => ?_⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, e1, e2, e3⟩ := h2 _ _ _ ((res_ends_iff_up T).1 hE)
    refine ⟨m, hm, up_eq_up_iff.1 ?_, up_eq_up_iff.1 ?_, up_eq_up_iff.1 ?_⟩ <;> rw [up_restrictedOperator_image, up_conj₂] <;> assumption
  chi := fun C V1 V2 hE m i k1 k2 k3 k ψ hψ c c' hc e => by
    have := b.chi _ _ _ ((res_ends_iff_up T).1 hE) m i ((preserves_up_iff_restricted κ).2 k1) ((preserves_up_iff_restricted κ).2 k2) ((preserves_up_iff_restricted κ).2 k3) k
      (ψ.comp (eqv N).symm.toMonoidHom) (hψ.comp_continuous (continuous_upEquiv_symm N)) (eqv N c) (eqv N c') (coe_mem_up_iff.2 hc)
      (congrArg Subtype.val e)
    simpa using this

theorem openSubgroup_restriction_main (p : ℕ) [Fact p.Prime] : Res_Cut p := by
  intro F _ _ _ _ _ _ g g0 T N0 E _ κ ι σ u hp o hu hσ hg h1 h2
  have l1 : ∀ N : OpenSubgroup (N0 : Subgroup F), upO N0 N ≤ N0 := fun N => up_le_openSubgroup _
  have l2 : ∀ N' N : OpenSubgroup (N0 : Subgroup F), Nle N' N → Nle (upO N0 N') (upO N0 N) := fun N' N h =>
    ⟨up_le_up_iff.2 h.1, by
      rintro _ ⟨y, hy, rfl⟩
      exact coe_mem_normalizer_up_iff.2 (h.2 hy)⟩
  refine ⟨⟨fun N => rs0_ax1 hg (h1 _ (l1 N)).1, fun N' N h => rs0_ax2 (h1 _ (l1 N')).1 (h2 _ _ (l1 N) (l2 _ _ h)).1⟩,
    E0 N0 κ, inferInstance, κ0 κ, ι0 o, ⟨σ, hσ⟩, hp, ⟨fun e => Continuous.subtype_mk
      ((o.cont e).comp continuous_subtype_val) _, fun f y => Subtype.ext (o.inn f y),
      fun e f => Subtype.ext (o.eqv e f)⟩, hu, fun N => subgroupGraphEquivariance_res o (h1 _ (l1 N)).2 (h1 _ (l1 N)).1,
    fun N' N h => subgroupGraphTransition_res hg (h1 _ (l1 N')).1 (h2 _ _ (l1 N) (l2 _ _ h)).2⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
