import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.AutomorphismImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionSingleLevel.Conjugation

namespace AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
open Filter Topology AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.Ba AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.LevelTreeComparison (cj)
noncomputable section

theorem mem_nhds_one_of_finite_relation {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K H : Set G} (hK : IsOpen K)
    (h1 : (1 : G) ∈ K) (hH : IsClosed H) {α : Type} [Finite α] (R : G → α → Prop) (hR : ∀ x ∈ K, ∃ c : α, R x c)
    (hf : ∀ x ∈ K, ∀ (y : G) (c : α), R x c → R y c → x⁻¹ * y ∈ H) : H ∈ 𝓝 (1 : G) := by
  classical
  have ex : ∀ c : α, ∃ x : G, (∃ y ∈ K, R y c ∧ y⁻¹ ∉ H) → x ∈ K ∧ R x c ∧ x⁻¹ ∉ H := fun c => by
    by_cases h : ∃ y ∈ K, R y c ∧ y⁻¹ ∉ H
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose x hx using ex
  have h2 : ∀ᶠ y in 𝓝 (1 : G), ∀ c : α, (∃ z ∈ K, R z c ∧ z⁻¹ ∉ H) → (x c)⁻¹ * y ∉ H :=
    eventually_all.2 fun c => by
      by_cases h : ∃ z ∈ K, R z c ∧ z⁻¹ ∉ H
      · have ho : IsOpen ((fun y : G => (x c)⁻¹ * y) ⁻¹' Hᶜ) := hH.isOpen_compl.preimage (continuous_const_mul _)
        exact Filter.mem_of_superset (ho.mem_nhds (by simpa using (hx c h).2.2)) fun y hy _ => hy
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have h3 : ∀ᶠ y in 𝓝 (1 : G), y⁻¹ ∈ H := by
    filter_upwards [h2, hK.mem_nhds h1] with y hy hyK
    by_contra hn
    obtain ⟨c, hc⟩ := hR y hyK
    have hb : ∃ z ∈ K, R z c ∧ z⁻¹ ∉ H := ⟨y, hyK, hc, hn⟩
    exact hy c hb (hf _ (hx c hb).1 y c (hx c hb).2.1 hc)
  have t : Tendsto (fun y : G => y⁻¹) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : G)
  simpa using t.eventually h3

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem conjSubgroup_mul (a b : F) (X : Subgroup F) : cj (a * b) X = cj a (cj b X) := by
  rw [← autImage_conj, ← autImage_conj, ← autImage_conj, map_mul, autImage_mul]
theorem conjSubgroup_conjSubgroup_inv (a : F) (X : Subgroup F) : cj a (cj a⁻¹ X) = X := by
  simpa using conjSubgroup_inv_conjSubgroup a⁻¹ X

variable {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E}
theorem image_inv_mul_eq_conjSubgroup {x y : E} {u u' : F} {X r : Subgroup F} (h : cA (κ x) X = cj u r) (h' : cA (κ y) X = cj u' r) :
    cA (κ (x⁻¹ * y)) X = cj ((κ x)⁻¹ (u' * u⁻¹)) X := by
  have e : r = cj u⁻¹ (cA (κ x) X) := by rw [h, conjSubgroup_inv_conjSubgroup]
  rw [autImage_operator_mul, h', e, ← conjSubgroup_mul, map_inv, cA_cj_eq_cj_cA, autImage_inv_autImage]
theorem image_conjSubgroup_eq_conjSubgroup {e : E} {u m : F} {X : Subgroup F} (h : cA (κ e) X = cj m X) :
    cA (κ e) (cj u X) = cj (κ e u * m * u⁻¹) (cj u X) := by
  rw [cA_cj_eq_cj_cA, h, conjSubgroup_mul, conjSubgroup_inv_conjSubgroup, conjSubgroup_mul]

variable [TopologicalSpace E] [IsTopologicalGroup E]
theorem isClosed_setOf_operator_preserves (hκ : Continuous fun z : E × F => κ z.1 z.2) {X : Subgroup F} (hX : IsClosed (X : Set F)) :
    IsClosed {e : E | PreservesSubgroup (κ e) X} := by
  have e : {e : E | PreservesSubgroup (κ e) X} = ⋂ f : X, {e : E | κ e f ∈ X} ∩ {e : E | κ e⁻¹ f ∈ X} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun h f => ⟨(h f).2 f.2, ?_⟩, fun h f => ⟨fun hf => ?_, fun hf => (h ⟨f, hf⟩).1⟩⟩
    · rw [map_inv]; exact (preserves_subgroup_inv h f).2 f.2
    · simpa using (h ⟨_, hf⟩).2
  rw [e]
  exact isClosed_iInter fun f => (hX.preimage (hκ.comp (continuous_id.prodMk continuous_const))).inter
    (hX.preimage (hκ.comp (continuous_inv.prodMk continuous_const)))
omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem preserves_inv_mul_iff_image_eq_conj (o : OperatorSystem E κ ι) (e : E) (m : F) (X : Subgroup F) :
    PreservesSubgroup (κ (ι m⁻¹ * e)) X ↔ cA (κ e) X = cj m X := by
  rw [preserves_iff_autImage_eq, autImage_operator_mul, autImage_operator_inclusion o]
  exact ⟨fun h => by rw [← conjSubgroup_conjSubgroup_inv m (cA (κ e) X), h], fun h => by rw [h, conjSubgroup_inv_conjSubgroup]⟩

variable [CompactSpace F]
theorem eventually_operator_mul_inv_mem (hκ : Continuous fun z : E × F => κ z.1 z.2) {N : Subgroup F} (hN : IsOpen (N : Set F)) :
    ∀ᶠ e in 𝓝 (1 : E), ∀ f : F, κ e f * f⁻¹ ∈ N := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E))
    (P := fun (e : E) (f : F) => κ e f * f⁻¹ ∈ N) fun f _ =>
      (hN.preimage (hκ.mul continuous_snd.inv)).mem_nhds (by simp)
  exact h.mono fun e he f => he f trivial
theorem isClosed_setOf_image_eq_conj_triple (o : OperatorSystem E κ ι) (hκ : Continuous fun z : E × F => κ z.1 z.2) (hι : Continuous ι)
    {N C A B : Subgroup F} (hN : IsClosed (N : Set F)) (hC : IsClosed (C : Set F)) (hA : IsClosed (A : Set F))
    (hB : IsClosed (B : Set F)) : IsClosed {e : E | ∃ m ∈ N,
      cA (κ e) C = cj m C ∧ cA (κ e) A = cj m A ∧ cA (κ e) B = cj m B} := by
  have c : Continuous fun z : E × F => ι z.2⁻¹ * z.1 := (hι.comp continuous_snd.inv).mul continuous_fst
  have h := isClosedMap_fst_of_compactSpace _ ((hN.preimage continuous_snd).inter
    (((isClosed_setOf_operator_preserves hκ hC).preimage c).inter (((isClosed_setOf_operator_preserves hκ hA).preimage c).inter
      ((isClosed_setOf_operator_preserves hκ hB).preimage c))))
  convert h using 1
  ext e
  constructor
  · rintro ⟨m, hm, h1, h2, h3⟩
    exact ⟨(e, m), ⟨hm, (preserves_inv_mul_iff_image_eq_conj o e m C).2 h1, (preserves_inv_mul_iff_image_eq_conj o e m A).2 h2, (preserves_inv_mul_iff_image_eq_conj o e m B).2 h3⟩, rfl⟩
  · rintro ⟨⟨e, m⟩, ⟨hm, h1, h2, h3⟩, rfl⟩
    exact ⟨m, hm, (preserves_inv_mul_iff_image_eq_conj o e m C).1 h1, (preserves_inv_mul_iff_image_eq_conj o e m A).1 h2, (preserves_inv_mul_iff_image_eq_conj o e m B).1 h3⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
