import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.IndexExtension

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem connected_semistable_euler_of_graphEquiv {Y Z : GenusWeightedGraph} {e : Y.V → Z.V} (he : e.Bijective) (r : Y.H ≃ Z.H) (hs : ∀ η, Z.s (r η) = e (Y.s η))
    (hi : ∀ η, Z.ι (r η) = r (Y.ι η)) (hg : ∀ v, Z.g (e v) = Y.g v) :
    (Z.IsConnectedGraph → Y.IsConnectedGraph) ∧ (Z.IsSemistableGraph → Y.IsSemistableGraph) ∧ Y.eu = Z.eu := by
  have hd : ∀ v, Y.dg v = Z.dg (e v) := fun v => by
    unfold GenusWeightedGraph.dg
    rw [hg, ← Set.ncard_image_of_injective _ r.injective]
    congr 3
    ext η
    obtain ⟨η, rfl⟩ := r.surjective η
    rw [r.injective.mem_set_image, Set.mem_setOf_eq, Set.mem_setOf_eq, hs, he.1.eq_iff]
  refine ⟨fun ⟨⟨w⟩, h⟩ => ⟨⟨(he.2 w).choose⟩, fun φ hφ v w hv => ?_⟩, fun h v => hd v ▸ h _, Fintype.sum_bijective e he _ _ hd⟩
  refine h (fun u => ∀ v, e v = u → φ v) (fun η h1 v h2 => ?_) (e v) (e w) (fun u hu => he.1 hu ▸ hv) w rfl
  obtain ⟨η, rfl⟩ := r.surjective η
  rw [hi, hs] at h2
  rw [he.1 h2]
  exact hφ η (h1 _ (hs η).symm)

section
variable {I C K : Type} [Field C] [Field K] {𝒰 : Ultrafilter I} {κ : (I → C) →+* K} (hk : UltraproductFieldCondition 𝒰 κ)
include hk

theorem exists_finset_ultralimit (B : I → Finset C) (n : ℕ) (hB : ∀ i, (B i).Nonempty ∧ (B i).card ≤ n) :
    ∃ B' : Finset K, B'.Nonempty ∧ ∀ a, κ a ∈ B' ↔ ∀ᶠ i in 𝒰, a i ∈ B i := by
  have : ∀ i, ∃ b : Fin n → C, ∀ x, x ∈ B i ↔ ∃ j, b j = x := fun i => by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := B i) (β := Fin n) (by simpa using (hB i).2)
    have := (hB i).1.to_subtype
    refine ⟨fun j => (Function.invFun g j).1, fun x => ⟨fun h => ?_, fun ⟨j, h⟩ => h ▸ Subtype.prop _⟩⟩
    obtain ⟨j, hj⟩ := Function.invFun_surjective g.injective ⟨x, h⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  choose b hb using this
  have key : ∀ a, κ a ∈ Finset.univ.image (fun j => κ (b · j)) ↔ ∀ᶠ i in 𝒰, a i ∈ B i := fun a => by
    simp only [hb, Ultrafilter.eventually_exists_iff, Finset.mem_image, Finset.mem_univ, true_and, ultraproductField_eq_iff_eventually_eq hk]
  exact ⟨_, ⟨_, (key fun i => (hB i).1.choose).mpr (.of_forall fun i => (hB i).1.choose_spec)⟩, key⟩

variable [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K]

theorem eventually_coord_place_transfer {M : I → CoordinatisedFunctionField C} {L : CoordinatisedFunctionField K} {f : L.F → ∀ i, (M i).F} {q : L.FunctionFieldPlace → ∀ i, (M i).FunctionFieldPlace} (h : U1 𝒰 κ M L f q)
    {B : I → Finset C} {B' : Finset K} (hB : ∀ a, κ a ∈ B' ↔ ∀ᶠ i in 𝒰, a i ∈ B i) (P : L.FunctionFieldPlace) :
    ∀ᶠ i in 𝒰, ((M i).x ∈ (q P i).1 ↔ L.x ∈ P.1) ∧ (CoordinatisedFunctionField.ev (q P i) (M i).x ∈ B i ↔ CoordinatisedFunctionField.ev P L.x ∈ B') ∧
      formOrder₂ (q P i) (1 : (M i).F) = formOrder₂ P (1 : L.F) := by
  have h1 := ultrafilter_eventually_iff_of_iff (hB fun i => CoordinatisedFunctionField.ev (q P i) (f L.x i)).symm
  rw [(h.od _ P).2.1] at h1
  filter_upwards [h1, h.cs 1, (h.od L.x P).1, (h.od 1 P).1] with i h1 h2 h3 h4
  simp only [map_one, Pi.one_apply] at h2
  rw [h2.2.1] at h1 h3
  rw [h2.1] at h4
  exact ⟨by rw [mem_iff_ord, mem_iff_ord, h3.1], h1, h4.2⟩

variable {X : I → NodalCurve C} {Y : NodalCurve K} {e : ∀ i, Y.V → (X i).V} {f : ∀ v, (Y.C v).F → ∀ i, ((X i).C (e i v)).F}
  {q : ∀ v, (Y.C v).FunctionFieldPlace → ∀ i, ((X i).C (e i v)).FunctionFieldPlace} (h : IsNodalCurveUltralimit 𝒰 κ X Y e f q)
include h

theorem eventually_functionSeq_mem_sections {a : Y.Fn} (ha : a ∈ Y.W) : ∀ᶠ i in 𝒰, functionSeq e f a i ∈ (X i).W := by
  have h1 : ∀ η, κ (fun i => placeResidue (q _ (Y.nd η).2 i) (f _ (a (Y.nd η).1) i)) = NodalCurve.re a η := fun η =>
    ((h.u _).od _ _).2.2 (by
      rcases ha.1 (Y.nd η) with h0 | h0
      · rw [h0, ordw_zero_eq_zero]; omega
      · unfold NodalCurve.lo at h0
        split_ifs at h0 <;> omega)
  have h2 := fun η => ha.2 η
  simp only [← h1, ← map_neg, ultraproductField_eq_iff_eventually_eq hk, Pi.neg_apply] at h2
  have h6 := eventually_forall_point_of_forall h (fun i z => functionSeq e f a i z.1 = 0 ∨ 0 ≤ NodalCurve.lo (functionSeq e f a i) z) fun P => by
    filter_upwards [eventually_functionSeq_order_and_zero h a P, eventually_functionSeq_hom h a a] with i h3 h4
    rw [h3.2.2.1, h4.2.2.2.1]
    exact ha.1 P
  filter_upwards [h6, eventually_all.mpr h2, h.bij, eventually_functionSeq_apply h] with i h3 h4 ⟨_, r, hr⟩ h5
  · refine ⟨h3, r.surjective.forall.mpr fun η => ?_⟩
    unfold NodalCurve.re
    rw [(hr η).1, (hr η).2, (hr _).2, h5, h5]
    exact h4 η

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem eventually_linearIndependent_functionSeq {m : ℕ} {ω : Fin m → Y.Fn} (hω : LinearIndependent K ω) :
    ∀ᶠ i in 𝒰, LinearIndependent C fun j => functionSeq e f (ω j) i := by
  simp only [Fintype.linearIndependent_iff] at hω ⊢
  refine ultrafilter_eventually_forall_of_forall_section₂ (A := fun _ => Fin m → C) 𝒰 _ fun c => ?_
  filter_upwards [eventually_functionSeq_sum h Finset.univ fun j => κ (c · j) • ω j, eventually_all.mpr fun j => eventually_functionSeq_smul h (c · j) (ω j),
    eventually_functionSeq_hom h (∑ j, κ (c · j) • ω j) 0, eventually_all.mpr fun j => ultrafilter_eventually_iff_of_iff (hk.2 (c · j)).symm] with i h1 h2 h3 h4 h5 j
  simp only [h2] at h1
  exact (h4 j).mpr (hω _ (h3.2.2.2.2.mp (h1.trans h5)) j)
end

theorem ultraproductOfNodalCurves_of_nrm_gen : FunctionAndNormValues₂ → DualisingSheafSections → UltraproductOfNodalCurves := by
  intro _ hG C _ _ _ K _ _ _ I 𝒰 κ hk X B m n Y e f q hX h
  obtain ⟨B', hB0, hB⟩ := exists_finset_ultralimit hk B n fun i => ⟨(hX i).1.2.2.2.1, (hX i).2.2.1⟩
  have hA : Y.G.IsConnectedGraph ∧ Y.G.IsSemistableGraph ∧ Y.G.eu = 2 * m - 2 := by
    obtain ⟨i, ⟨h1, r, hr⟩, h2⟩ := (h.bij.and (eventually_all.mpr fun v => (h.u v).cs 0)).exists
    obtain ⟨a, b, c⟩ := connected_semistable_euler_of_graphEquiv (Y := Y.G) (Z := (X i).G) h1 r (fun η => congrArg Sigma.fst (hr η).2) (fun η => (hr η).1)
      fun v => (h2 v).2.2.2
    exact ⟨a (hX i).1.1, b (hX i).1.2.1, c.trans (hX i).1.2.2.1⟩
  refine ⟨B', functionSeq e f, pointSeq e q, ⟨hB, fun a b c => ?_, existsUnique_eventually_pointSeq_eq h, fun P Q => eventually_vertexSeq_eq_iff h _ _,
    fun a P => ⟨ultralimit_ev_functionSeq_pointSeq h hk a P, (eventually_functionSeq_mem_pointSeq_iff h a P).and ((eventually_functionSeq_order_and_zero h a P).mono fun _ h => h.2.2.2)⟩, fun l ω hω => ?_⟩,
    hA.1, hA.2.1, hA.2.2, hB0, fun v P hP => ?_, fun η => ?_⟩
  · filter_upwards [eventually_functionSeq_hom h a b, eventually_functionSeq_smul h c a, eventually_functionSeq_algebraMap_and_x h c] with i h1 h2 h3 using ⟨h1.1, h2, h1.2.2.1, h3.2⟩
  · have h1 := ((hG K Y).2.2.2.2 hA.1 l).mpr ⟨ω, hω⟩
    filter_upwards [eventually_linearIndependent_functionSeq hk h hω.1, eventually_all.mpr fun j =>
      eventually_functionSeq_mem_sections hk h (a := ω j) (hω.2 ▸ Submodule.subset_span ⟨j, rfl⟩)] with i h2 h3
    obtain ⟨ω', h4, h5⟩ := ((hG C (X i)).2.2.2.2 (hX i).1.1 l).mp (by rw [(hX i).1.2.2.1, ← hA.2.2, h1])
    refine ⟨h2, ?_⟩
    rw [← h5] at h3 ⊢
    have := Module.Finite.span_of_finite C (Set.finite_range ω')
    rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr h3))]
    rw [finrank_span_eq_card h2, finrank_span_eq_card h4]
  · obtain ⟨i, h1, h2, h3⟩ := (eventually_coord_place_transfer hk (h.u v) hB P).exists
    rw [ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq _ _).mpr ⟨hP.1, rfl⟩), ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq _ _).mpr ⟨h1.mpr hP.1, rfl⟩),
      (hX i).1.2.2.2.2.1 _ _ ⟨h1.mpr hP.1, h2.not.mpr hP.2⟩] at h3
    omega
  · obtain ⟨i, ⟨h1, h2, -⟩, -, r, hr⟩ := ((eventually_coord_place_transfer hk (h.u _) hB (Y.nd η).2).and h.bij).exists
    obtain ⟨b, h3, h4⟩ := (hX i).1.2.2.2.2.2 (r η)
    rw [(hr η).2, xp_eq_some_iff_mem_and_ev_eq] at h4
    exact ⟨_, h2.mp (h4.2.symm ▸ h3), (xp_eq_some_iff_mem_and_ev_eq _ _).mpr ⟨h1.mp h4.1, rfl⟩⟩

end ProPGrothendieck.NodalCurveReduction
