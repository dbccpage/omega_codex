import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable (Y : GenusWeightedGraph) {K : Type} [Field K]
theorem halfEdge_iota_iota (η : Y.H) : Y.ι (Y.ι η) = η := (Y.inv η).1
theorem exists_potential_of_orthogonal_flows (b : Y.H → K) (hb : ∀ a, Y.HalfEdgeWeightCondition a → ∑ η, a η * b η = 0) : ∃ φ : Y.V → K, ∀ η, b η - b (Y.ι η) = φ (Y.s η) - φ (Y.s (Y.ι η)) := by
  let π : Y.H → (Y.H → K) →ₗ[K] K := fun η => LinearMap.proj η
  let L : Y.H ⊕ Y.V → (Y.H → K) →ₗ[K] K := Sum.elim (fun η => π η + π (Y.ι η)) fun v => ∑ η with Y.s η = v, π η
  let B : (Y.H → K) →ₗ[K] K := ∑ η, b η • π η
  have h : B ∈ Submodule.span K (Set.range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro a ha
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
    have := hb a ⟨fun η => by have := ha (.inl η); simp [L, π] at this; linear_combination this, fun v => by simpa [L, π, LinearMap.sum_apply] using ha (.inr v)⟩
    simpa [B, π, LinearMap.sum_apply, mul_comm] using this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
  have key : ∀ θ, b θ = c (.inl θ) + c (.inl (Y.ι θ)) + c (.inr (Y.s θ)) := fun θ => by
    have := congrArg (fun f => f (Pi.single θ 1)) hc
    have e : ∀ η, (Y.ι η = θ) ↔ η = Y.ι θ := fun η => ⟨fun h => by rw [← h, halfEdge_iota_iota], fun h => by rw [h, halfEdge_iota_iota]⟩
    simp [B, L, π, LinearMap.sum_apply, Pi.single_apply, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, e] at this
    exact this.symm
  exact ⟨fun v => c (.inr v), fun η => by rw [key η, key (Y.ι η), halfEdge_iota_iota]; ring⟩
theorem bridge_iff_forall_flow_eq_zero (η : Y.H) : Y.Br η ↔ ∀ a : Y.H → K, Y.HalfEdgeWeightCondition a → a η = 0 := by
  constructor
  · rintro ⟨A, hA⟩ a ha
    have h1 : ∑ θ with Y.s θ ∈ A, a θ = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (· ∈ A)) (g := Y.s) (by simp)]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [← ha.2 v]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext θ; simp at hv ⊢; rintro rfl; exact hv
    have h2 : ∑ θ with Y.s θ ∈ A ∧ Y.s (Y.ι θ) ∈ A, a θ = 0 :=
      Finset.sum_involution (fun θ _ => Y.ι θ) (fun θ _ => by rw [ha.1]; ring) (fun θ _ _ => (Y.inv θ).2) (fun θ h => by simpa [halfEdge_iota_iota, and_comm] using h) fun θ _ => halfEdge_iota_iota Y θ
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun θ => Y.s (Y.ι θ) ∈ A), Finset.filter_filter, Finset.filter_filter, h2, zero_add] at h1
    simpa [hA, Finset.sum_filter] using h1
  · intro h
    obtain ⟨φ, hφ⟩ := exists_potential_of_orthogonal_flows Y (Pi.single η (1 : K)) fun a ha => by simpa [Pi.single_apply] using h a ha
    refine ⟨{v | φ v = φ (Y.s η)}, fun θ => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
    · by_contra hn
      have h0 := hφ η
      simp only [Set.mem_ofPred_eq] at h1 h2
      by_cases h3 : Y.ι θ = η
      · exact h2 (by rw [h3])
      · have := hφ θ
        simp [Pi.single_apply, hn, h3] at this
        exact h2 (by linear_combination this + h1)
    · rintro rfl
      have := hφ θ
      simp [Pi.single_apply, (Y.inv θ).2] at this
      exact ⟨rfl, fun h => by simp only [Set.mem_ofPred_eq] at h; rw [h] at this; simp at this⟩
theorem exists_halfEdge_orientation : ∃ P : Y.H → Prop, ∀ η, P (Y.ι η) ↔ ¬ P η := by
  let n := Fintype.equivFin Y.H
  refine ⟨fun η => n η < n (Y.ι η), fun η => ?_⟩
  have : n (Y.ι η) ≠ n η := fun h => (Y.inv η).2 (n.injective h)
  simp only [halfEdge_iota_iota, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h this⟩
theorem sum_halfEdges_eq_sum_oriented {P : Y.H → Prop} (hP : ∀ η, P (Y.ι η) ↔ ¬ P η) {A : Type} [AddCommMonoid A] (f : Y.H → A) : ∑ η, f η = ∑ e : {η // P η}, (f e + f (Y.ι e)) := by
  rw [Finset.sum_add_distrib, ← Fintype.sum_subtype_add_sum_subtype P f]
  congr 1
  exact Fintype.sum_equiv ⟨fun e => ⟨Y.ι e, (hP _).2 e.2⟩, fun e => ⟨Y.ι e, fun h => (hP _).1 h e.2⟩, fun e => Subtype.ext (halfEdge_iota_iota Y _), fun e => Subtype.ext (halfEdge_iota_iota Y _)⟩ _ _ fun e => by simp [halfEdge_iota_iota]
theorem two_mul_finrank_flowSpace_add (hc : Y.IsConnectedGraph) : 2 * Module.finrank K (Submodule.span K {a : Y.H → K | Y.HalfEdgeWeightCondition a}) + 2 * Fintype.card Y.V = Fintype.card Y.H + 2 := by
  obtain ⟨P, hP⟩ := exists_halfEdge_orientation Y
  let M : Matrix Y.V {η // P η} K := fun v e => (if Y.s e = v then 1 else 0) - if Y.s (Y.ι e) = v then 1 else 0
  let x : ({η // P η} → K) →ₗ[K] Y.H → K := LinearMap.pi fun η => if h : P η then LinearMap.proj ⟨η, h⟩ else -LinearMap.proj ⟨Y.ι η, (hP η).2 h⟩
  have x1 : ∀ c (e : {η // P η}), x c e = c e := fun c e => by simp [x, e.2]
  have x2 : ∀ c (e : {η // P η}), x c (Y.ι e) = -c e := fun c e => by
    have : ¬ P (Y.ι e) := fun h => (hP _).1 h e.2
    simp [x, this, halfEdge_iota_iota]
  have x3 : ∀ c η, x c (Y.ι η) = -x c η := fun c η => by
    by_cases h : P η
    · rw [x2 c ⟨η, h⟩, x1 c ⟨η, h⟩]
    · have := x2 c ⟨_, (hP η).2 h⟩
      rw [halfEdge_iota_iota] at this
      rw [this, x1 c ⟨_, (hP η).2 h⟩, neg_neg]
  have x4 : ∀ c v, ∑ η with Y.s η = v, x c η = M.mulVec c v := fun c v => by
    rw [Finset.sum_filter, sum_halfEdges_eq_sum_oriented Y hP]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [x1, x2, M]
    split_ifs <;> ring
  have hi : Function.Injective x := fun c d h => funext fun e => by rw [← x1 c, h, x1]
  have e1 : {a : Y.H → K | Y.HalfEdgeWeightCondition a} = (LinearMap.ker M.mulVecLin).map x := by
    ext a
    constructor
    · intro ha
      have : x (fun e => a e) = a := funext fun η => by
        by_cases h : P η
        · exact x1 _ ⟨η, h⟩
        · have := x2 (fun e => a e) ⟨_, (hP η).2 h⟩
          simpa [halfEdge_iota_iota, ha.1 η] using this
      exact ⟨_, funext fun v => by rw [Matrix.mulVecLin_apply, ← x4, this]; exact ha.2 v, this⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨x3 c, fun v => by rw [x4]; exact congrFun hc v⟩
  have e2 : LinearMap.ker M.transpose.mulVecLin = K ∙ (1 : Y.V → K) := by
    have t : ∀ φ e, M.transpose.mulVec φ e = φ (Y.s e) - φ (Y.s (Y.ι e)) := fun φ e => by
      show ∑ v, M v e * φ v = _
      simp only [M, sub_mul, Finset.sum_sub_distrib]
      simp
    ext φ
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      obtain ⟨v⟩ := hc.1
      refine ⟨φ v, funext fun w => ?_⟩
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      refine hc.2 (fun w => φ v = φ w) (fun η h1 => ?_) v w rfl
      by_cases h2 : P η
      · have := (t φ ⟨η, h2⟩).symm.trans (congrFun h _)
        simp only [Pi.zero_apply] at this h1 ⊢
        linear_combination h1 + this
      · have := (t φ ⟨_, (hP η).2 h2⟩).symm.trans (congrFun h _)
        simp only [Pi.zero_apply, halfEdge_iota_iota] at this h1 ⊢
        linear_combination h1 - this
    · rintro ⟨c, rfl⟩
      exact funext fun e => by simp [t]
  have := hc.1
  have r1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
  have r3 : M.transpose.rank = M.rank := Matrix.rank_transpose M
  rw [e2, finrank_span_singleton one_ne_zero] at r2
  have r4 := sum_halfEdges_eq_sum_oriented Y hP fun _ => (1 : ℕ)
  rw [e1, Submodule.span_eq, ← (Submodule.equivMapOfInjective x hi _).finrank_eq]
  simp only [Matrix.rank] at r3
  simp at r1 r2 r4
  omega
theorem flowExistence_proof : FlowExistence := fun Y _ _ => ⟨bridge_iff_forall_flow_eq_zero Y, exists_potential_of_orthogonal_flows Y, two_mul_finrank_flowSpace_add Y⟩
end ProPGrothendieck.NodalCurveReduction
