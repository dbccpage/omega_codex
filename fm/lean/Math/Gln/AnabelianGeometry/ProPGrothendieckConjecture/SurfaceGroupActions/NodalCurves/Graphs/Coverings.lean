import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem cov_conj {X Γ : Type} [Group Γ] (f : Γ →* Equiv.Perm X) (G : Subgroup Γ) {x0 x : X} {g : Γ}
    (hg : g ∈ G) (hx : f g x0 = x) :
    {γ ∈ G | f γ x0 = x}.ncard = {γ ∈ G | f γ x = x}.ncard := by
  have e : {γ ∈ G | f γ x0 = x} = (fun δ => δ * g) '' {γ ∈ G | f γ x = x} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hγ, h⟩
      have hi : (f g)⁻¹ x = x0 := by rw [← hx]; simp
      refine ⟨γ * g⁻¹, ⟨G.mul_mem hγ (G.inv_mem hg), ?_⟩, by group⟩
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, hi, h]
    · rintro ⟨δ, ⟨hδ, h⟩, rfl⟩
      refine ⟨G.mul_mem hδ hg, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hx, h]
  rw [e, Set.ncard_image_of_injective _ (mul_left_injective g)]

theorem cov_fin {Γ : Type} [Group Γ] [Fintype Γ] (G : Subgroup Γ) (P : Γ → Prop) :
    {γ ∈ G | P γ}.ncard = (Finset.univ.filter fun γ => γ ∈ G ∧ P γ).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext γ
  simp

theorem cov_cnt {X Γ : Type} [Group Γ] [Finite Γ] [Fintype X] (f : Γ →* Equiv.Perm X) (G : Subgroup Γ) (x0 : X)
    (T : Finset X) (hT : ∀ x ∈ T, ∃ γ ∈ G, f γ x0 = x) :
    ∑ x ∈ T, {γ ∈ G | f γ x = x}.ncard = {γ ∈ G | f γ x0 ∈ T}.ncard := by
  have := Fintype.ofFinite Γ
  have h1 : ∀ x ∈ T, {γ ∈ G | f γ x = x}.ncard = {γ ∈ G | f γ x0 = x}.ncard := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := hT x hx
    exact (cov_conj f G hg hgx).symm
  rw [Finset.sum_congr rfl h1, cov_fin]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun γ => f γ x0) (t := T)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [cov_fin]
    refine congrArg Finset.card ?_
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro γ hγ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hγ
    exact hγ.2

theorem cov_sum {X W Γ : Type} [Group Γ] [Finite Γ] [Fintype X] [Fintype W] (f : Γ →* Equiv.Perm X)
    (G : Subgroup Γ) (q : X → W) (hq : q.Surjective ∧ ∀ v w, q v = q w ↔ ∃ γ ∈ G, f γ v = w) (c : W → ℤ) :
    ∑ v, ({γ ∈ G | f γ v = v}.ncard : ℤ) * c (q v) = Nat.card G * ∑ w, c w := by
  rw [← Finset.sum_fiberwise Finset.univ q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  obtain ⟨v0, rfl⟩ := hq.1 w
  have hT : ∀ x ∈ Finset.univ.filter (fun v => q v = q v0), ∃ γ ∈ G, f γ v0 = x := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (hq.2 v0 x).1 hx.symm
  have hc := cov_cnt f G v0 _ hT
  have hall : {γ ∈ G | f γ v0 ∈ Finset.univ.filter (fun v => q v = q v0)} = (G : Set Γ) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, ((hq.2 v0 _).2 ⟨γ, h, rfl⟩).symm⟩⟩
  rw [hall, ← Nat.card_coe_set_eq] at hc
  have e : ∑ x ∈ Finset.univ.filter (fun v => q v = q v0), ({γ ∈ G | f γ x = x}.ncard : ℤ) * c (q x) =
      (∑ x ∈ Finset.univ.filter (fun v => q v = q v0), ({γ ∈ G | f γ x = x}.ncard : ℤ)) * c (q v0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  rw [e, ← Nat.cast_sum, hc]
  rfl

theorem connected_of_graphCovering {Y Z : GenusWeightedGraph} {Γ : Type} [Group Γ] {A : Y.Ac Γ} {G : Subgroup Γ} {q : Y.V → Z.V} {r : Y.H → Z.H}
    (hY : Y.IsConnectedGraph) (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) : Z.IsConnectedGraph := by
  refine ⟨⟨q (Classical.choice hY.1)⟩, fun φ hφ v w hv => ?_⟩
  obtain ⟨v', rfl⟩ := hC.sq.1 v
  obtain ⟨w', rfl⟩ := hC.sq.1 w
  refine hY.2 (fun x => φ (q x)) (fun η h => ?_) v' w' hv
  have := hφ (r η)
  rw [(hC.s η).1, (hC.s η).2, (hC.s (Y.ι η)).1] at this
  exact this h

theorem euler_eq_card_mul_of_graphCovering {Y Z : GenusWeightedGraph} {Γ : Type} [Group Γ] [Finite Γ] {A : Y.Ac Γ} {G : Subgroup Γ} {q : Y.V → Z.V} {r : Y.H → Z.H}
    (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) : Y.eu = Nat.card G * Z.eu := by
  unfold GenusWeightedGraph.eu
  simp_rw [hC.hu]
  exact cov_sum A.V G q hC.sq Z.dg

theorem cov_loc {Y Z : GenusWeightedGraph} {Γ : Type} [Group Γ] [Finite Γ] {A : Y.Ac Γ} {G : Subgroup Γ} {q : Y.V → Z.V} {r : Y.H → Z.H}
    (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) (v : Y.V) (ζ : Z.H) (hζ : Z.s ζ = q v) :
    ∑ θ ∈ Finset.univ.filter (fun θ => Y.s θ = v ∧ r θ = ζ), {γ ∈ G | A.H γ θ = θ}.ncard =
      {γ ∈ G | A.V γ v = v}.ncard := by
  obtain ⟨θ0, h0⟩ := hC.sr.1 ζ
  have hq : q (Y.s θ0) = q v := by rw [← (hC.s θ0).1, h0, hζ]
  obtain ⟨g, hg, hgv⟩ := (hC.sq.2 _ _).1 hq
  have hs1 : Y.s (A.H g θ0) = v := by rw [A.s, hgv]
  have hr1 : r (A.H g θ0) = ζ := by rw [← h0]; exact ((hC.sr.2 θ0 _).2 ⟨g, hg, rfl⟩).symm
  have hT : ∀ θ ∈ Finset.univ.filter (fun θ => Y.s θ = v ∧ r θ = ζ), ∃ γ ∈ G, A.H γ (A.H g θ0) = θ := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    exact (hC.sr.2 _ _).1 (hr1.trans hθ.2.symm)
  rw [cov_cnt A.H G _ _ hT]
  congr 1
  ext γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, _⟩
    refine ⟨h1, ?_⟩
    rw [A.s, hs1] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by rw [A.s, hs1, h2], ?_⟩
    rw [← hr1]
    exact ((hC.sr.2 _ _).2 ⟨γ, h1, rfl⟩).symm

theorem bridge_map_of_graphCovering (hF : FlowExistence) {Y Z : GenusWeightedGraph} {Γ : Type} [Group Γ] [Finite Γ] {A : Y.Ac Γ} {G : Subgroup Γ}
    {q : Y.V → Z.V} {r : Y.H → Z.H} (hC : GenusWeightedGraph.IsGraphQuotient A G Z q r) (η : Y.H) (hη : Y.Br η) : Z.Br (r η) := by
  by_contra hZ
  rw [(hF Z ℚ).1] at hZ
  push Not at hZ
  obtain ⟨a, ha, haη⟩ := hZ
  have hn : ∀ θ, {γ ∈ G | A.H γ (Y.ι θ) = Y.ι θ} = {γ ∈ G | A.H γ θ = θ} := by
    intro θ
    ext γ
    simp only [Set.mem_ofPred_eq]
    rw [← A.ι]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := congrArg Y.ι h2
      rwa [(Y.inv _).1, (Y.inv _).1] at this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2]⟩
  have hpos : ∀ θ, 0 < {γ ∈ G | A.H γ θ = θ}.ncard := by
    intro θ
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨1, G.one_mem, by simp⟩
  have hb : Y.HalfEdgeWeightCondition (fun θ => a (r θ) * ({γ ∈ G | A.H γ θ = θ}.ncard : ℚ)) := by
    refine ⟨fun θ => ?_, fun v => ?_⟩
    · simp only
      rw [hn, ← (hC.s θ).2, ha.1]
      ring
    · rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ.filter (fun ζ => Z.s ζ = q v))]
      · have e : ∀ ζ ∈ Finset.univ.filter (fun ζ => Z.s ζ = q v),
            ∑ θ ∈ Finset.univ.filter (fun θ => Y.s θ = v) with r θ = ζ,
              a (r θ) * ({γ ∈ G | A.H γ θ = θ}.ncard : ℚ) = ({γ ∈ G | A.V γ v = v}.ncard : ℚ) * a ζ := by
          intro ζ hζ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ
          have e2 : Finset.filter (fun θ => r θ = ζ) (Finset.univ.filter (fun θ => Y.s θ = v)) =
              Finset.univ.filter (fun θ => Y.s θ = v ∧ r θ = ζ) := by
            ext θ
            simp
          rw [e2, ← cov_loc hC v ζ hζ, Nat.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro θ hθ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
          rw [hθ.2]
          ring
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ha.2, mul_zero]
      · intro θ hθ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
        rw [(hC.s θ).1, hθ]
  have h0 := ((hF Y ℚ).1 η).1 hη _ hb
  rcases mul_eq_zero.1 h0 with h | h
  · exact haη h
  · have := hpos η
    exact absurd h (by positivity)

theorem cov_of_flowExistence : FlowExistence → CoveringStatement₂ := by
  intro hF p Y Γ _ _ A G Z q r _ _ _ hY hC
  exact ⟨connected_of_graphCovering hY hC, euler_eq_card_mul_of_graphCovering hC, bridge_map_of_graphCovering hF hC⟩
