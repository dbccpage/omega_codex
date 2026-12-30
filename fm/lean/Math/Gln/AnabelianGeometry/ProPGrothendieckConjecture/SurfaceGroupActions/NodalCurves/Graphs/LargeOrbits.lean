import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {Y : GenusWeightedGraph} {Γ : Type} [Group Γ] [Finite Γ] {A : Y.Ac Γ} {G : Subgroup Γ} {Z : GenusWeightedGraph} {q : Y.V → Z.V} {r : Y.H → Z.H}

theorem big_orb (hw : GenusWeightedGraph.IsGraphQuotient A G Z q r) (w : Z.V) :
    ∑ v with q v = w, {γ ∈ G | A.V γ v = v}.ncard = Nat.card G := by
  obtain ⟨u, rfl⟩ := hw.sq.1 w
  have := Fintype.ofFinite Γ
  have h1 : Nat.card G = (Finset.univ.filter (· ∈ G)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun γ => A.V γ u) (t := Finset.univ.filter (q · = q u))]
  · refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨δ, hδ, rfl⟩ := (hw.sq.2 u v).1 (Finset.mem_filter.1 hv).2.symm
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (mul_left_injective δ)]
    congr 1
    ext γ
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
      exact ⟨G.mul_mem h2 hδ, by rw [map_mul, Equiv.Perm.mul_apply, h3]⟩
    · rintro ⟨h2, h3⟩
      refine ⟨γ * δ⁻¹, ⟨G.mul_mem h2 (G.inv_mem hδ), ?_⟩, by simp⟩
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, h3]
  · intro γ hγ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hγ ⊢
    exact ((hw.sq.2 _ _).2 ⟨γ, hγ, rfl⟩).symm

theorem big_split (Y : GenusWeightedGraph) (v : Y.V) : Y.dg v = Y.dp v + {η | Y.s η = v ∧ Y.Br η}.ncard := by
  have : {η | Y.s η = v} = {η | Y.s η = v ∧ ¬ Y.Br η} ∪ {η | Y.s η = v ∧ Y.Br η} := by
    ext η; simp only [Set.mem_setOf_eq, Set.mem_union]; tauto
  rw [GenusWeightedGraph.dg, GenusWeightedGraph.dp, this, Set.ncard_union_eq (Set.disjoint_left.2 fun _ h h' => h.2 h'.2) (Set.toFinite _) (Set.toFinite _)]
  push_cast; ring

theorem ncard_branches_le_stabiliser_mul (hw : GenusWeightedGraph.IsGraphQuotient A G Z q r) (hb : ∀ η, Y.Br η → Z.Br (r η)) (v : Y.V) :
    {η | Y.s η = v ∧ Y.Br η}.ncard ≤ {γ ∈ G | A.V γ v = v}.ncard * {θ | Z.s θ = q v ∧ Z.Br θ}.ncard := by
  rw [Set.ncard_eq_toFinset_card' {η | Y.s η = v ∧ Y.Br η}, Set.ncard_eq_toFinset_card' {θ | Z.s θ = q v ∧ Z.Br θ}]
  refine Finset.card_le_mul_card_image_of_maps_to (f := r) ?_ _ ?_
  · intro η hη
    simp only [Set.mem_toFinset, Set.mem_setOf_eq] at hη ⊢
    exact ⟨by rw [(hw.s η).1, hη.1], hb η hη.2⟩
  · intro θ _
    rcases Finset.eq_empty_or_nonempty (Finset.filter (fun x => r x = θ) {η | Y.s η = v ∧ Y.Br η}.toFinset) with h | ⟨η, hη⟩
    · rw [h]; simp
    · rw [← Set.ncard_coe_finset]
      refine le_trans (Set.ncard_le_ncard (t := (fun γ => A.H γ η) '' {γ ∈ G | A.V γ v = v}) ?_ (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_toFinset, Set.mem_setOf_eq] at hx hη
      obtain ⟨γ, h1, h2⟩ := (hw.sr.2 η x).1 (hη.2.trans hx.2.symm)
      refine ⟨γ, ⟨h1, ?_⟩, h2⟩
      have := A.s γ η
      rw [h2, hx.1.1, hη.1.1] at this
      exact this.symm

theorem big_le (hw : GenusWeightedGraph.IsGraphQuotient A G Z q r) (hb : ∀ η, Y.Br η → Z.Br (r η)) (v : Y.V) :
    {γ ∈ G | A.V γ v = v}.ncard * Z.dp (q v) ≤ Y.dp v := by
  have h1 := hw.hu v
  have h2 : (_ : ℤ) ≤ _ := Int.ofNat_le.2 (ncard_branches_le_stabiliser_mul hw hb v)
  rw [big_split, big_split, mul_add] at h1
  push_cast at h2
  linarith

theorem big_three {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hP : IsPGroup p Γ) (v : Y.V) (γ : Γ) (hγ : γ ∈ G) (h1 : γ ≠ 1) (hv : A.V γ v = v) :
    3 ≤ {γ ∈ G | A.V γ v = v}.ncard := by
  have h3 : γ * γ ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := hP γ
    obtain ⟨m, hm⟩ := (hp.odd_of_ne_two h2).pow (n := k)
    rw [hm, pow_succ, pow_mul, pow_two, h, one_pow, one_mul] at hk
    exact h1 hk
  refine (Set.two_lt_ncard (Set.toFinite _)).2 ⟨1, ⟨G.one_mem, by simp⟩, γ, ⟨hγ, hv⟩, γ * γ, ⟨G.mul_mem hγ hγ, ?_⟩, h1.symm, h3.symm, ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, hv, hv]
  · simpa using h1
end

theorem big_of_sum_cov : GraphSumStatement → CoveringStatement₂ → LargenessStatement := by
  intro hS hC p Y Γ _ _ A G Z q r hp h2 hP hc hw s1 hq hq' he v hv
  obtain ⟨hc', hE, hb⟩ := hC p Y Γ A G Z q r hp h2 hP hc hw
  have he' : 0 < Z.eu := by
    rw [hE] at he
    exact pos_of_mul_pos_right he (Nat.cast_nonneg _)
  have h3 := ((hS Y).2 hc hq he).1
  have h4 := ((hS Z).2 hc' hq' he').1
  have h5 : ∑ v, (if Z.GraphVertexCondition (q v) then ({γ ∈ G | A.V γ v = v}.ncard * Z.dp (q v) : ℤ) else 0) = ∑ v, if Y.GraphVertexCondition v then Y.dp v else 0 := by
    rw [← Finset.sum_filter Y.GraphVertexCondition, h3, hE, ← h4, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ q]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← big_orb hw w]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.1 hu).2]
    split_ifs <;> simp
  rw [Finset.sum_eq_sum_iff_of_le] at h5
  · have h6 := h5 v (Finset.mem_univ _)
    rw [if_pos (((hS Y).1 v).2 hv.le)] at h6
    split_ifs at h6 with h7
    · obtain ⟨γ, g1, g2, g3⟩ := s1 v h7
      have h8 : ((3 : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 (big_three hp h2 hP v γ g1 g2 g3)
      rw [← h6] at hv ⊢
      have h9 := pos_of_mul_pos_right hv (Nat.cast_nonneg _)
      push_cast at h8
      nlinarith
    · omega
  · intro u _
    have h6 := big_le hw hb u
    split_ifs with h7 h8 h8
    · exact h6
    · exact (h8 (((hS Y).1 u).2 (le_trans (mul_nonneg (Nat.cast_nonneg _) (((hS Z).1 _).1 h7)) h6))).elim
    · exact ((hS Y).1 u).1 h8
    · exact le_rfl
end ProPGrothendieck.NodalCurveReduction
