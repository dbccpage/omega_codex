import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

def isOnlyLeavingHalfEdge (Y : GenusWeightedGraph) (A : Set Y.V) (η : Y.H) : Prop := ∀ θ, (Y.s θ ∈ A ∧ Y.s (Y.ι θ) ∉ A) ↔ θ = η

theorem isOnlyLeavingHalfEdge_compl {Y : GenusWeightedGraph} {A : Set Y.V} {η : Y.H} (h : isOnlyLeavingHalfEdge Y A η) : isOnlyLeavingHalfEdge Y Aᶜ (Y.ι η) := by
  intro θ
  have h1 := h (Y.ι θ)
  rw [(Y.inv θ).1] at h1
  simp only [Set.mem_compl_iff, not_not]
  constructor
  · intro h2
    rw [← h1.1 ⟨h2.2, h2.1⟩, (Y.inv θ).1]
  · rintro rfl
    have := h1.2 (Y.inv η).1
    exact ⟨this.2, this.1⟩

theorem br_of_br_iota {Y : GenusWeightedGraph} {η : Y.H} (h : Y.Br (Y.ι η)) : Y.Br η := by
  obtain ⟨A, hA⟩ := h
  have := isOnlyLeavingHalfEdge_compl (Y := Y) (A := A) hA
  rw [(Y.inv η).1] at this
  exact ⟨_, this⟩

theorem exists_halfEdge_leaving_of_connected {Y : GenusWeightedGraph} (hY : Y.IsConnectedGraph) (S : Set Y.V) {v w : Y.V} (hv : v ∈ S) (hw : w ∉ S) :
    ∃ θ, Y.s θ ∈ S ∧ Y.s (Y.ι θ) ∉ S := by
  by_contra h
  push Not at h
  exact hw (hY.2 (· ∈ S) h v w hv)

theorem onlyLeavingHalfEdge_eq_of_source_mem {Y : GenusWeightedGraph} (hY : Y.IsConnectedGraph) {A B : Set Y.V} {η ζ : Y.H} (hA : isOnlyLeavingHalfEdge Y A η) (hB : isOnlyLeavingHalfEdge Y B ζ)
    (hs : Y.s η ∈ B) {v w : Y.V} (h1 : v ∈ A) (h2 : v ∉ B) (h3 : w ∉ A) (h4 : w ∉ B) : η = ζ := by
  by_contra hne
  have h5 : Y.s (Y.ι η) ∈ B := by
    by_contra h
    exact hne ((hB η).1 ⟨hs, h⟩)
  obtain ⟨θ, a1, a2⟩ := exists_halfEdge_leaving_of_connected hY (A ∩ Bᶜ) (v := v) (w := w) ⟨h1, h2⟩ (fun h => h3 h.1)
  obtain ⟨ξ, b1, b2⟩ := exists_halfEdge_leaving_of_connected hY (Aᶜ ∩ Bᶜ) (v := w) (w := v) ⟨h3, h4⟩ (fun h => h.1 h1)
  have e1 : θ = Y.ι ζ := by
    by_cases h : Y.s (Y.ι θ) ∈ A
    · exact (isOnlyLeavingHalfEdge_compl hB θ).1 ⟨a1.2, fun h' => a2 ⟨h, h'⟩⟩
    · obtain rfl := (hA θ).1 ⟨a1.1, h⟩
      exact (a1.2 hs).elim
  have e2 : ξ = Y.ι ζ := by
    by_cases h : Y.s (Y.ι ξ) ∈ Aᶜ
    · exact (isOnlyLeavingHalfEdge_compl hB ξ).1 ⟨b1.2, fun h' => b2 ⟨h, h'⟩⟩
    · obtain rfl := (isOnlyLeavingHalfEdge_compl hA ξ).1 ⟨b1.1, h⟩
      exact (b1.2 h5).elim
  rw [e1] at a1
  rw [e2] at b1
  exact b1.1 a1.1

theorem onlyLeavingHalfEdge_eq_of_ncard_eq {Y : GenusWeightedGraph} (hY : Y.IsConnectedGraph) {A B : Set Y.V} {η ζ : Y.H} (hA : isOnlyLeavingHalfEdge Y A η) (hB : isOnlyLeavingHalfEdge Y B ζ)
    (hc : A.ncard = B.ncard) (hs : A.ncard ≤ Aᶜ.ncard) {u : Y.V} (uA : u ∈ A) (uB : u ∈ B) : η = ζ := by
  by_cases e : A = B
  · subst e
    exact (hB η).1 ((hA η).2 rfl)
  obtain ⟨v, v1, v2⟩ : ∃ v ∈ A, v ∉ B := by
    by_contra h
    push Not at h
    exact e (Set.eq_of_subset_of_ncard_le h hc.ge)
  obtain ⟨v', v3, v4⟩ : ∃ v ∈ B, v ∉ A := by
    by_contra h
    push Not at h
    exact e (Set.eq_of_subset_of_ncard_le h hc.le).symm
  obtain ⟨w, w1, w2⟩ : ∃ w ∉ A, w ∉ B := by
    by_contra h
    push Not at h
    have : Aᶜ = B := Set.eq_of_subset_of_ncard_le h (hc ▸ hs)
    rw [← this] at uB
    exact uB uA
  obtain ⟨θ, a1, a2⟩ := exists_halfEdge_leaving_of_connected hY (A ∩ B) (v := u) (w := w) ⟨uA, uB⟩ (fun h => w1 h.1)
  by_cases h : Y.s (Y.ι θ) ∈ A
  · obtain rfl := (hB θ).1 ⟨a1.2, fun h' => a2 ⟨h, h'⟩⟩
    exact (onlyLeavingHalfEdge_eq_of_source_mem hY hB hA a1.1 v3 v4 w2 w1).symm
  · obtain rfl := (hA θ).1 ⟨a1.1, h⟩
    exact onlyLeavingHalfEdge_eq_of_source_mem hY hA hB a1.2 v1 v2 w1 w2

theorem isOnlyLeavingHalfEdge_image_action {Y : GenusWeightedGraph} {Γ : Type} [Group Γ] (M : Y.Ac Γ) (γ : Γ) {A : Set Y.V} {η : Y.H} (hA : isOnlyLeavingHalfEdge Y A η) :
    isOnlyLeavingHalfEdge Y (M.V γ '' A) (M.H γ η) := by
  intro θ
  obtain ⟨θ, rfl⟩ := (M.H γ).surjective θ
  rw [M.ι, M.s, M.s, (M.V γ).injective.mem_set_image, (M.V γ).injective.mem_set_image, (M.H γ).injective.eq_iff]
  exact hA θ

theorem cutEdge_glue {Y : GenusWeightedGraph} (hY : Y.IsConnectedGraph)
    (h : ∀ A η, isOnlyLeavingHalfEdge Y A η → ∀ v w, Y.GraphVertexCondition v → Y.GraphVertexCondition w → (v ∈ A ↔ w ∈ A)) : Y.IsConnectedWithoutBridges := by
  intro φ hφ v w hv hw h0
  let f : Y.V → ℤ := fun u => if φ u then 1 else 0
  let c : Y.H → ℤ := fun e => f (Y.s e) - f (Y.s (Y.ι e))
  have hA : ∀ e, ∃ A, c e = 0 ∨ isOnlyLeavingHalfEdge Y A e := by
    intro e
    by_cases hb : Y.Br e
    · obtain ⟨A, hA⟩ := hb
      exact ⟨A, Or.inr hA⟩
    · refine ⟨∅, Or.inl ?_⟩
      have h1 := hφ e hb
      have h2 := hφ (Y.ι e) (fun h => hb (br_of_br_iota h))
      rw [(Y.inv e).1] at h2
      have : φ (Y.s e) ↔ φ (Y.s (Y.ι e)) := ⟨h1, h2⟩
      simp [c, f, this]
  choose A hA using hA
  let t : Y.H → Y.V → ℤ := fun e u => if u ∈ A e then c e else 0
  let F : Y.V → ℤ := fun u => 2 * f u - ∑ e, t e u
  have ht : ∀ θ e, t e (Y.s θ) - t e (Y.s (Y.ι θ)) = (if θ = e then c e else 0) - if Y.ι θ = e then c e else 0 := by
    intro θ e
    rcases hA e with h1 | h1
    · simp [t, h1]
    · have h2 := h1 θ
      have h3 := h1 (Y.ι θ)
      rw [(Y.inv θ).1] at h3
      simp only [t, ← h2, ← h3]
      by_cases a : Y.s θ ∈ A e <;> by_cases b : Y.s (Y.ι θ) ∈ A e <;> simp [a, b]
  have hF : ∀ θ, F (Y.s (Y.ι θ)) = F (Y.s θ) := by
    intro θ
    have h1 : ∑ e, (t e (Y.s θ) - t e (Y.s (Y.ι θ))) = c θ - c (Y.ι θ) := by
      simp only [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_sub_distrib] at h1
    simp only [c, (Y.inv θ).1] at h1
    simp only [F]
    linarith
  have h1 : F w = F v := hY.2 (fun u => F u = F v) (fun θ h => (hF θ).trans h) v w rfl
  have h2 : ∑ e, t e w = ∑ e, t e v := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hA e with h1 | h1
    · simp [t, h1]
    · simp only [t, h _ _ h1 v w hv hw]
  simp only [F, h2] at h1
  by_contra h3
  simp only [f, h0, h3, if_true, if_false] at h1
  omega

theorem not_lv_of_isOnlyLeavingHalfEdge {Y Z : GenusWeightedGraph} {Γ : Type} [Group Γ] {M : Y.Ac Γ} {G : Subgroup Γ} {q : Y.V → Z.V} {r : Y.H → Z.H}
    (hw : GenusWeightedGraph.IsGraphQuotient M G Z q r) (s1 : GenusWeightedGraph.S1 M G Z q) {A : Set Y.V} {η : Y.H} (hA : isOnlyLeavingHalfEdge Y A η)
    (hf : ∀ γ ∈ G, ∀ v ∈ A, M.V γ v ∈ A → γ = 1) : ∀ v ∈ A, ¬ Y.GraphVertexCondition v := by
  have key : ∀ θ C, Y.s θ ∈ A → isOnlyLeavingHalfEdge Z C (r θ) → q (Y.s η) ∉ C → Y.Br θ := by
    intro θ C h1 hC h2
    refine ⟨A ∩ q ⁻¹' C, fun ξ => ⟨fun ⟨a1, a2⟩ => ?_, ?_⟩⟩
    · by_cases h : Y.s (Y.ι ξ) ∈ A
      · have e : r ξ = r θ := by
          apply (hC _).1
          rw [(hw.s ξ).1, (hw.s ξ).2, (hw.s _).1]
          exact ⟨a1.2, fun h' => a2 ⟨h, h'⟩⟩
        obtain ⟨γ, g1, g2⟩ := (hw.sr.2 _ _).1 e
        have : γ = 1 := hf γ g1 _ a1.1 (by rw [← M.s, g2]; exact h1)
        subst this
        simpa using g2
      · obtain rfl := (hA ξ).1 ⟨a1.1, h⟩
        exact (h2 a1.2).elim
    · rintro rfl
      have := (hC _).2 rfl
      rw [(hw.s ξ).1, (hw.s ξ).2, (hw.s _).1] at this
      exact ⟨⟨h1, this.1⟩, fun h => this.2 h.2⟩
  intro v hv hL
  have hZ : ¬ Z.GraphVertexCondition (q v) := by
    intro h
    obtain ⟨γ, g1, g2, g3⟩ := s1 v h
    exact g2 (hf γ g1 v hv (by rw [g3]; exact hv))
  rcases hL with hL | ⟨θ, rfl, hθ⟩
  · have h1 := hw.hu v
    have h2 : {γ ∈ G | M.V γ v = v} = {1} := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g1, g3⟩
        exact hf γ g1 v hv (by rw [g3]; exact hv)
      · rintro rfl
        exact ⟨G.one_mem, by simp⟩
    have h3 : Z.g (q v) = 0 := by
      by_contra h
      exact hZ (Or.inl (Nat.pos_of_ne_zero h))
    have h4 : {θ | Z.s θ = q v}.ncard ≤ {θ | Y.s θ = v}.ncard := by
      refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_image_le (f := r))
      intro ζ hζ
      obtain ⟨θ, rfl⟩ := hw.sr.1 ζ
      have h5 : q (Y.s θ) = q v := (hw.s θ).1.symm.trans hζ
      obtain ⟨γ, g1, g2⟩ := (hw.sq.2 _ _).1 h5
      exact ⟨M.H γ θ, (M.s γ θ).trans g2, ((hw.sr.2 _ _).2 ⟨γ, g1, rfl⟩).symm⟩
    rw [h2, Set.ncard_singleton] at h1
    simp only [GenusWeightedGraph.dg, h3] at h1
    omega
  · apply hθ
    by_cases h : Y.s (Y.ι θ) ∈ A
    · have hb : Z.Br (r θ) := by
        by_contra hb
        exact hZ (Or.inr ⟨r θ, (hw.s θ).1, hb⟩)
      obtain ⟨C, hC⟩ := hb
      by_cases h2 : q (Y.s η) ∈ C
      · refine br_of_br_iota (key _ Cᶜ h ?_ (fun h => h h2))
        rw [← (hw.s θ).2]
        exact isOnlyLeavingHalfEdge_compl hC
      · exact key θ C hv hC h2
    · exact ⟨A, (hA θ).1 ⟨hv, h⟩ ▸ hA⟩

theorem cpl_of_flowExistence_cov : FlowExistence → CoveringStatement₂ → AuxiliaryGraphStatement := by
  intro _ hc p Y Γ _ _ M G Z q r pp p2 hP hY hw s1 s2
  obtain ⟨-, -, hb⟩ := hc p Y Γ M G Z q r pp p2 hP hY hw
  have main : ∀ A η, isOnlyLeavingHalfEdge Y A η → A.ncard ≤ Aᶜ.ncard → ∀ v ∈ A, ¬ Y.GraphVertexCondition v := by
    intro A η hA hs
    refine not_lv_of_isOnlyLeavingHalfEdge hw s1 hA fun γ g1 v hv hv' => s2 η (hb η ⟨A, hA⟩) γ g1 ?_
    exact (onlyLeavingHalfEdge_eq_of_ncard_eq hY hA (isOnlyLeavingHalfEdge_image_action M γ hA) (Set.ncard_image_of_injective _ (M.V γ).injective).symm hs hv' ⟨v, hv, rfl⟩).symm
  refine cutEdge_glue hY fun A η hA v w hv hw => ?_
  rcases le_total A.ncard Aᶜ.ncard with h | h
  · exact iff_of_false (fun h' => main A η hA h v h' hv) (fun h' => main A η hA h w h' hw)
  · have := main Aᶜ _ (isOnlyLeavingHalfEdge_compl hA) (by rwa [compl_compl])
    exact iff_of_true (by_contra fun h' => this v h' hv) (by_contra fun h' => this w h' hw)
end ProPGrothendieck.NodalCurveReduction
