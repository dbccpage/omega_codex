import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.EdgeOrbit

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open scoped Classical
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {B : Finset K}
abbrev unitDiscTree (c : K) : DiscTree₂ K := { I := Unit, c := fun _ => c, ρ := fun _ => 1, o := (), pa := fun _ => () }
theorem unitDiscTree_spec (hπ : IsResidueMap₂ O π) (hB : ∀ b ∈ B, b ∈ O) (hi : Set.InjOn π B) {c : K} (hc : c ∈ B) : IsTreeOfFinset O π (unitDiscTree c) B := by
  have k0 : ∀ b ∈ B, ¬ In O π (unitDiscTree c) none (some b) := fun b hb h => by
    simp [In, cl, sub_mem (hB b hb) (hB c hc)] at h
  refine ⟨fun _ => ⟨one_ne_zero, hc⟩, fun _ h => (h rfl).elim, fun _ _ _ => rfl, fun b hb j => by simpa [rd] using k0 b hb, fun w b hb b' hb' h h' => ?_⟩
  obtain _ | w := w
  · exact (k0 b hb h).elim
  · have h1 := h.1
    have h2 := h'.1
    simp only [cl, div_one, if_pos (sub_mem (hB b hb) (hB c hc)), if_pos (sub_mem (hB b' hb') (hB c hc))] at h1 h2
    rw [← h2, Option.some.injEq, hπ.sub (hB _ hb) (hB _ hc), hπ.sub (hB _ hb') (hB _ hc), sub_left_inj] at h1
    exact hi hb hb' h1
theorem gaussValuation_change_centre {M : CoordinatisedFunctionField K} {c c' : K} (h : c' - c ∈ O) {R : ValuationSubring M.F} (g : IsGaussValuation₂ O M c 1 R) : IsGaussValuation₂ O M c' 1 R :=
  ⟨g.1, fun b hb => by
    rw [← g.2 _ (add_mem h hb)]
    congr 1
    simp only [map_one, div_one, map_add, map_sub]
    ring⟩
abbrev recentredValuationFamily {M : CoordinatisedFunctionField K} (Φ : Fa O π M (fun _ : Unit => 0) fun _ => 1) {c : K} (hc : c ∈ O) (h0 : π c = 0) : Fa O π M (unitDiscTree c).c (unitDiscTree c).ρ :=
  { V := Φ.V, i := Φ.i, R := Φ.R, F := Φ.F, r := Φ.r, rs := Φ.rs, cs := Φ.cs
    ga := fun v => gaussValuation_change_centre (by simpa using hc) (Φ.ga v)
    tx := fun v => by
      have x := Φ.tx v
      have y := (Φ.ga v).2 0 O.zero_mem
      simp only [map_one, div_one, map_zero, sub_zero] at x y ⊢
      rw [(Φ.rs v).sub (((Φ.R v).valuation_le_one_iff _).1 y.le) (((Φ.ga v).1 c).2 hc), x, Φ.cs v c hc, h0, map_zero, sub_zero]
    all := fun j S g => Φ.all j S (gaussValuation_change_centre (by simpa using hc) g) }
end
theorem le_V1 : ProPGrothendieck.SurfaceActionWeightCriterion.G0 → ProPGrothendieck.SurfaceActionWeightCriterion.V1 := by
  rintro ⟨hN, -, -, h2, hR, hC, hK, hO⟩ K _ _ _ k _ _ _ O π hπ M B Φ hB hi hE
  obtain ⟨c, hc, h0, hi'⟩ : ∃ c ∈ O, π c = 0 ∧ Set.InjOn π (insert c B : Finset K) := by
    by_cases h : ∃ b ∈ B, π b = 0
    · obtain ⟨b, hb, e⟩ := h
      exact ⟨b, hB b hb, e, by rwa [Finset.insert_eq_of_mem hb]⟩
    · refine ⟨0, O.zero_mem, hπ.zero, ?_⟩
      rw [Finset.coe_insert, Set.injOn_insert fun m => h ⟨0, m, hπ.zero⟩, hπ.zero]
      exact ⟨hi, h⟩
  have hB' : ∀ b ∈ insert c B, b ∈ O := fun b hb => (Finset.mem_insert.1 hb).elim (fun e => e ▸ hc) (hB b)
  have hT := unitDiscTree_spec hπ hB' hi' (Finset.mem_insert_self c B)
  have hE' : M.IsEtaleOutside (insert c B) := fun P h => hE P ⟨h.1, fun m => h.2 (Finset.mem_insert_of_mem m)⟩
  have na : ∀ w, ¬ IsAnnulusDirection π (unitDiscTree c) w := fun w ⟨_, h, _⟩ => h rfl
  have s : Subsingleton Φ.V := ⟨fun v w => hO K k O π hπ _ _ M (recentredValuationFamily Φ hc h0) hT hE' (v = ·)
    (fun δ ε h e => by rw [partner_eq_self_of_not_annulus _ hK hπ hT hE' (na _) h]; exact e) v w rfl⟩
  refine ⟨s, fun v => ⟨?_, ?_, fun P hP => ?_⟩⟩
  · rw [← (h2 K k O π hπ M _ _ _ Φ (fun _ => one_ne_zero) ()).1, Finset.sum_filter, Fintype.sum_subsingleton _ v]
    simp
  · have := (hK K k O π hπ _ _ M (recentredValuationFamily Φ hc h0) hT hE').2.2
    rw [Fintype.sum_subsingleton _ v] at this
    simp only [na, Set.ofPred_false, Set.ncard_empty] at this
    omega
  · refine ramificationIndex_eq_one_away_from_nodes (recentredValuationFamily Φ hc h0) hN hR hC hK hπ hT hE' ⟨v, P⟩ ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨hP.1, rfl⟩) (na _) fun b hb _ y => hP.2 ?_
    rw [← y, div_one, hπ.sub (hB' b hb) hc, h0, sub_zero]
    rcases Finset.mem_insert.1 hb with rfl | m
    · simp [h0]
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)
end ProPGrothendieck.SurfaceActionWeightCriterion
