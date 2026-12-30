import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.GroupAverage

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {A : Cu X Q} {N : OpenSubgroup Q}
  {Γ : Subgroup X.Au} {f b b' : X.Ω} {V V' W : A.P} {ρ : Qb p} (hp : p ≠ 2)
include hp
theorem mv_J (co : RestrictionCompositionFormRules) : ∃ J : Subgroup X.Au, (J : Set _) = A.LayerAutomorphismSet N.toSubgroup ∧ IsUnramifiedContinuousRep X A.t A.B J (n := 0) 1 ∧ J ≤ X.PointwiseFixingSubgroup {A.t} := by
  obtain ⟨J, a, -, c⟩ := (co p X hp _ _ _ Q _ A.mp N).1
  have := c Q id continuousOn_id fun _ _ _ _ => rfl
  exact ⟨J, Set.ext a, this.rc, this.ft⟩
theorem mv_sh (co : RestrictionCompositionFormRules) (V : A.P) : ∃ ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b := by
  obtain ⟨J, a, b, c⟩ := mv_J (A := A) (N := N) hp co
  unfold Cu.LayerPlaceCondition
  exact a ▸ ((padicSimpson_areEdgeRepresentatives p X hp).2.1 _ _ J 0 1 b c).1 V V.2
theorem mv_lip (co : RestrictionCompositionFormRules) (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (l : A.Lw N.toSubgroup f) {ε : ℝ} (e : 0 < ε) :
    ∃ η > 0, ∀ W, A.IsNearbyPlace V ρ b W → ‖X.ev W A.t - X.ev V A.t‖ ≤ η → ‖X.ev W f - X.ev V f‖ ≤ ε := by
  obtain ⟨J, a, rc, ft⟩ := mv_J (A := A) (N := N) hp co
  have h' : IsSheetOverDisc X A.t A.B J V ρ b := a ▸ h
  have m : ∀ W ∈ X.PP A.t A.Bᶜ, f - X.c (X.ev V f) ∈ W := fun W w => sub_mem (l.2.1 ⟨W, w⟩) (c_mem_valuationSubring w.1 _)
  have j : ∀ s ∈ J, s (f - X.c (X.ev V f)) = f - X.c (X.ev V f) := fun s k => by rw [map_sub, l.1 s (a.le k), (mem_Fx_insert_Cs_iff.1 (re_le rc ft k)).2]
  obtain ⟨M, hM⟩ := taylorPoly_bd hp rc ft h' m
  have Z := ze_holds₂ p X hp _ _ J V ρ b _ M 1 rc ft h' j m hM (by simpa using valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp rc ft V.2 j (valuation_sub_placeValue_lt_one V.2.1 (l.2.1 V)))
  have r0 := norm_pos_iff.2 h.1
  refine ⟨ε * ‖ρ‖ / (|M| + 1), by positivity, fun W w k => ?_⟩
  have := Z W w
  rw [place_ev_sub W.2.1 (l.2.1 W) (c_mem_valuationSubring W.2.1 _), placeValue_const W.2.1, pow_one, pow_one] at this
  rw [le_div_iff₀ (by positivity)] at k
  refine le_of_mul_le_mul_right (this.trans (le_trans ?_ k)) r0
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self M).trans (by simp)) (norm_nonneg _)
theorem mv_sep (s0 : S0) (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (h' : A.LayerPlaceCondition N.toSubgroup V' ρ b') (k : A.IsNearbyPlace V ρ b W) (k' : A.IsNearbyPlace V' ρ b' W)
    (d : ‖X.ev V' A.t - X.ev V A.t‖ ≤ ‖ρ‖ → X.ev V' A.t = X.ev V A.t) : A.AreConjugatePlaces₂ N.toSubgroup V V' := by
  have e : ∀ {V : A.P} {b}, A.IsNearbyPlace V ρ b W → PadicSimpsonCocycles.SheetPlacesOverDisc X A.t W ρ b = PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b := fun k => by
    unfold PadicSimpsonCocycles.SheetPlacesOverDisc; rw [IsUltrametricDist.closedBall_eq_of_mem k.1.2.2]
  have := (s0 p X hp Q A N ⊥ W ρ b ((padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h _ k ρ h.1 le_rfl) (by simp)).2.1 b' ((padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h' _ k' ρ h.1 le_rfl)
  rw [e k, e k'] at this
  have m := this ▸ h'.2.1
  obtain ⟨s, a, c⟩ := (((padicSimpson_w0.ev p X hp).2 _ A.mp.rc.1).2.1 (X.ev V A.t)).2 V ⟨V.2.1, V.2.2.1, rfl⟩ V' ⟨V'.2.1, V'.2.2.1, d (mem_closedBall_iff_norm.1 m.1.2.2)⟩
  exact ⟨s, h.2.2.2.2 s a V h.2.1 (c ▸ m), c⟩
theorem mv_stab (s0 : S0) (gs : A.IsLayerInertiaGroup N.toSubgroup Γ) (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (rt : A.IsOrbitStablePlace N.toSubgroup Γ V) (r : ∀ s ∈ Γ, X.res s ρ = ρ) (k : A.IsNearbyPlace V ρ b W) {s : X.Au} (hs : s ∈ Γ) :
    s • W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b := by
  obtain ⟨⟨c, h', fx⟩, u, -⟩ := s0 p X hp Q A N (Γ ⊓ MulAction.stabilizer _ V.1) V ρ b h fun s m => ⟨(gs.2.2.2.2 s m.1).1, m.2, r s m.1, fun g => conj_mem_preimage_subgroup gs m.1⟩
  obtain ⟨g, a, e⟩ := rt s hs
  have m : g⁻¹ * s ∈ Γ := mul_mem (inv_mem (mv_le gs a)) hs
  have v : (g⁻¹ * s) • V.1 = V.1 := by rw [mul_smul, e, inv_smul_smul]
  rw [show s • W.1 = g • (g⁻¹ * s) • W.1 by simp [mul_smul]]
  refine smul_mem_sheet_of_near (W := ⟨_, smul_mem_places_over_compl gs m W.2⟩) h a ?_
  have fc := fx _ ⟨m, v⟩
  generalize g⁻¹ * s = s at m v fc
  have st := (gs.2.2.2.2 s m).1
  change W.1 ∈ _ at k
  change s • W.1 ∈ _
  rw [← u c h'] at k ⊢
  have e1 := ev_smul_apply_eq_res_ev W.2.1 s W.2.2.1
  have e2 := ev_smul_apply_eq_res_ev V.2.1 s V.2.2.1
  have e3 := ev_smul_apply_eq_res_ev W.2.1 s ((h'.2.2.2.1 _ k.1.2.2).2.2 W ⟨W.2.1, W.2.2.1, rfl⟩).1
  rw [st] at e1 e2
  rw [v] at e2
  rw [fc] at e3
  refine ⟨⟨Pl_smul_valuationSubring W.2.1 s, (smul_mem_places_over_compl gs m W.2).2.1, ?_⟩, ?_⟩
  · rw [mem_closedBall_iff_norm, e1, e2, ← map_sub, norm_padicAbsGaloisGroup_apply]; exact mem_closedBall_iff_norm.1 k.1.2.2
  · rw [e3, ← map_one (X.res s), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact k.2
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {O : Subgroup Q} {Γ : Subgroup X.Au}
theorem mv_add {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {u v : Q} (a : u ∈ O) (b : v ∈ O) : l (u * v) = l u + l v := by simpa using (z.2.2.2 u a v b).2
theorem mv_neg {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {u : Q} (a : u ∈ O) : l u⁻¹ = -l u := by simpa using (dp_inv z a).2
variable (p O) in
def mv_Z : Prop := ∀ n (c : Fin n → ℤ_[p]) (u : Fin n → Q), (∀ i, u i ∈ O) → ∃ h ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l h = ∑ i, zC p (c i) * l (u i)
theorem mv_z {n : ℕ} {x : Fin n → Q} (h : ∀ a : Fin n → ℤ_[p], ∃ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (a i) * l (x i))
    (k : ∀ u ∈ O, ∃ a : Fin n → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (a i) * l (x i)) : mv_Z p O := fun m c u o => by
  choose a ha using fun i => k _ (o i)
  refine (h fun j => ∑ i, c i * a i j).imp fun v e => ⟨e.1, fun l z => ?_⟩
  simp only [e.2 l z, ha _ l z, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
variable (Z : mv_Z p O) (gs : A.IsLayerInertiaGroup O Γ) (uq : ∀ s κ κ', A.IsCompatibleAutomorphismPair s κ → A.IsCompatibleAutomorphismPair s κ' → κ = κ')
include gs uq
theorem trivial_cocycle_comp_galois_action {s κ} (hs : s ∈ Γ) (ga : A.IsCompatibleAutomorphismPair s κ) {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l ∘ κ) := by
  obtain ⟨κ', a, b⟩ := (gs.2.2.2.2 s hs).2
  obtain rfl := uq s _ _ ga a
  exact ⟨z.1, z.2.1.comp a.1.continuousOn fun u m => (b u m).1, rfl, fun u m v n => by simp [mv_add z (b u m).1 (b v n).1]⟩
include Z
theorem integralCombination_congr_of_conjugate {n : ℕ} {c : Fin n → ℤ} {W U : Fin n → A.P} (h : A.DivisorClassKillsWeightOne O Γ c W) (k : ∀ i, A.AreConjugatePlaces₂ O (W i) (U i)) : A.DivisorClassKillsWeightOne O Γ c U := by
  choose e m he using k
  obtain ⟨h, o, b⟩ := h
  obtain ⟨u, uo, hu⟩ := Z n (fun i => c i) _ fun i => (m i).2
  refine ⟨h * u, mul_mem o uo, fun s hs κ g l ga hg w => ?_⟩
  have j := fun i => mv_inv (conj_mem_preimage_subgroup gs hs (m i))
  have := b s hs κ (fun i => (s * e i * s⁻¹)⁻¹ * (g i * e i)) l ga (fun i => ⟨mv_mul (j i) (mv_mul (hg i).1 (m i)), by
    rw [mul_smul, mul_smul, he, ← (hg i).2, ← he, eq_inv_smul_iff]; simp [mul_smul]⟩) w
  have f : ∀ i, l (A.π ((s * e i * s⁻¹)⁻¹ * (g i * e i))) = l (A.π (g i)) - (l (κ (A.π (e i))) - l (A.π (e i))) := fun i => by
    rw [A.mp.mul _ (j i).1 _ (mul_mem (hg i).1.1 (m i).1), A.mp.mul _ (hg i).1.1 _ (m i).1, mv_add w.1 (j i).2 (mul_mem (hg i).1.2 (m i).2), mv_add w.1 (hg i).1.2 (m i).2,
      proj_inv_of_mem_J (conj_mem_preimage_subgroup gs hs (m i)).1, mv_neg w.1 (conj_mem_preimage_subgroup gs hs (m i)).2, (ga.2 _ (m i).1).2.2]
    ring
  have z := trivial_cocycle_comp_galois_action gs uq hs ga w.1
  have e1 := mv_add z o uo
  rw [hu _ z] at e1
  simp only [f, mul_sub, Finset.sum_sub_distrib, Function.comp_apply, map_intCast] at this e1
  rw [e1, mv_add w.1 o uo, hu _ w.1]
  simp only [map_intCast]
  linear_combination this
theorem mv_bd {n : ℕ} {c : Fin n → ℤ} {V : Fin n → A.P} {V₀ W : A.P} (R : Fin n → Prop) [DecidablePred R] (v : ∀ i, R i → V i = V₀) (rt : ∀ i, A.IsOrbitStablePlace O Γ (V i)) {a : ℤ_[p]}
    (ha : a * (∑ i, if R i then c i else 0 : ℤ) = 1) (h : A.DivisorClassKillsWeightOne O Γ c V) (k : A.DivisorClassKillsWeightOne O Γ c fun i => if R i then W else V i) : A.DivisorClassKillsWeightOne O Γ ![1, -1] ![V₀, W] := by
  obtain ⟨h, o, b⟩ := h
  obtain ⟨h', o', b'⟩ := k
  obtain ⟨u, uo, hu⟩ := Z 2 ![a, -a] ![h, h'] (by simp [Fin.forall_fin_two, o, o'])
  refine ⟨u, uo, fun s hs κ g l ga hg w => ?_⟩
  choose e m he using fun i => rt i s hs
  have e1 := b s hs κ (fun i => if R i then g 0 else e i) l ga (fun i => by
    split_ifs with r
    exacts [v i r ▸ hg 0, ⟨m i, he i⟩]) w
  have e2 := b' s hs κ (fun i => if R i then g 1 else e i) l ga (fun i => by
    by_cases r : R i <;> simp only [r, if_true, if_false]
    exacts [hg 1, ⟨m i, he i⟩]) w
  have e3 := hu _ (trivial_cocycle_comp_galois_action gs uq hs ga w.1)
  have e4 := congrArg (zC p) ha
  have e5 : ∑ i, (c i : ℂ_[p]) * l (A.π (if R i then g 0 else e i)) - ∑ i, (c i : ℂ_[p]) * l (A.π (if R i then g 1 else e i)) = (∑ i, if R i then c i else 0 : ℤ) * (l (A.π (g 0)) - l (A.π (g 1))) := by
    rw [← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_sub]
  rw [map_mul, map_intCast, map_one] at e4
  simp only [Function.comp_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg] at e3 ⊢
  rw [e3, hu _ w.1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
  push_cast at e4 e5 ⊢
  linear_combination zC p a * (e1 - e2 - e5) - (l (A.π (g 0)) - l (A.π (g 1))) * e4
end
end ProPGrothendieck.HyperbolicCurves
