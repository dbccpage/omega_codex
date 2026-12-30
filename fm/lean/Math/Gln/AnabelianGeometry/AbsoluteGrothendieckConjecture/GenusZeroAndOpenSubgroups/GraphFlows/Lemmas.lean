import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GraphFlows
open Finset

section
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (o t : Fin k → Ω)

def graph_in (P : Finset Ω) (e : Fin k) : Prop := o e ∈ P ∧ t e ∈ P
def edgeCrosses (P : Finset Ω) (e : Fin k) : Prop := (o e ∈ P ∧ t e ∉ P) ∨ (o e ∉ P ∧ t e ∈ P)

instance graph_in_dec (P : Finset Ω) : DecidablePred (graph_in o t P) := fun e => by
  unfold graph_in; infer_instance
instance instDecidablePredEdgeCrosses (P : Finset Ω) : DecidablePred (edgeCrosses o t P) := fun e => by
  unfold edgeCrosses; infer_instance

theorem edgeCrosses_compl (P : Finset Ω) (e : Fin k) : edgeCrosses o t Pᶜ e ↔ edgeCrosses o t P e := by
  unfold edgeCrosses; simp only [mem_compl]; tauto

theorem edgeCrosses_or_of_inter (X Y : Finset Ω) (e : Fin k) (h : edgeCrosses o t (X ∩ Y) e) :
    edgeCrosses o t X e ∨ edgeCrosses o t Y e := by
  unfold edgeCrosses at *; simp only [mem_inter] at h; tauto

theorem not_edgeCrosses_of_inside (P : Finset Ω) (e : Fin k) (h : graph_in o t P e) : ¬ edgeCrosses o t P e := by
  unfold graph_in edgeCrosses at *; tauto

theorem graph_count (P : Finset Ω) :
    ∑ ω ∈ P, val o t ω = 2 * (univ.filter (graph_in o t P)).card + (univ.filter (edgeCrosses o t P)).card := by
  calc ∑ ω ∈ P, val o t ω
      = ∑ ω ∈ P, ∑ e, ((if t e = ω then 1 else 0) + (if o e = ω then 1 else 0)) := by
        refine sum_congr rfl fun ω _ => ?_
        unfold val; rw [card_filter, card_filter, sum_add_distrib]
    _ = ∑ e, ∑ ω ∈ P, ((if t e = ω then 1 else 0) + (if o e = ω then 1 else 0)) := sum_comm
    _ = ∑ e, ((if t e ∈ P then 1 else 0) + (if o e ∈ P then 1 else 0)) := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
    _ = ∑ e, (2 * (if graph_in o t P e then 1 else 0) + (if edgeCrosses o t P e then 1 else 0)) := by
        refine sum_congr rfl fun e _ => ?_
        unfold graph_in edgeCrosses
        by_cases h1 : o e ∈ P <;> by_cases h2 : t e ∈ P <;> simp [h1, h2]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, card_filter, card_filter]

theorem card_filter_le_one_of_forall_eq (Q : Fin k → Prop) [DecidablePred Q] (s1 : Fin k) (h : ∀ e, Q e → e = s1) :
    (univ.filter Q).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  rw [h a ha.2, h b hb.2]

theorem card_filter_le_two_of_forall_eq_or (Q : Fin k → Prop) [DecidablePred Q] (s1 s2 : Fin k) (h : ∀ e, Q e → e = s1 ∨ e = s2) :
    (univ.filter Q).card ≤ 2 := by
  calc _ ≤ ({s1, s2} : Finset (Fin k)).card := by
        apply card_le_card
        intro e he
        rw [mem_filter] at he
        rcases h e he.2 with h' | h' <;> simp [h']
    _ ≤ 2 := card_le_two

variable (p : ℕ) [Fact p.Prime]

def graph_D (z : Fin k → ZMod p) (ω : Ω) : ZMod p :=
  ∑ e, z e * ((if t e = ω then 1 else 0) - (if o e = ω then 1 else 0))

def graphBoundaryLinearMap : (Fin k → ZMod p) →ₗ[ZMod p] (Ω → ZMod p) where
  toFun z := graph_D o t p z
  map_add' x y := by funext ω; simp [graph_D, add_mul, sum_add_distrib]
  map_smul' c x := by funext ω; simp [graph_D, mul_sum, mul_assoc]

theorem graph_flow_iff (z : Fin k → ZMod p) : Flow p o t z ↔ ∀ ω, graph_D o t p z ω = 0 := by
  unfold Flow graph_D
  refine forall_congr' fun ω => ?_
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter]
  exact sub_eq_zero.symm

theorem sum_graphBoundary_eq (P : Finset Ω) (z : Fin k → ZMod p) :
    ∑ ω ∈ P, graph_D o t p z ω =
      ∑ e, z e * ((if t e ∈ P then 1 else 0) - (if o e ∈ P then 1 else 0)) := by
  unfold graph_D
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq]

theorem graph_coef_zero (P : Finset Ω) (e : Fin k) (h : ¬ edgeCrosses o t P e) :
    ((if t e ∈ P then (1 : ZMod p) else 0) - (if o e ∈ P then 1 else 0)) = 0 := by
  unfold edgeCrosses at h
  by_cases h1 : o e ∈ P <;> by_cases h2 : t e ∈ P <;> simp_all

theorem graph_net (P : Finset Ω) (z : Fin k → ZMod p) (hz : Flow p o t z) :
    ∑ e, z e * ((if t e ∈ P then 1 else 0) - (if o e ∈ P then 1 else 0)) = 0 := by
  rw [← sum_graphBoundary_eq]
  exact sum_eq_zero fun ω _ => (graph_flow_iff o t p z).1 hz ω

theorem flow_eq_zero_of_unique_crossing_edge (P : Finset Ω) (e : Fin k) (hP : ∀ e', edgeCrosses o t P e' → e' = e)
    (he : edgeCrosses o t P e) (z : Fin k → ZMod p) (hz : Flow p o t z) : z e = 0 := by
  have h := graph_net o t p P z hz
  rw [sum_eq_single e] at h
  · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simpa [h1, h2] using h
  · intro b _ hb
    rw [graph_coef_zero o t p P b (fun hc => hb (hP b hc)), mul_zero]
  · simp

theorem graph_restrict (P : Finset Ω) (z : Fin k → ZMod p) (hz : Flow p o t z)
    (hcr : ∀ e, edgeCrosses o t P e → z e = 0) :
    Flow p o t (fun e => if graph_in o t P e then z e else 0) := by
  rw [graph_flow_iff] at *
  intro ω
  unfold graph_D
  by_cases hω : ω ∈ P
  · refine Eq.trans ?_ (hz ω)
    unfold graph_D
    refine sum_congr rfl fun e _ => ?_
    by_cases hin : graph_in o t P e
    · simp [hin]
    simp only [hin, if_false]
    by_cases hc : edgeCrosses o t P e
    · simp [hcr e hc]
    have h1 : o e ∉ P ∧ t e ∉ P := by unfold graph_in edgeCrosses at *; tauto
    have h2 : t e ≠ ω := fun h => h1.2 (h ▸ hω)
    have h3 : o e ≠ ω := fun h => h1.1 (h ▸ hω)
    simp [h2, h3]
  · refine sum_eq_zero fun e _ => ?_
    by_cases hin : graph_in o t P e
    · have h2 : t e ≠ ω := fun h => hω (h ▸ hin.2)
      have h3 : o e ≠ ω := fun h => hω (h ▸ hin.1)
      simp [h2, h3]
    · simp [hin]

theorem graph_key {n : ℕ} (ι : Fin n ↪ Fin k) (w : Fin n → ZMod p)
    (H2 : ∀ z, Flow p o t z → ∑ b, w b * z (ι b) = 0)
    (P : Finset Ω) (z : Fin k → ZMod p) (hz : Flow p o t z) (hcr : ∀ e, edgeCrosses o t P e → z e = 0)
    (i : Fin n) (hi : graph_in o t P (ι i))
    (jumpPattern_of_ne : ∀ b, b ≠ i → graph_in o t P (ι b) → z (ι b) = 0) : w i * z (ι i) = 0 := by
  have h := H2 _ (graph_restrict o t p P z hz hcr)
  rw [sum_eq_single i] at h
  · simpa [hi] using h
  · intro b _ hb
    by_cases hin : graph_in o t P (ι b)
    · simp [hin, jumpPattern_of_ne b hb hin]
    · simp [hin]
  · simp

theorem graph_exists_inside {n : ℕ} (ι : Fin n ↪ Fin k)
    (H1 : ∀ z, Flow p o t z → (∀ b, z (ι b) = 0) → z = 0)
    (P : Finset Ω) (ω0 : Ω) (hω0 : ω0 ∈ P)
    (hcard : P.card ≤ (univ.filter (graph_in o t P)).card) : ∃ i, graph_in o t P (ι i) := by
  let Φ : (Fin k → ZMod p) →ₗ[ZMod p] (({e // ¬ graph_in o t P e} → ZMod p) × ({ω // ω ∈ P.erase ω0} → ZMod p)) :=
    (LinearMap.funLeft (ZMod p) (ZMod p) (Subtype.val : {e // ¬ graph_in o t P e} → Fin k)).prod
      ((LinearMap.funLeft (ZMod p) (ZMod p) (Subtype.val : {ω // ω ∈ P.erase ω0} → Ω)).comp (graphBoundaryLinearMap o t p))
  have hlt : Module.finrank (ZMod p) (({e // ¬ graph_in o t P e} → ZMod p) × ({ω // ω ∈ P.erase ω0} → ZMod p))
      < Module.finrank (ZMod p) (Fin k → ZMod p) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_coe, Fintype.card_fin,
      card_erase_of_mem hω0]
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (graph_in o t P)
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := card_pos.2 ⟨ω0, hω0⟩
    omega
  obtain ⟨z, hzker, hz0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  rw [LinearMap.mem_ker] at hzker
  have hout : ∀ e, ¬ graph_in o t P e → z e = 0 := by
    intro e he
    have := congrFun (congrArg Prod.fst hzker) ⟨e, he⟩
    simpa [Φ, LinearMap.funLeft_apply] using this
  have hD : ∀ ω ∈ P.erase ω0, graph_D o t p z ω = 0 := by
    intro ω hω
    have := congrFun (congrArg Prod.snd hzker) ⟨ω, hω⟩
    simpa [Φ, LinearMap.funLeft_apply, graphBoundaryLinearMap] using this
  have hflow : Flow p o t z := by
    rw [graph_flow_iff]
    intro ω
    by_cases hω : ω ∈ P
    · by_cases hωe : ω = ω0
      · subst hωe
        have hs := sum_graphBoundary_eq o t p P z
        have hr : ∑ e, z e * ((if t e ∈ P then (1 : ZMod p) else 0) - (if o e ∈ P then 1 else 0)) = 0 := by
          refine sum_eq_zero fun e _ => ?_
          by_cases hin : graph_in o t P e
          · simp [hin.1, hin.2]
          · simp [hout e hin]
        rw [hr, ← add_sum_erase P _ hω, sum_eq_zero hD, add_zero] at hs
        exact hs
      · exact hD ω (mem_erase.2 ⟨hωe, hω⟩)
    · unfold graph_D
      refine sum_eq_zero fun e _ => ?_
      by_cases hin : graph_in o t P e
      · have h2 : t e ≠ ω := fun h => hω (h ▸ hin.2)
        have h3 : o e ≠ ω := fun h => hω (h ▸ hin.1)
        simp [h2, h3]
      · simp [hout e hin]
  have hb : ¬ ∀ b, z (ι b) = 0 := fun h => hz0 (H1 z hflow h)
  push Not at hb
  obtain ⟨b, hb⟩ := hb
  exact ⟨b, by_contra fun h => hb (hout _ h)⟩

theorem graph_cusp_in {n : ℕ} (ι : Fin n ↪ Fin k)
    (H1 : ∀ z, Flow p o t z → (∀ b, z (ι b) = 0) → z = 0) (H4 : ∀ ω, 2 ≤ val o t ω)
    (P : Finset Ω) (ω1 : Ω) (hω1 : ω1 ∈ P)
    (hv : (univ.filter (edgeCrosses o t P)).card + 1 ≤ val o t ω1) : ∃ i, graph_in o t P (ι i) := by
  apply graph_exists_inside o t p ι H1 P ω1 hω1
  have hc := graph_count o t P
  have hs : ∑ ω ∈ P.erase ω1, 2 ≤ ∑ ω ∈ P.erase ω1, val o t ω := sum_le_sum fun ω _ => H4 ω
  rw [sum_const, smul_eq_mul] at hs
  rw [← add_sum_erase P _ hω1] at hc
  have h1 := card_erase_of_mem hω1
  have h2 := card_pos.2 ⟨ω1, hω1⟩
  omega

theorem exists_cusp_edge_inside_of_three_le_valence {n : ℕ} (ι : Fin n ↪ Fin k)
    (H1 : ∀ z, Flow p o t z → (∀ b, z (ι b) = 0) → z = 0) (H4 : ∀ ω, 2 ≤ val o t ω)
    (P : Finset Ω) (e0 x y : Fin k) (he0 : edgeCrosses o t P e0) (hv1 : 3 ≤ val o t (o e0))
    (hv2 : 3 ≤ val o t (t e0)) (hxy : ∀ e, edgeCrosses o t P e → e = x ∨ e = y) :
    ∃ i, graph_in o t P (ι i) := by
  have hc := card_filter_le_two_of_forall_eq_or (edgeCrosses o t P) x y hxy
  rcases he0 with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact graph_cusp_in o t p ι H1 H4 P (o e0) h1 (by omega)
  · exact graph_cusp_in o t p ι H1 H4 P (t e0) h2 (by omega)

theorem graph_dual (c : Fin k → ZMod p) (hc : ∀ z, Flow p o t z → ∑ e, c e * z e = 0) :
    ∃ ξ : Ω → ZMod p, ∀ e, c e = ξ (t e) - ξ (o e) := by
  let φ : Module.Dual (ZMod p) (Fin k → ZMod p) :=
    { toFun := fun z => ∑ e, c e * z e
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum, mul_left_comm] }
  have hφ : φ ∈ (LinearMap.ker (graphBoundaryLinearMap o t p)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    apply hc
    rw [graph_flow_iff]
    intro ω
    have := congrFun hz ω
    simpa [graphBoundaryLinearMap] using this
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun ω => ψ (Pi.single ω 1), fun e => ?_⟩
  have h1 : c e = φ (Pi.single e 1) := by
    show c e = ∑ e', c e' * (Pi.single e (1 : ZMod p) : Fin k → ZMod p) e'
    rw [sum_eq_single e (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have h2 : graphBoundaryLinearMap o t p (Pi.single e 1) = Pi.single (t e) 1 - Pi.single (o e) 1 := by
    funext ω
    show graph_D o t p (Pi.single e 1) ω = _
    unfold graph_D
    rw [sum_eq_single e (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    rw [Pi.single_eq_same, one_mul, Pi.sub_apply]
    by_cases h1 : t e = ω
    · subst h1
      by_cases h2 : o e = t e
      · simp [h2]
      · simp [h2, Pi.single_eq_of_ne (Ne.symm h2)]
    · by_cases h2 : o e = ω
      · subst h2
        simp [h1, Pi.single_eq_of_ne (Ne.symm h1)]
      · simp [h1, h2, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2)]
  rw [h1, ← hψ, LinearMap.dualMap_apply, h2, map_sub]

theorem graph_level (c : Fin k → ZMod p) (ξ : Ω → ZMod p) (hξ : ∀ e, c e = ξ (t e) - ξ (o e))
    (v : ZMod p) (e : Fin k) (h : edgeCrosses o t (univ.filter (fun ω => ξ ω = v)) e) : c e ≠ 0 := by
  rw [hξ]
  intro h0
  rw [sub_eq_zero] at h0
  unfold edgeCrosses at h
  simp only [mem_filter, mem_univ, true_and] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (h0.trans h1)
  · exact h1 (h0.symm.trans h2)

theorem graph_sum_rel (z : Fin k → ZMod p) (s s' : Fin k) (μ : ZMod p) :
    ∑ e, (Pi.single s 1 - μ • Pi.single s' 1 : Fin k → ZMod p) e * z e = z s - μ * z s' := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  congr 1
  · rw [sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp
  · congr 1
    rw [sum_eq_single s' (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GraphFlows
