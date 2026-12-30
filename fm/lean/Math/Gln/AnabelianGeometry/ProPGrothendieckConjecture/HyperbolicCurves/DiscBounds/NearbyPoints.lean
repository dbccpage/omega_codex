import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem norm_sub_one_lt_one_of_norm_mul_sub_one_lt_one {a b : Qb p} (h : ‖a‖ < 1 ∨ ‖a - 1‖ < 1) (k : ‖b‖ < 1 ∨ ‖b - 1‖ < 1) (e : ‖a * b - 1‖ < 1) : ‖a - 1‖ < 1 := h.resolve_left fun h => by
  have b1 : ‖b‖ ≤ 1 := k.elim le_of_lt fun k => by simpa using (IsUltrametricDist.norm_add_le_max (b - 1) 1).trans (max_le k.le norm_one.le)
  have := IsUltrametricDist.norm_add_le_max (a * b) (-(a * b - 1))
  rw [norm_neg, norm_mul, show a * b + -(a * b - 1) = 1 by ring, norm_one] at this
  exact (max_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h b1) e).not_ge this
theorem cl_sum {O : Subgroup Q} {n : ℕ} (c : Fin n → ℤ) {u : Fin n → Q} (hu : ∀ i, u i ∈ O) {h : Q} (m : h ∈ O) : ∃ h' ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l h' = l h - ∑ i, c i * l (u i) := by
  let S : AddSubgroup ((Q → ℂ_[p]) → ℂ_[p]) := ⟨⟨⟨{f | ∃ h ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l h = f l}, fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨_, mul_mem a1 b1, fun l z => by rw [trivial_cocycle_map_mul z a1 b1, a2 l z, b2 l z]; rfl⟩⟩,
    1, one_mem _, fun l z => trivial_cocycle_map_one z⟩, fun ⟨a, a1, a2⟩ => ⟨_, inv_mem a1, fun l z => by rw [additive_cocycle_inv z a1, a2 l z]; rfl⟩⟩
  have e : ∀ u ∈ O, (fun l => l u) ∈ S := fun u m => ⟨u, m, fun _ _ => rfl⟩
  obtain ⟨h', a, b⟩ := sub_mem (e h m) (sum_mem (t := Finset.univ) fun i _ => zsmul_mem (e _ (hu i)) (c i))
  exact ⟨h', a, fun l z => by simpa using b l z⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem cl_pt (s0 : S0) (hp : p ≠ 2) (A : Cu X Q) (O N : OpenSubgroup Q) (ch : SubgroupLayerCondition N.toSubgroup) {Γ : Subgroup X.Au} (gs : A.IsLayerInertiaGroup O.toSubgroup Γ) (V : A.P) : ∃ ε > 0, ∀ ρ b W, ‖ρ‖ ≤ ε →
    A.LayerPlaceCondition O.toSubgroup V ρ b → A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace O.toSubgroup Γ W → ∃ τ ∈ A.LayerAutomorphismSet O.toSubgroup, ∀ s ∈ Γ, ∀ g ∈ A.LayerAutomorphismSet O.toSubgroup, s • V.1 = g • V.1 →
      ∃ g₁ ν, g₁ ∈ A.LayerAutomorphismSet O.toSubgroup ∧ s • W.1 = g₁ • W.1 ∧ ν ∈ A.LayerAutomorphismSet N.toSubgroup ∧ g₁ * τ = s * τ * s⁻¹ * g * ν := by
  have re := (padicSimpson_areEdgeRepresentatives p X hp).2
  obtain ⟨r₀, b₀, h₀⟩ := (re.1 _ _ _ _ _ (co_rc0 A.mp N) fun _ h => A.mp.ft h.1).1 _ V.2
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt ℚ_[p] (norm_pos_iff.2 h₀.1)
  rw [← norm_algebraMap' (Qb p)] at r0 r1
  obtain ⟨b', h', fx⟩ := (s0 p X hp Q A N (Γ ⊓ MulAction.stabilizer _ V.1) V _ b₀ (re.2 _ _ _ _ _ _ h₀ _ h₀.2.1 _ (norm_pos_iff.1 r0) r1.le) fun s m => by
    obtain ⟨a, κ, k, -⟩ := gs.2.2.2.2 s m.1
    exact ⟨a, m.2, (X.res s).commutes r, fun g n => ⟨(k.2 g n.1).1, (k.2 g n.1).2.2 ▸ (ch κ k.1 _).2 n.2⟩⟩).1
  refine ⟨_, r0, fun ρ b W le sq np rt => ?_⟩
  replace h' := re.2 _ _ _ _ _ _ h' _ h'.2.1 ρ sq.1 le
  obtain ⟨-, ⟨W', w, e⟩, -⟩ := ((s0 p X hp Q A O ⊥ V ρ b sq (by rintro _ rfl; simp)).2.2.1 N b' h').2.2.2.1 _ np.1.2.2
  have w0 : W' ∈ X.PP A.t {X.ev W A.t} := ⟨w.1.1, w.1.2.1, e⟩
  obtain ⟨a1, a2⟩ := (sq.2.2.2.1 _ np.1.2.2).2.2 W' w0
  obtain ⟨c1, c2⟩ := (h'.2.2.2.1 _ np.1.2.2).2.2 W' w0
  have w2 := w.2
  rw [place_ev_mul w.1.1 a1 c1] at w2
  have c3 := norm_sub_one_lt_one_of_norm_mul_sub_one_lt_one c2 a2 (mul_comm (X.ev W' b) _ ▸ w2)
  obtain ⟨τ, t1, t2⟩ := (((ev_holds₂ p X hp).2 A.t A.mp.rc.1).2.1 _).2 W' w0 W ⟨W.2.1, W.2.2.1, rfl⟩
  have t3 := sq.2.2.2.2 τ t1 W' ⟨w.1, norm_sub_one_lt_one_of_norm_mul_sub_one_lt_one a2 c2 w2⟩ (t2 ▸ np)
  refine ⟨τ, t3, fun s m g n e => ?_⟩
  obtain ⟨g₁, n₁, e₁⟩ := rt s m
  obtain ⟨-, κ, k, -⟩ := gs.2.2.2.2 s m
  have j := mul_mem (mul_mem (mul_mem (inv_mem n.1) (k.2 _ (inv_mem t3.1)).1) n₁.1) t3.1
  have j' := mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (A.mp.ft j), A.mp.rc.2.2.1 j⟩
  refine ⟨g₁, _, n₁, e₁, h'.2.2.2.2 _ j' W' ⟨w.1, c3⟩ ⟨smul_mem_PP_of_mem_Fx_insert_Cs j' w.1, ?_⟩, by group⟩
  have d : g⁻¹ * s ∈ Γ ⊓ MulAction.stabilizer _ V.1 := Subgroup.mem_inf.2 ⟨mul_mem (Γ.inv_mem (gs.2.1.ge n).1) m, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, e, inv_smul_smul]⟩
  have := ev_smul_apply_eq_res_ev w.1.1 (g⁻¹ * s) c1
  rw [fx _ d] at this
  rw [show (g⁻¹ * (s * τ⁻¹ * s⁻¹) * g₁ * τ) • W' = (g⁻¹ * s) • W' by simp only [mul_smul, t2, ← e₁, inv_smul_smul]; rw [← t2, inv_smul_smul], this, ← map_one (X.res (g⁻¹ * s)), ← map_sub, norm_padicAbsGaloisGroup_apply]
  exact c3
omit [Fact p.Prime] in
theorem cl_of (hR : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.GeneratorsAndCharacterOnLine) (s0 : ProPGrothendieck.HyperbolicCurves.S0) : ProPGrothendieck.HyperbolicCurves.NonvanishingIsOpen := by
  intro p _ X hp Q _ _ _ _ _ _ A O tg Γ n c V gs _ _ nb
  have ga := hR.2.2.1 p X hp Q A tg
  have ko : ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ u ∈ O, κ u ∈ O := fun s m κ k u h => by
    obtain ⟨-, κ', k', a⟩ := gs.2.2.2.2 s m
    exact ga.2.1 s _ _ k' k ▸ (a u h).1
  let R := fun (U : Set (Fin n → Q)) (h : Q) => ∃ s ∈ Γ, ∃ (κ : _) (g : Fin n → X.Au) (l : _), A.IsCompatibleAutomorphismPair s κ ∧ (∀ i, g i ∈ A.LayerAutomorphismSet O.toSubgroup ∧ s • (V i).1 = g i • (V i).1) ∧ A.HasWeight₂ O.toSubgroup 1 l ∧
      ∀ ν ∈ U, ∑ i, c i * l (A.π (g i)) + ∑ i, c i * l (ν i) ≠ l (κ h) - l h
  obtain ⟨U, hU, H⟩ : ∃ U ∈ 𝓝 (1 : Fin n → Q), ∀ h ∈ (O : Set Q), R U h := by
    refine O.toOpenSubgroup.isClosed.isCompact.induction_on (p := fun T => ∃ U ∈ 𝓝 (1 : Fin n → Q), ∀ h ∈ T, R U h) ⟨_, univ_mem, fun _ h => h.elim⟩ (fun _ _ i ⟨U, a, b⟩ => ⟨U, a, fun h m => b h (i m)⟩)
      (fun _ _ ⟨U, a, b⟩ ⟨U', a', b'⟩ => ⟨_, inter_mem a a', fun h m => ?_⟩) fun h m => ?_
    · rcases m with m | m
      · obtain ⟨s, s1, κ, g, l, e1, e2, e3, e4⟩ := b h m
        exact ⟨s, s1, κ, g, l, e1, e2, e3, fun ν v => e4 ν v.1⟩
      · obtain ⟨s, s1, κ, g, l, e1, e2, e3, e4⟩ := b' h m
        exact ⟨s, s1, κ, g, l, e1, e2, e3, fun ν v => e4 ν v.2⟩
    have nb' : ¬ _ := fun q => nb ⟨h, m, q⟩
    push Not at nb'
    obtain ⟨s, s1, κ, g, l, e1, e2, e3, e4⟩ := nb'
    have ca : ∀ u ∈ O, ContinuousAt l u := fun u m => e3.1.2.1.continuousAt (O.toOpenSubgroup.isOpen.mem_nhds m)
    have ct : ContinuousAt (fun z : Q × (Fin n → Q) => ∑ i, c i * l (A.π (g i)) + ∑ i, c i * l (z.2 i) - (l (κ z.1) - l z.1)) (h, 1) :=
      (continuousAt_const.add (tendsto_finsetSum _ fun i _ => continuousAt_const.mul ((ca 1 O.one_mem').comp_of_eq (f := fun z : Q × (Fin n → Q) => z.2 i) (by fun_prop) rfl))).sub
        (((ca _ (ko s s1 κ e1 h m)).comp_of_eq (e1.1.comp continuous_fst).continuousAt rfl).sub ((ca h m).comp_of_eq continuousAt_fst rfl))
    have ne : ∑ i, c i * l (A.π (g i)) + ∑ i, c i * l 1 - (l (κ h) - l h) ≠ 0 := by simpa [trivial_cocycle_map_one e3.1, sub_eq_zero] using e4
    have ev := ct.eventually_ne ne
    rw [nhds_prod_eq, eventually_prod_iff] at ev
    obtain ⟨T, hT, U, hU, k⟩ := ev
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hT, _, hU, fun h m => ⟨s, s1, κ, g, l, e1, e2, e3, fun ν v q => k m v (sub_eq_zero.2 q)⟩⟩
  rw [nhds_pi, mem_pi] at hU
  obtain ⟨I, -, t, ht, hI⟩ := hU
  obtain ⟨Y, hY, o, m⟩ := mem_nhds_iff.1 (iInter_mem.2 ht)
  obtain ⟨N₀, hN₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  obtain ⟨N, le, ch⟩ := (ga.2.2.1 (N₀.toOpenSubgroup ⊓ O.toOpenSubgroup)).2.1
  choose ε e0 hε using fun i => cl_pt s0 hp A O.toOpenSubgroup N ch gs (V i)
  obtain ⟨δ, d0, hδ⟩ := Pi.exists_forall_pos_add_lt (x := 0) e0
  refine ⟨δ, d0, fun ρ b W r w ⟨h, m, bq⟩ => ?_⟩
  choose τ t1 t2 using fun i => hε i ρ (b i) (W i) (r.trans (by simpa using (hδ i).le)) (w i).1 (w i).2.1 (w i).2.2
  obtain ⟨h', m', e'⟩ := cl_sum (p := p) c (fun i => (t1 i).2) m
  obtain ⟨s, s1, κ, g, l, e1, e2, e3, e4⟩ := H h' m'
  choose g₁ ν a1 a2 a3 a4 using fun i => t2 i s s1 _ (e2 i).1 (e2 i).2
  refine e4 (fun i => A.π (ν i)) (hI fun i _ => Set.mem_iInter.1 (hY (hN₀ (le (a3 i).2).1)) i) ?_
  have z := e3.1
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 fun u => l (κ u) := ⟨continuousOn_const, z.2.1.comp e1.1.continuousOn (ko s s1 κ e1), rfl, fun a m b n => by
    simp [trivial_cocycle_map_mul z (ko s s1 κ e1 a m) (ko s s1 κ e1 b n)]⟩
  have q : ∀ i, l (A.π (g₁ i)) = l (κ (A.π (τ i))) + l (A.π (g i)) + l (A.π (ν i)) - l (A.π (τ i)) := fun i => by
    have k := e1.2 _ (t1 i).1
    have k' := ko s s1 κ e1 _ (t1 i).2
    have := congrArg (fun s => l (A.π s)) (a4 i)
    simp only [A.mp.mul _ (a1 i).1 _ (t1 i).1, A.mp.mul _ (mul_mem k.1 (e2 i).1.1) _ (a3 i).1, A.mp.mul _ k.1 _ (e2 i).1.1, k.2.2, trivial_cocycle_map_mul z (a1 i).2 (t1 i).2,
      trivial_cocycle_map_mul z (mul_mem k' (e2 i).1.2) (le (a3 i).2).2, trivial_cocycle_map_mul z k' (e2 i).1.2] at this
    linear_combination this
  have := bq s s1 κ g₁ l e1 (fun i => ⟨a1 i, a2 i⟩) e3
  simp only [q, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
  linear_combination this - e' _ z' + e' _ z
end ProPGrothendieck.HyperbolicCurves
