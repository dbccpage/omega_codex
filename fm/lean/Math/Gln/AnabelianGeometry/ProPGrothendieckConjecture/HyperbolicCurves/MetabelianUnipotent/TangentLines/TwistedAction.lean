import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.FinitelyManyClasses

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {A : Cu X Q} {Γ : Subgroup X.Au} (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂)
def twistedGaloisAction (s : X.Au) : ℂ_[p] →+ ℂ_[p] := (AddMonoidHom.mulLeft (cyclotomicScalar (X.res s))).comp (galoisExtendCompletion (X.res s)).toAddMonoidHom
theorem character_mul_smul_eq_twistedGaloisAction (s : X.Au) (c : ℂ_[p]) : zC p (X.χ s) * X.res s • c = twistedGaloisAction s c := rfl
theorem twistedGaloisAction_mul₂ (s t : X.Au) (c : ℂ_[p]) : twistedGaloisAction (s * t) c = twistedGaloisAction s (twistedGaloisAction t c) := by
  simp only [← character_mul_smul_eq_twistedGaloisAction, map_mul, Units.val_mul, k2_m, galois_smul_zC, galois_mul_smul_complex, mul_assoc]
theorem twistedGaloisAction_eq_self_of_fixes_constants {s : X.Au} (h : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (c : ℂ_[p]) : twistedGaloisAction s c = c := by
  show cyclotomicScalar (X.res s) * X.res s • c = c
  rw [res_eq_one_iff_fixes_Cs.2 h]; simp [cyclotomicScalar, k2_1]
theorem continuous_twistedGaloisAction (s : X.Au) : Continuous (twistedGaloisAction s) := continuous_const.mul (galoisExtendCompletion_continuous _)
include hp tg
theorem eq_zero_of_weight_one_of_form_eq_zero {c} (w : A.HasWeight₂ ⊤ 1 c) (z : A.bz 1 c = 0) : c = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨b, hb⟩ := exists_eq_sum_mul_of_wv hp ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1 (fun i => (he i).1) (fun i => (hl i).1) un w
  have s := (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (hl i).1.1) b).2
  rw [show ∑ i, b i • l i = c from funext fun u => by simpa using (hb u trivial).symm, z] at s
  have := coefficient_eq_zero_of_values_sum_eq_zero hp A li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) b fun V => by simpa [(hl _).2] using (congrFun s V).symm
  exact funext fun u => by simp [hb u trivial, this]
theorem exists_subgroup_twisted_equivariant {I : Type} [Finite I] {l : I → Q → ℂ_[p]} (w : ∀ i, A.HasWeight₂ ⊤ 1 (l i)) (V : A.P) :
    ∃ Γ, A.IsLayerInertiaGroup ⊤ Γ ∧ A.IsOrbitStablePlace ⊤ Γ V ∧ ∀ i, ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ a, l i (κ a) = twistedGaloisAction s (l i a) := by
  have ga := galoisActionAndLayers_holds p X hp _ A tg
  obtain ⟨S, f, h⟩ := nearOne_and (ga.2.2.1 ⊤).1 (nearOne_forall fun i => (w i).2)
  let U : Subgroup X.Au := ⟨⟨⟨{s | ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ i a, l i (κ a) = twistedGaloisAction s (l i a)}, fun ⟨κ, a, b⟩ ⟨μ, c, d⟩ => ⟨_, galois_action_graph_mul a c, fun i u => by
      rw [twistedGaloisAction_mul₂, ← d, ← b]; rfl⟩⟩, 1, ⟨continuous_id, fun g m => by simpa using m⟩, fun i a => (twistedGaloisAction_eq_self_of_fixes_constants (one_mem _) _).symm⟩, fun {s} ⟨κ, a, b⟩ => ⟨_, galois_action_graph_inv a, fun i u => by
      rw [← twistedGaloisAction_eq_self_of_fixes_constants (one_mem _) (l i _), ← inv_mul_cancel s, twistedGaloisAction_mul₂, ← b]; simp⟩⟩
  obtain ⟨T, fT, e, k⟩ := exists_finite_eq_Fx_union ev_holds₂ hp A.mp.rc.1 (Set.mem_singleton _) f (U := U ⊓ X.PointwiseFixingSubgroup {A.t}) (fun s m => by
    obtain ⟨⟨κ, a, -⟩, b⟩ := h s (Fx_le_Fx_of_subset Set.subset_union_right m)
    exact ⟨⟨κ, a, fun i u => by rw [b i κ a u trivial, pow_one]; rfl⟩, Fx_le_Fx_of_subset Set.subset_union_left m⟩) inf_le_right
  have j : A.J ≤ U ⊓ X.PointwiseFixingSubgroup {A.t} := fun g m => ⟨⟨MulAut.conj (A.π g), ⟨show Continuous fun y => A.π g * y * (A.π g)⁻¹ by fun_prop, fun y n =>
      ⟨mul_mem (mul_mem m n) (inv_mem m), mul_mem (mul_mem (inv_mem m) n) m, by
        rw [A.mp.mul _ (mul_mem m n) _ (inv_mem m), A.mp.mul _ m _ n, co_inv A.mp m]; rfl⟩⟩, fun i u => by
      rw [twistedGaloisAction_eq_self_of_fixes_constants (A.mp.rc.2.2.1 m), MulAut.conj_apply, trivial_cocycle_map_mul (w i).1 trivial trivial, trivial_cocycle_map_mul (w i).1 trivial trivial, additive_cocycle_inv (w i).1 trivial]; ring⟩, A.mp.ft m⟩
  obtain ⟨Γ, le, gs, rt⟩ := kf_of j_R p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg ({A.t} ∪ T) (fun y o s m => mem_Fx_iff_forall_apply_eq.1 (e.le (j m.1)) y o) 1 (fun _ => V) ((Set.finite_singleton _).union fT)
  refine ⟨Γ, gs, rt 0, fun i s m κ a u => ?_⟩
  obtain ⟨⟨μ, b, c⟩, -⟩ := e.ge (le m)
  rw [ga.2.1 s _ _ a b, c]
omit tg [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem boundary_of_boundary_near_one (gs : A.IsLayerInertiaGroup ⊤ Γ) {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (ru : ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ a, l (κ a) = twistedGaloisAction s (l a)) {U W : A.P} (rt : A.IsOrbitStablePlace ⊤ Γ W) {c}
    (q : A.IsBoundaryOfFourPointClass ⊤ l ![U, W, U, U] c) {s g} (hs : s ∈ Γ) (su : s • U.1 = U.1) (hg : g ∈ A.J) (e : s • W.1 = g • W.1) : l (A.π g) + twistedGaloisAction s c - c = 0 := by
  have key : ∀ {s t g g' g''}, s ∈ Γ → g ∈ A.J → g' ∈ A.J → g'' ∈ A.J → s • W.1 = g • W.1 → t • W.1 = g' • W.1 → (s * t) • W.1 = g'' • W.1 →
      l (A.π g'') = l (A.π g) + twistedGaloisAction s (l (A.π g')) := fun {s t g g' g''} m a b c d e f => by
    obtain ⟨-, κ, k, -⟩ := gs.2.2.2.2 s m
    have y := k.2 _ b
    rw [k2_pi A (V := W) c (mul_mem y.1 a) (by rw [← f, mul_smul _ g, ← d, ← mul_smul, inv_mul_cancel_right, mul_smul, mul_smul, e]), A.mp.mul _ y.1 _ a, y.2.2,
      trivial_cocycle_map_mul z trivial trivial, ru s m κ k, add_comm]
  have q' : HoldsNearIdentity₃ X fun s => s • U.1 = U.1 → ∀ g ∈ A.J, s • W.1 = g • W.1 → l (A.π g) + twistedGaloisAction s c - c = 0 := nearOne_mono q fun s h su g m e => by
    have := h ![1, g, 1, 1] fun i => by fin_cases i <;> simp [Cu.LayerAutomorphismSet, su, m, e]
    rw [character_mul_smul_eq_twistedGaloisAction] at this
    simp [co_one A.mp, trivial_cocycle_map_one z] at this
    linear_combination -this
  obtain ⟨S0, f0, e0⟩ := gs.1
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and q' (eventually_near_one_conj q' s⁻¹)) (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S0) from ⟨S0, f0, fun _ => id⟩)
  obtain ⟨O, hO⟩ := ((ev_holds₂ p X hp).1 U U.2.1).2.2.2 T fT
  refine eq_zero_of_cyclotomicScalar_mul_smul_eq_tate hp O _ fun σ m m' => ?_
  obtain ⟨t, tT, tu, rfl⟩ := hO σ m
  obtain ⟨⟨t1, t2⟩, t3⟩ := hT t tT
  rw [inv_inv] at t2
  have tΓ : t ∈ Γ := e0 ▸ ⟨t3, m'⟩
  obtain ⟨g₁, a₁, b₁⟩ := rt t tΓ
  obtain ⟨g₂, a₂, b₂⟩ := rt _ (mul_mem (mul_mem (inv_mem hs) tΓ) hs)
  obtain ⟨g₃, a₃, b₃⟩ := rt _ (mul_mem tΓ hs)
  have o : s * (s⁻¹ * t * s) = t * s := by group
  have e1 := t1 tu _ a₁.1 b₁
  have e2 := congrArg (twistedGaloisAction s) (t2 (by rw [mul_smul, mul_smul, su, tu, inv_smul_eq_iff, su]) _ a₂.1 b₂)
  have e3 := key tΓ a₁.1 hg a₃.1 b₁ e b₃
  have e4 := key hs hg a₂.1 a₃.1 e b₂ (o ▸ b₃)
  rw [map_sub, map_add, ← twistedGaloisAction_mul₂, o, twistedGaloisAction_mul₂, map_zero] at e2
  show twistedGaloisAction t _ = _
  rw [map_sub, map_add]
  linear_combination e4 - e3 + e2 - e1
theorem closure_avoided_on_smaller_sheet (kp : DiscClassesNotFinitelyGenerated) (gs : A.IsLayerInertiaGroup ⊤ Γ) {n : ℕ} {l : Fin n → Q → ℂ_[p]} (w : ∀ r, A.HasWeight₂ ⊤ 1 (l r)) (nz : ∃ r, l r ≠ 0) (ru : ∀ r, ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ a, l r (κ a) = twistedGaloisAction s (l r a))
    (T : Finset (Fin n → ℂ_[p])) {U : A.P} {ρ b} (rt : A.IsOrbitStablePlace ⊤ Γ U) (sq : A.LayerPlaceCondition ⊤ U ρ b) : ∃ W r, ‖r‖ ≤ ‖ρ‖ ∧ A.IsNearbyPlace U ρ b W ∧ A.IsOrbitStablePlace ⊤ Γ W ∧ A.LayerPlaceCondition ⊤ W r b ∧ ∀ W', A.IsNearbyPlace W r b W' → A.IsOrbitStablePlace ⊤ Γ W' →
      ∀ c ∈ closure (AddSubgroup.closure (T : Set (Fin n → ℂ_[p])) : Set (Fin n → ℂ_[p])), ¬ ∀ r, A.IsBoundaryOfFourPointClass ⊤ (l r) ![U, W', U, U] (c r) := by
  classical
  obtain ⟨m, x, -, -, hx⟩ := (j_R.2.2.2.2 p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg).1
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous
  let T' := T ∪ Finset.univ.image fun j r => l r (x j)
  let K := (AddSubgroup.closure (T' : Set (Fin n → ℂ_[p]))).topologicalClosure
  have cK : IsClosed (K : Set (Fin n → ℂ_[p])) := isClosed_closure
  have kK : IsCompact (K : Set (Fin n → ℂ_[p])) := (isCompact_range (f := fun a : T' → ℤ_[p] => ∑ t, zC p (a t) • t.1)
    (continuous_finsetSum _ fun t _ => (cz.comp (continuous_apply t)).smul continuous_const)).of_isClosed_subset cK fun c h => exists_padicInt_combination_of_mem_closure T' h
  have lK : ∀ q, (fun r => l r q) ∈ K := fun q => by
    obtain ⟨a, h⟩ := hx q trivial
    rw [show (fun r => l r q) = ∑ j, zC p (a j) • fun r => l r (x j) from funext fun r => by simpa using h _ (w r).1]
    refine sum_mem fun j _ => ?_
    refine PadicInt.denseRange_intCast.induction_on (p := fun y => (zC p y • fun r => l r (x j)) ∈ K) (a j) (cK.preimage (cz.smul continuous_const)) fun k => ?_
    rw [map_intCast, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure (by simp [T']))) _
  obtain ⟨W, np, rw, H⟩ := kp p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg Γ U ρ b n l T' gs rt sq (nz.imp fun r => mt (eq_zero_of_weight_one_of_form_eq_zero hp tg (w r))) fun r => ⟨(w r).1, fun s m κ k a _ => ru r s m κ k a⟩
  let R := fun (Z : Set Q) (c : Fin n → ℂ_[p]) => ∃ s ∈ Γ, ∃ g ∈ A.LayerAutomorphismSet ⊤, ∃ i, s • U.1 = U.1 ∧ s • W.1 = g • W.1 ∧ ∀ ν ∈ Z, l i (A.π g) + l i ν - (twistedGaloisAction s (c i) - c i) ≠ 0
  obtain ⟨Z, hZ, H'⟩ : ∃ Z ∈ 𝓝 (1 : Q), ∀ c ∈ (K : Set _), R Z c := by
    refine kK.induction_on (p := fun T => ∃ Z ∈ 𝓝 (1 : Q), ∀ c ∈ T, R Z c) ⟨_, univ_mem, fun _ h => h.elim⟩ (fun _ _ i ⟨U, a, b⟩ => ⟨U, a, fun h m => b h (i m)⟩)
      (fun _ _ ⟨U, a, b⟩ ⟨U', a', b'⟩ => ⟨_, inter_mem a a', fun h m => ?_⟩) fun c m => ?_
    · rcases m with m | m
      · obtain ⟨s, s1, g, g1, i, e1, e2, e4⟩ := b h m
        exact ⟨s, s1, g, g1, i, e1, e2, fun ν v => e4 ν v.1⟩
      · obtain ⟨s, s1, g, g1, i, e1, e2, e4⟩ := b' h m
        exact ⟨s, s1, g, g1, i, e1, e2, fun ν v => e4 ν v.2⟩
    obtain ⟨s, s1, g, g1, i, e1, e2, e4⟩ := H c m
    have ca : Continuous (l i) := continuousOn_univ.1 (w i).1.2.1
    have cb := continuous_twistedGaloisAction s
    have ct : Continuous fun z : (Fin n → ℂ_[p]) × Q => l i (A.π g) + l i z.2 - (twistedGaloisAction s (z.1 i) - z.1 i) := by fun_prop
    have ev := (ct.continuousAt (x := (c, 1))).eventually_ne (y := 0) (by simpa [trivial_cocycle_map_one (w i).1, sub_eq_zero, character_mul_smul_eq_twistedGaloisAction] using e4)
    rw [nhds_prod_eq, eventually_prod_iff] at ev
    obtain ⟨T, hT, U, hU, k⟩ := ev
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hT, _, hU, fun h m => ⟨s, s1, g, g1, i, e1, e2, fun ν v => k m v⟩⟩
  obtain ⟨Y, hY, o, m⟩ := mem_nhds_iff.1 hZ
  obtain ⟨N₀, hN₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  obtain ⟨N, le, ch⟩ := ((galoisActionAndLayers_holds p X hp Q A tg).2.2.1 N₀.toOpenSubgroup).2.1
  obtain ⟨ε, e0, hε⟩ := cl_pt j_s0 hp A ⊤ N ch gs W
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min e0 (norm_pos_iff.2 sq.1))
  rw [lt_min_iff] at r1
  have sq' := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ sq _ np r (norm_pos_iff.1 r0) r1.2.le
  refine ⟨W, r, r1.2.le, np, rw, sq', fun W' np' rt' c m q => ?_⟩
  obtain ⟨τ, t1, t2⟩ := hε r b W' r1.1.le sq' np' rt'
  obtain ⟨s, s1, g, g1, i, e1, e2, e4⟩ := H' _ (sub_mem (neg_mem (show c ∈ K from closure_mono (AddSubgroup.closure_mono (by simp [T'])) m)) (lK (A.π τ)))
  obtain ⟨g₁, ν, a1, a2, a3, a4⟩ := t2 s s1 g g1 e2
  refine e4 (A.π ν) (hY (hN₀ (le a3.2))) ?_
  obtain ⟨-, κ, k, -⟩ := gs.2.2.2.2 s s1
  have k' := k.2 _ t1.1
  have z := (w i).1
  have := congrArg (fun s => l i (A.π s)) a4
  simp only [A.mp.mul _ a1.1 _ t1.1, A.mp.mul _ (mul_mem k'.1 g1.1) _ a3.1, A.mp.mul _ k'.1 _ g1.1, k'.2.2, trivial_cocycle_map_mul z trivial trivial, ru i s s1 κ k] at this
  have u := boundary_of_boundary_near_one hp gs z (ru i) rt' (q i) s1 e1 a1.1 a2
  simp only [Pi.sub_apply, Pi.neg_apply, map_sub, map_neg]
  linear_combination u - this
omit hp tg [Fact p.Prime] in
theorem discNotFiniteUnionAlike_of (kp : DiscClassesNotFinitelyGenerated) : discNotFiniteUnionAlike := by
  intro p _ X hp Q _ _ _ _ _ _ A tg I _ n l T F V ρ b sq h
  obtain ⟨Γ, gs, rt, ru⟩ := exists_subgroup_twisted_equivariant hp tg (l := fun i : I × Fin n => l i.1 i.2) (fun i => (h i.1).1 i.2) V
  suffices ∀ S : Set I, S.Finite → ∃ U r, A.IsOrbitStablePlace ⊤ Γ U ∧ A.LayerPlaceCondition ⊤ U r b ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t U r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b ∧ ∀ i ∈ S, ∀ W, A.IsNearbyPlace U r b W → A.IsOrbitStablePlace ⊤ Γ W → W ∉ F i by
    obtain ⟨U, r, a, c, d, e⟩ := this _ Set.finite_univ
    exact ⟨U, d c.2.1, fun i => e i trivial U c.2.1 a⟩
  intro S f
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨V, ρ, rt, sq, le_rfl, nofun⟩
  | @insert i S _ _ o =>
    obtain ⟨U, r, a, c, d, e⟩ := o
    by_cases q : ∀ W, A.IsNearbyPlace U r b W → A.IsOrbitStablePlace ⊤ Γ W → W ∉ F i
    · exact ⟨U, r, a, c, d, Set.forall_mem_insert.2 ⟨q, e⟩⟩
    push Not at q
    obtain ⟨U', u1, u2, u3⟩ := q
    obtain ⟨W, r', w1, w2, w3, w4, w5⟩ := closure_avoided_on_smaller_sheet hp tg kp gs (h i).1 (h i).2.1 (fun r => ru (i, r)) T u2 ((padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ c _ u1 r c.1 le_rfl)
    have y := (sheet_subset_sheet_of_mem w2 w1).trans (sheet_subset_sheet_of_mem u1 le_rfl)
    refine ⟨W, r', w3, w4, y.trans d, Set.forall_mem_insert.2 ⟨fun W' x1 x2 x3 => ?_, fun j m W' x1 => e j m W' (y x1)⟩⟩
    obtain ⟨c, c1, c2⟩ := (h i).2.2 U' u3 W' x3
    exact w5 W' x1 x2 c c1 c2
end ProPGrothendieck.HyperbolicCurves
