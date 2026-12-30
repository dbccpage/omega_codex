import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.SimpleZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.RelationsForceDependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {n m : ℕ} {A : Cu X Q} {Γ Δ : Subgroup X.Au} {T : Finset (Fin n → ℂ_[p])} {l : Fin n → Q → ℂ_[p]} {V W : A.P}
def isCurveZeroState (Δ : Subgroup X.Au) (G : Fin n → X.Ω) (a : Fin n → Qb p) (V : Fin m → A.P) : Prop :=
  zerosSimpleOrLeastOrder ⊤ (Submodule.span (Qb p) (Set.range G)) (∑ i, a i • G i) V ∧ (∀ i, a i ∈ Cu.Kf Δ) ∧ ∀ i, A.IsOrbitStablePlace ⊤ Δ (V i)
theorem res_and_cyclotomic_mul_of_geometric {g : X.Au} (m : g ∈ A.J) (s : X.Au) : X.res (g * s) = X.res s ∧ X.χ (g * s) = X.χ s :=
  have : X.res (g * s) = X.res s := by rw [map_mul, res_eq_one_iff_mem_Fx_Cs.2 (A.mp.rc.2.2.1 m), one_mul]
  ⟨this, congrArg padicCyclotomicChar this⟩
theorem twistedCoboundaryHom_apply_mul (c : Fin n → ℂ_[p]) (s t : X.Au) (i) : twistedCoboundaryHom X c (s * t) i = twistedCoboundaryHom X c s i + zC p (X.χ s) * X.res s • twistedCoboundaryHom X c t i := by
  simp only [twistedCoboundaryHom_eq, map_mul, Units.val_mul, galois_mul_smul_complex, padicAbsGaloisGroup_smul_sub, k2_m, galois_smul_zC]
  ring
section
variable (dc : ∀ s ∈ Γ, ∃ g ∈ A.J, g * s ∈ Δ)
include dc
theorem liesOverRationalPointOutside_of_subgroup (h : A.IsOrbitStablePlace ⊤ Δ W) : A.IsOrbitStablePlace ⊤ Γ W := fun s m => by
  obtain ⟨g, a, b⟩ := dc s m
  obtain ⟨g', a', e⟩ := h _ b
  exact ⟨g⁻¹ * g', ⟨mul_mem (inv_mem a) a'.1, trivial⟩, by rw [mul_smul, ← e, mul_smul, inv_smul_smul]⟩
theorem res_apply_eq_of_mem_fixedField {a} (h : a ∈ Cu.Kf Δ) {s} (m : s ∈ Γ) : X.res s a = a := let ⟨_, a, b⟩ := dc s m; (res_and_cyclotomic_mul_of_geometric a s).1 ▸ mv_kf h b
theorem hom_galois_cyclotomic_equivariant_extend [IsTopologicalGroup Q] {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (h : ∀ s ∈ Δ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ q, l (κ q) = zC p (X.χ s) * X.res s • l q) :
    ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ q, l (κ q) = zC p (X.χ s) * X.res s • l q := fun s m κ k q => by
  obtain ⟨g, a, b⟩ := dc s m
  have := h _ b _ (galois_action_graph_mul (κ := MulAut.conj (A.π g)) ⟨show Continuous fun y => A.π g * y * (A.π g)⁻¹ by fun_prop, fun y u => ⟨mul_mem (mul_mem a u) (inv_mem a), mul_mem (mul_mem (inv_mem a) u) a, by
    rw [A.mp.mul _ (mul_mem a u) _ (inv_mem a), A.mp.mul _ a _ u, co_inv A.mp a]; rfl⟩⟩ k) q
  rw [(res_and_cyclotomic_mul_of_geometric a s).1, (res_and_cyclotomic_mul_of_geometric a s).2, MulAut.mul_apply, MulAut.conj_apply, mv_add z trivial trivial, mv_add z trivial trivial, mv_neg z trivial] at this
  linear_combination this
end
section
variable (gs : A.IsLayerInertiaGroup ⊤ Γ) (le : Δ ≤ Γ) (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) (eq : ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ i q, l i (κ q) = zC p (X.χ s) * X.res s • l i q) (hT : ∀ q, (l · q) ∈ closedSpanAddSubgroup T)
include gs z eq
theorem hom_conj_mul_eq_cyclotomic_smul_add {s g g'} (m : s ∈ Γ) (a : g ∈ A.J) (a' : g' ∈ A.J) : s * g * s⁻¹ * g' ∈ A.J ∧ ∀ i, l i (A.π (s * g * s⁻¹ * g')) = zC p (X.χ s) * X.res s • l i (A.π g) + l i (A.π g') := by
  obtain ⟨κ, k, -⟩ := (gs.2.2.2.2 s m).2
  exact ⟨mul_mem (k.2 g a).1 a', fun i => by rw [A.mp.mul _ (k.2 g a).1 _ a', mv_add (z i) trivial trivial, (k.2 g a).2.2, eq s m κ k]⟩
include le hT
theorem pointCocycleClass_mem_twistedCocycles (h : A.IsOrbitStablePlace ⊤ Δ W) : pointCocycleClass A l W ∈ twistedCocycles Δ T := fun s m => ⟨hT _, fun t o i => by
  obtain ⟨g, a, e⟩ := h s m
  obtain ⟨g', a', e'⟩ := h t o
  obtain ⟨c, d⟩ := hom_conj_mul_eq_cyclotomic_smul_add gs z eq (le m) a'.1 a.1
  rw [pointCocycleClass_eq l a.1 e, pointCocycleClass_eq l a'.1 e', pointCocycleClass_eq l c (by simp only [mul_smul, e', ← e, inv_smul_smul])]
  exact (d i).trans (add_comm _ _)⟩
omit z in
theorem twistedCoboundaryHom_mem_twistedCocycles (q : Q) : twistedCoboundaryHom X (l · q) ∈ twistedCocycles Δ T := fun s m => ⟨by
  obtain ⟨κ, k, -⟩ := (gs.2.2.2.2 s (le m)).2
  exact (funext fun i => by rw [twistedCoboundaryHom_eq, ← eq s (le m) κ k]; rfl : (l · (κ q)) - (l · q) = twistedCoboundaryHom X (l · q) s) ▸ sub_mem (hT _) (hT _), fun t _ => twistedCoboundaryHom_apply_mul _ s t⟩
theorem pointCocycleClass_sub_mem_nearCoboundaries_of_conj (h : A.IsOrbitStablePlace ⊤ Δ W) {W'} (c : A.AreConjugatePlaces₂ ⊤ W W') : A.IsOrbitStablePlace ⊤ Δ W' ∧ pointCocycleClass A l W - pointCocycleClass A l W' ∈ ⨅ r, nearCoboundaries Δ T r := by
  obtain ⟨γ, a, e⟩ := c
  have k : ∀ s g : X.Au, s • W.1 = g • W.1 → s • W'.1 = (s * γ * s⁻¹ * (g * γ⁻¹)) • W'.1 := fun s g o => by simp only [← e, mul_smul, inv_smul_smul, ← o]
  refine ⟨fun s m => let ⟨g, b, o⟩ := h s m; ⟨_, ⟨(hom_conj_mul_eq_cyclotomic_smul_add gs z eq (le m) a.1 (mul_mem b.1 (inv_mem a.1))).1, trivial⟩, k s g o⟩, nearCoboundaries_iff.2 ⟨_, neg_mem (hT (A.π γ)), fun s m => funext fun i => ?_⟩⟩
  obtain ⟨g, b, o⟩ := h s m
  obtain ⟨c, d⟩ := hom_conj_mul_eq_cyclotomic_smul_add gs z eq (le m) a.1 (mul_mem b.1 (inv_mem a.1))
  rw [map_neg]
  simp only [Pi.sub_apply, pointCocycleClass_eq l b.1 o, pointCocycleClass_eq l c (k s g o), d, Pi.neg_apply, twistedCoboundaryHom_eq, A.mp.mul _ b.1 _ (inv_mem a.1), co_inv A.mp a.1, mv_add (z i) trivial trivial, mv_neg (z i) trivial]
  ring
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂)
include hp tg
theorem pointCocycleClass_sub_mem_nearCoboundaries_of_near (rt : A.IsOrbitStablePlace ⊤ Γ V) (r : ℕ) : ∀ᶠ ρ in 𝓝 0, ∀ b W, A.LayerPlaceCondition ⊤ V ρ b → A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace ⊤ Γ W → pointCocycleClass A l W - pointCocycleClass A l V ∈ nearCoboundaries Δ T r := by
  obtain ⟨N₀, h₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt (g := fun _ => (1 / (r + 1) : ℝ)) (continuous_pi fun i => continuousOn_univ.1 (z i).2.1).norm continuous_const)
    (show ‖(l · 1)‖ < _ by rw [show (l · 1) = 0 from funext fun i => trivial_cocycle_map_one (z i), norm_zero]; positivity)
  obtain ⟨N, a, ch⟩ := ((galoisActionAndLayers_holds p X hp Q A tg).2.2.1 N₀.toOpenSubgroup).2.1
  refine eventually_nhds_zero_iff_norm_le.2 ((cl_pt j_s0 hp A ⊤ N ch gs V).imp fun ε o => ⟨o.1, fun ρ y b W q u v => ?_⟩)
  obtain ⟨τ, t1, t2⟩ := o.2 ρ b W y q u v
  refine ⟨_, hT (A.π τ), fun s m => ?_⟩
  obtain ⟨g, c, e⟩ := rt s (le m)
  obtain ⟨g₁, ν, a1, a2, a3, a4⟩ := t2 s (le m) g c e
  refine le_of_eq_of_le (congrArg _ (funext fun i => ?_)) (h₀ (a a3.2)).le
  obtain ⟨d, d'⟩ := hom_conj_mul_eq_cyclotomic_smul_add gs z eq (le m) t1.1 c.1
  have := congrArg (fun s => l i (A.π s)) a4
  simp only [A.mp.mul _ a1.1 _ t1.1, A.mp.mul _ d _ a3.1, mv_add (z i) trivial trivial, d'] at this
  simp only [Pi.sub_apply, pointCocycleClass_eq l a1.1 a2, pointCocycleClass_eq l c.1 e, twistedCoboundaryHom_eq]
  linear_combination this
omit le hT in
theorem exists_moved_zero_class_notMem_nearCoboundaries (kp : DiscClassesNotFinitelyGenerated) (dc : ∀ s ∈ Γ, ∃ g ∈ A.J, g * s ∈ Δ) (rt : A.IsOrbitStablePlace ⊤ Γ V) {ρ b G H} (sh : A.LayerPlaceCondition ⊤ V ρ b) (lG : A.Lw ⊤ G) (lH : A.Lw ⊤ H) (fG : ∀ s ∈ Γ, s G = G) (fH : ∀ s ∈ Γ, s H = H)
    (gz : X.ev V G = 0) (nH : X.ev V H ≠ 0) (nz : ∃ i, A.bz 1 (l i) ≠ 0) {e : ℤ} (e1 : e ≠ 0) : ∃ᶠ t in 𝓝 0, (∀ s ∈ Γ, X.res s t = t) ∧
      ∃ U, A.IsNearbyPlace V ρ b U ∧ X.ev U G + t * X.ev U H = 0 ∧ e • (pointCocycleClass A l U - pointCocycleClass A l V) ∉ ⨅ r, nearCoboundaries Δ T r := by
  classical
  refine Metric.nhds_basis_closedBall.frequently_iff.2 fun ε e0 => ?_
  have h0 := half_pos (norm_pos_iff.2 nH)
  obtain ⟨η, t0, t1⟩ := mv_lip (N := ⊤) hp co_holds sh lH h0
  obtain ⟨η', t2, t3⟩ := mv_lip (N := ⊤) hp co_holds sh lG (mul_pos e0 h0)
  obtain ⟨r, q0, q1, q2, -⟩ := exists_galois_fixed_norm_lt p ![η, η'] (by simp [Fin.forall_fin_two, t0.lt, t2.lt]) (norm_pos_iff.2 sh.1)
  obtain ⟨U, u1, u2, u3⟩ := kp p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg Γ V r b n l (T.image ((e : ℂ_[p])⁻¹ • ·)) gs rt ((padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ sh _ sh.2.1 r q0 q1.le) nz
    fun i => ⟨z i, fun s m κ g q _ => eq s m κ g i q⟩
  have u4 := mem_closedBall_iff_norm.1 u1.1.2.2
  have u5 : A.IsNearbyPlace V ρ b U := ⟨PP_mono (Metric.closedBall_subset_closedBall q1.le) u1.1, u1.2⟩
  have h1 : ‖X.ev V H‖ / 2 ≤ ‖X.ev U H‖ := by
    have := t1 U u5 (u4.trans (q2 0).le)
    have := norm_sub_norm_le (X.ev V H) (X.ev U H)
    rw [norm_sub_rev] at this
    linarith
  have h2 := h0.trans_le h1
  have h3 : ‖-(X.ev U G / X.ev U H)‖ ≤ ε := by
    have := t3 U u5 (u4.trans (q2 1).le)
    rw [gz, sub_zero] at this
    rw [norm_neg, norm_div, div_le_iff₀ h2]
    exact this.trans (mul_le_mul_of_nonneg_left h1 e0.le)
  have h4 : ∀ s ∈ Γ, X.res s (-(X.ev U G / X.ev U H)) = -(X.ev U G / X.ev U H) := fun s hs => by
    rw [map_neg, map_div₀, ← mv_ev gs hs u2 lG.1 (lG.2.1 U), ← mv_ev gs hs u2 lH.1 (lH.2.1 U), fG s hs, fH s hs]
  have h5 : X.ev U G + -(X.ev U G / X.ev U H) * X.ev U H = 0 := by rw [neg_mul, div_mul_cancel₀ _ (norm_pos_iff.1 h2), add_neg_cancel]
  refine ⟨_, mem_closedBall_zero_iff.2 h3, h4, U, u5, h5, fun o => ?_⟩
  obtain ⟨c, c1, c2⟩ := nearCoboundaries_iff.1 o
  obtain ⟨s, s1, g, g1, i, s2, s3, s4⟩ := u3 ((e : ℂ_[p])⁻¹ • c) (by
    obtain ⟨a, rfl⟩ := closedSpanAddSubgroup_iff.1 c1
    rw [Finset.smul_sum]
    exact sum_mem (S := closedSpanAddSubgroup _) fun t _ => closedSpanAddSubgroup_iff.2 ⟨Pi.single ⟨_, Finset.mem_image_of_mem _ t.2⟩ (a t), by simp [Pi.single_apply, apply_ite, smul_comm (zC p _)]⟩)
  obtain ⟨j, j1, j2⟩ := dc s s1
  have := congrFun (c2 _ j2) i
  have e2 : (e : ℂ_[p]) ≠ 0 := Int.cast_ne_zero.2 e1
  simp only [Pi.smul_apply, Pi.sub_apply, pointCocycleClass_eq l (mul_mem j1 g1.1) (s := j * s) (by rw [mul_smul, mul_smul, s3]), pointCocycleClass_eq l j1 (s := j * s) (by rw [mul_smul, s2]), twistedCoboundaryHom_eq,
    (res_and_cyclotomic_mul_of_geometric j1 s).1, (res_and_cyclotomic_mul_of_geometric j1 s).2, A.mp.mul _ j1 _ g1.1, mv_add (z i) trivial trivial, zsmul_eq_mul] at this
  refine s4 (mul_left_cancel₀ e2 ?_)
  rw [Pi.smul_apply, smul_eq_mul, k2_m, show X.res s • (e : ℂ_[p])⁻¹ = (e : ℂ_[p])⁻¹ from (map_inv₀ (galoisExtendCompletion _) _).trans (congrArg _ (map_intCast _ e))]
  field_simp
  linear_combination this
end
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) {G : Fin n → X.Ω} (sp : ∀ f ∈ Submodule.span (Qb p) (Set.range G), A.Lw ⊤ f)
include hp sp
theorem exists_rational_near_zeros_of_moved_form (gs : A.IsLayerInertiaGroup ⊤ Γ) (fG : ∀ a : Fin n → Qb p, (∀ i, a i ∈ Cu.Kf Δ) → ∀ s ∈ Γ, s (∑ i, a i • G i) = ∑ i, a i • G i) {a h} {V : Fin m → A.P} (st : isCurveZeroState Δ G a V)
    (rt : ∀ i, A.IsOrbitStablePlace ⊤ Γ (V i)) (hK : ∀ i, h i ∈ Cu.Kf Δ) {ε : ℝ} (e0 : 0 < ε) : ∃ (ρ : Qb p) (b : Fin m → X.Ω), ‖ρ‖ ≤ ε ∧ (∀ k, A.LayerPlaceCondition ⊤ (V k) ρ (b k)) ∧ ∀ᶠ t in 𝓝 0, t ∈ Cu.Kf Δ →
      ∃ W : Fin m → A.P, zerosSimpleOrLeastOrder ⊤ (Submodule.span (Qb p) (Set.range G)) (∑ i, (a + t • h) i • G i) W ∧ ∀ k, A.IsNearbyPlace (V k) ρ (b k) (W k) ∧ A.IsOrbitStablePlace ⊤ Γ (W k) ∧
        ∀ Y, A.IsNearbyPlace (V k) ρ (b k) Y → X.ev Y (∑ i, (a + t • h) i • G i) = 0 → A.AreConjugatePlaces₂ ⊤ (W k) Y := by
  classical
  have zs := st.1
  choose ρ₀ b sh₀ using fun k => mv_sh (N := ⊤) hp co_holds (V k)
  obtain ⟨ρ, r0, r1, r2, r3⟩ := exists_galois_fixed_norm_lt p (fun k : Fin m × Fin m => min ‖ρ₀ k.1‖ (if X.ev (V k.2) A.t = X.ev (V k.1) A.t then 1 else ‖X.ev (V k.2) A.t - X.ev (V k.1) A.t‖))
    (fun k => lt_min (norm_pos_iff.2 (sh₀ k.1).1) (by split_ifs with c; exacts [one_pos, norm_pos_iff.2 (sub_ne_zero.2 c)])) e0
  have sh : ∀ k, A.LayerPlaceCondition ⊤ (V k) ρ (b k) := fun k => (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ (sh₀ k) _ (sh₀ k).2.1 ρ r0 ((r2 (k, k)).le.trans (min_le_left _ _))
  have sep : ∀ k k' W, A.IsNearbyPlace (V k) ρ (b k) W → A.IsNearbyPlace (V k') ρ (b k') W → k = k' := fun k k' W c d => zs.2.1 k k' (mv_sep (N := ⊤) hp j_s0 (sh k) (sh k') c d fun o => by_contra fun e => by
    have := (r2 (k, k')).trans_le (min_le_right _ _)
    rw [if_neg e] at this
    exact this.not_ge o)
  have hH := (Submodule.mem_span_range_iff_exists_fun (Qb p) (v := G)).2 ⟨h, rfl⟩
  refine ⟨ρ, b, r1.le, sh, (eventually_nhds_zero_iff_norm_le.2 (exists_zerosSimpleOrLeastOrder_add_small_smul (O := ⊤) hp zs hH (sp _ hH) sh)).mono fun t ⟨W, zw, nw⟩ tK => ?_⟩
  rw [show ∑ i, a i • G i + t • ∑ i, h i • G i = ∑ i, (a + t • h) i • G i by simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]] at zw
  have fx := fG (a + t • h) fun i => add_mem (st.2.1 i) (mul_mem tK (hK i))
  have K : ∀ k (Y : A.P), A.IsNearbyPlace (V k) ρ (b k) Y → X.ev Y (∑ i, (a + t • h) i • G i) = 0 → A.AreConjugatePlaces₂ ⊤ (W k) Y := fun k Y c d => by
    obtain ⟨k', g, o, e⟩ := (zw.2.2 Y).1 d
    obtain rfl := sep k k' Y c (show Y.1 ∈ _ from e ▸ smul_mem_sheet_of_near (sh k') o (nw k'))
    exact ⟨g, o, e⟩
  exact ⟨W, zw, fun k => ⟨nw k, fun s hs => by
    obtain ⟨g, o, e⟩ := K k ⟨_, smul_mem_places_over_compl gs hs (W k).2⟩ (mv_stab (N := ⊤) hp j_s0 gs (sh k) (rt k) (fun s _ => r3 _) (nw k) hs) (by
      have := ev_smul_apply_eq_res_ev (W k).2.1 s (zw.1.1.2.1 (W k))
      rwa [fx s hs, (zw.2.2 _).2 ⟨k, 1, ⟨one_mem _, by rw [co_one A.mp]; exact one_mem _⟩, one_smul _ _⟩, map_zero] at this)
    exact ⟨g, o, e.symm⟩, K k⟩⟩
theorem zeros_on_curve_move (kp : DiscClassesNotFinitelyGenerated) (tg : A.IsProPGroupOfCurve₂) {κ : Type} [Finite κ] {l : κ → Fin n → Q → ℂ_[p]} (wv : ∀ c i, A.HasWeight₂ ⊤ 1 (l c i)) {a} {V : Fin m → A.P}
    (zs : zerosSimpleOrLeastOrder ⊤ (Submodule.span (Qb p) (Set.range G)) (∑ i, a i • G i) V) : ∃ D₀ : Set X.Ω, D₀.Finite ∧ ∀ D ⊇ D₀, D.Finite → ∀ T, (∀ c q, (l c · q) ∈ closedSpanAddSubgroup T) → isCurveZeroState (fixingSubgroupOverInertia D) G a V ∧
      statesAdmitSmallMoves (Cu.Kf (fixingSubgroupOverInertia D)) (nearCoboundaries (fixingSubgroupOverInertia D) T) (isCurveZeroState (A := A) (fixingSubgroupOverInertia D) G) (fun V (x : κ × Fin m) j => X.ev (V x.2) (G j)) (fun V x => pointCocycleClass A (l x.1) (V x.2)) {x | ∃ i, A.bz 1 (l x.1 i) ≠ 0} ∧
      ∀ c, (∀ W, A.IsOrbitStablePlace ⊤ (fixingSubgroupOverInertia D) W → pointCocycleClass A (l c) W ∈ twistedCocycles (fixingSubgroupOverInertia D) T ∧ ∀ W', A.AreConjugatePlaces₂ ⊤ W W' → A.IsOrbitStablePlace ⊤ (fixingSubgroupOverInertia D) W' ∧ pointCocycleClass A (l c) W - pointCocycleClass A (l c) W' ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) ∧
        ∀ q, twistedCoboundaryHom X (l c · q) ∈ twistedCocycles (fixingSubgroupOverInertia D) T := by
  have lg := fun i => sp _ (Submodule.subset_span ⟨i, rfl⟩)
  have ls := fun h => sp _ ((Submodule.mem_span_range_iff_exists_fun (Qb p) (v := G)).2 ⟨h, rfl⟩)
  obtain ⟨D₀, f₀, h₀⟩ := exists_subgroup_liesOverRationalPointOutside hp tg (S := Set.range G) (by rintro _ ⟨i, rfl⟩; exact (lg i).1) (Set.finite_range _) V
  obtain ⟨D₁, f₁, h₁⟩ := nearOne_forall fun c => nearOne_forall fun i => (wv c i).2
  refine ⟨_, (f₀.union f₁).union (Set.finite_range (X.c ∘ a)), fun D o fD T hT => ?_⟩
  obtain ⟨Γ, g1, gs, rt, le, dc⟩ := h₀ D (fun _ h => o (.inl (.inl h))) fD
  have z := fun c i => (wv c i).1
  have eq := fun c s m κ k i => hom_galois_cyclotomic_equivariant_extend dc (z c i) (fun s m κ k q => by simpa using h₁ s (pointwiseFixer_antitone (fun _ h => o (.inl (.inr h))) m.1) c i κ k q trivial) s m κ k
  have fG : ∀ a : Fin n → Qb p, (∀ i, a i ∈ Cu.Kf (fixingSubgroupOverInertia D)) → ∀ s ∈ Γ, s (∑ i, a i • G i) = ∑ i, a i • G i := fun a k s m => (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => by
    rw [Algebra.smul_def, ← c_eq_algebraMap₂, map_mul, ← c_res_eq_apply_c, res_apply_eq_of_mem_fixedField dc (k i) m, mem_Fx_iff_forall_apply_eq.1 (g1 m) _ ⟨i, rfl⟩])
  have ev : ∀ (W : A.P) h, X.ev W (∑ i, h i • G i) = h ⬝ᵥ fun j => X.ev W (G j) := fun W h => (sum_smul_mem_and_eval_sum W.2.1 h fun i => (lg i).2.1 W).2
  refine ⟨⟨zs, fun i => (kf_mem _ _).2 fun s m => X.c.injective ((c_res_apply s _).trans (mem_Fx_iff_forall_apply_eq.1 m.1 _ (o (.inr ⟨i, rfl⟩)))), fun i s m => rt i s (le m)⟩, fun a V st => ?_,
    fun c => ⟨fun W r => ⟨pointCocycleClass_mem_twistedCocycles gs le (z c) (eq c) (hT c) r, fun W' => pointCocycleClass_sub_mem_nearCoboundaries_of_conj gs le (z c) (eq c) (hT c) r⟩, twistedCoboundaryHom_mem_twistedCocycles gs le (eq c) (hT c)⟩⟩
  replace rt := fun i => liesOverRationalPointOutside_of_subgroup dc (st.2.2 i)
  have gz : ∀ k, X.ev (V k) (∑ i, a i • G i) = 0 := fun k => (st.1.2.2 _).2 ⟨k, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  refine ⟨fun x j => (kf_mem _ _).2 fun s m => by rw [← mv_ev gs (le m) (rt _) (lg j).1 ((lg j).2.1 _), mem_Fx_iff_forall_apply_eq.1 (g1 (le m)) _ ⟨j, rfl⟩], fun h hK r => ?_⟩
  obtain ⟨ε, e0, hε⟩ := eventually_nhds_zero_iff_norm_le.1 (eventually_all.2 fun x : κ × Fin m => pointCocycleClass_sub_mem_nearCoboundaries_of_near gs le (z x.1) (eq x.1) (hT x.1) hp tg (rt x.2) r)
  obtain ⟨ρ, b, r1, sh, E⟩ := exists_rational_near_zeros_of_moved_form hp sp gs fG st rt hK e0
  replace E := E.mono (q := fun t => t ∈ Cu.Kf (fixingSubgroupOverInertia D) → ∃ W, isSmallStateMove (nearCoboundaries (fixingSubgroupOverInertia D) T) (isCurveZeroState (A := A) (fixingSubgroupOverInertia D) G) (fun V (x : κ × Fin m) j => X.ev (V x.2) (G j)) (fun V x => pointCocycleClass A (l x.1) (V x.2)) a h V r t W ∧
      ∀ c k Y, A.IsNearbyPlace (V k) ρ (b k) Y → X.ev Y (∑ i, a i • G i) + t * X.ev Y (∑ i, h i • G i) = 0 → pointCocycleClass A (l c) (W k) - pointCocycleClass A (l c) Y ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r) fun t u tK => by
    obtain ⟨W, zw, w⟩ := u tK
    have q := fun c k Y y (e : X.ev Y.1 (∑ i, a i • G i) + t * X.ev Y.1 (∑ i, h i • G i) = 0) => (pointCocycleClass_sub_mem_nearCoboundaries_of_conj gs le (z c) (eq c) (hT c) (fun s m => (w k).2.1 s (le m))
      ((w k).2.2 Y y (by rwa [ev, add_dotProduct, smul_dotProduct, ← ev, ← ev]))).2
    exact ⟨W, ⟨⟨zw, fun i => add_mem (st.2.1 i) (mul_mem tK (hK i)), fun k s m => (w k).2.1 s (le m)⟩, fun x => ⟨hε ρ r1 x _ _ (sh _) (w _).1 (w _).2.1,
      fun e => q _ _ _ (sh _).2.1 (by rw [gz, ev, e, mul_zero, add_zero])⟩⟩, q⟩
  refine ⟨E.mono fun t u tK => (u tK).imp fun _ => And.left, fun x nz e e1 nH => ((exists_moved_zero_class_notMem_nearCoboundaries (T := T) gs (z x.1) (eq x.1) hp tg kp dc (rt x.2) (sh x.2) (ls a) (ls h) (fG a st.2.1) (fG h hK) (gz _)
    (ev _ h ▸ nH) nz e1).and_eventually E).mono fun t ⟨⟨t1, U, u1, u2, u3⟩, u⟩ => ?_⟩
  have tK := (kf_mem _ _).2 fun s m => t1 s (le m)
  obtain ⟨W, w1, w2⟩ := u tK
  exact ⟨tK, W, w1, fun o => u3 (by simpa [smul_sub] using sub_mem o (zsmul_mem (w2 x.1 x.2 U u1 u2) e))⟩
end ProPGrothendieck.HyperbolicCurves
