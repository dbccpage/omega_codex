import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.OneLevel.SheetBound

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {A : Cu X Q} {O : Subgroup Q} {Γ : Subgroup X.Au} {V : A.P} {ρ ϖ : Qb p} {b : X.Ω} {N N' : OpenSubgroup Q} {n : ℕ}
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
theorem k0_as (gs : A.IsLayerInertiaGroup O Γ) (k : ρ ∈ Cu.Kf Γ) (hN : N.toSubgroup = valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O 1 l}) (fun _ h => h.1) n) : ∀ s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1,
    s A.t = A.t ∧ s • V.1 = V.1 ∧ X.res s ρ = ρ ∧ ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, s * g * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup := fun s m => by
  obtain ⟨e, κ, a, o⟩ := gs.2.2.2.2 s m.1
  refine ⟨e, m.2, k0_kf.1 k s m.1, fun g i => ⟨(a.2 g i.1).1, ?_⟩⟩
  rw [hN] at i ⊢
  rw [(a.2 g i.1).2.2]
  exact (mul_mem_cancel_left (inv_mem i.2)).1 (k0_le _ n (k0_kap a o i.2))
theorem k0_r2 (s0 : S0) (hp : p ≠ 2) (gs : A.IsLayerInertiaGroup O Γ) (rt : A.IsOrbitStablePlace O Γ V) (k : ρ ∈ Cu.Kf Γ) (hN : N.toSubgroup = valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O 1 l}) (fun _ h => h.1) n)
    (h : A.LayerPlaceCondition N.toSubgroup V ρ b) {W : A.P} (m : A.IsNearbyPlace V ρ b W) (e : X.ev W A.t ∈ Cu.Kf Γ) : A.IsOrbitStablePlace O Γ W := fun s hs => by
  obtain ⟨g, i, j, -⟩ := k0_del gs rt hs
  obtain ⟨g', i', j'⟩ := exists_smul_eq_smul_of_res_eval_eq s0 hp h (k0_as gs k hN) m j (k0_kf.1 e _ j.1)
  have : g' ∈ A.LayerAutomorphismSet O := ⟨i'.1, (hN ▸ i'.2 :).1⟩
  rw [← gs.2.1] at i this ⊢
  exact ⟨g * g', mul_mem i this, by rw [mul_smul, ← j', mul_smul, smul_inv_smul]⟩
theorem k0_num (hp : p ≠ 2) {x g h : Qb p} (a : ‖x - g‖ ≤ ((p : ℝ) ^ 2)⁻¹) (b : ‖g‖ = 1) (c : ‖g * h ^ p - 1‖ ^ (p - 1) * p ^ p < 1) : ‖x * h ^ p - 1‖ ^ (p - 1) * p ^ p < 1 := by
  have p1 := rw_p1 (p := p)
  have p2 := (Fact.out : p.Prime).two_le
  have c1 : ‖g * h ^ p - 1‖ < 1 := lt_of_not_ge fun l => c.not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ l) (one_le_pow₀ p1.le))
  have c2 : ‖h ^ p‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (g * h ^ p - 1) 1
    rw [sub_add_cancel, norm_mul, b, one_mul, norm_one] at this
    exact this.trans (max_le c1.le le_rfl)
  have := IsUltrametricDist.norm_add_le_max (g * h ^ p - 1) ((x - g) * h ^ p)
  rw [show g * h ^ p - 1 + (x - g) * h ^ p = x * h ^ p - 1 by ring] at this
  rcases le_max_iff.1 this with l | l
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) l _) (by positivity)).trans_lt c
  · replace l := l.trans (((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) c2)).trans a)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) l _) (by positivity)).trans_lt ?_
    rw [inv_pow, ← pow_mul, inv_mul_lt_one₀ (by positivity)]
    exact pow_lt_pow_right₀ p1 (by omega)
theorem k0_step (st : ST) (s0 : S0) (s1 : S1') (s2 : S2') (s3 : S3) (hp : p ≠ 2) (gs : A.IsLayerInertiaGroup O Γ) (dv : IsDiscretelyValuedFullResidue (Cu.Kf Γ) ϖ) (rt : A.IsOrbitStablePlace O Γ V) (k : ρ ∈ Cu.Kf Γ)
    (hN : N.toSubgroup = valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O 1 l}) (fun _ h => h.1) n) (hN' : N'.toSubgroup = valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O 1 l}) (fun _ h => h.1) (n + 1))
    (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (H : ∀ W, A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace O Γ W → A.DivisorClassKillsWeightOne O Γ ![1, -1] ![V, W]) : ∃ b', A.LayerPlaceCondition N'.toSubgroup V (ρ * ϖ) b' := by
  classical
  have p1 := rw_p1 (p := p)
  have p0 := (Fact.out : p.Prime).ne_zero
  have r0 := norm_pos_iff.2 h.1
  have ϖ0 : ϖ ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) dv.2.1)
  have rl : ‖ρ * ϖ‖ ≤ ‖ρ‖ := (norm_mul _ _).trans_le (mul_le_of_le_one_right r0.le dv.2.2.1.le)
  have h' : A.LayerPlaceCondition N.toSubgroup V (ρ * ϖ) b := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h _ h.2.1 _ (mul_ne_zero h.1 ϖ0) rl
  have le : N'.toSubgroup ≤ N.toSubgroup := by rw [hN, hN']; exact k0_le _ n
  have nO : ∀ u ∈ N.toSubgroup, u ∈ O := fun u m => (hN ▸ m :).1
  have d := k0_as (V := V) gs k hN
  refine k0_inf le (fun M => ∃ b', A.LayerPlaceCondition M.toSubgroup V (ρ * ϖ) b') ⟨b, h'⟩ (fun M M' ⟨a, i⟩ ⟨a', i'⟩ => ⟨_, (s0 p X hp Q A M ⊥ V _ a i (k0_bot _ _ _)).2.2.1 M' a' i'⟩) fun u m o => ?_
  obtain ⟨χ, M, c1, c2, c3, c4, c5⟩ := k0_chi (p := p) N' le (fun a i c j => (hN'.ge (k0_cm _ _ a (nO a i) c (nO c j)) :)) (fun a i => (hN'.ge (pow_mem_valuesDivisibleSubgroup_succ _ _ a (hN.le i)) :)) m o
  refine ⟨M, ?_, c4, c5⟩
  have c6 : ∀ a ∈ N.toSubgroup, ∀ c, a⁻¹ * c ∈ N'.toSubgroup → χ c = χ a := fun a i c j => by
    rw [← mul_inv_cancel_left a c, (c2 a i).2 _ (le j), ((c3 _).1 (c4 j)).2, mul_one]
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := s1 p X hp Q A N _ V ρ b h d χ c1 c2 fun s i g j => by
    obtain ⟨-, κ, a, o⟩ := gs.2.2.2.2 s i.1
    rw [k0_kf.1 (dv.2.2.2.2.2 _ (c2 _ j.2).1) s i.1, (a.2 g j.1).2.2]
    exact c6 _ j.2 _ (hN'.ge (k0_kap a o (hN.le j.2)))
  have fl : y ^ p ∈ A.LayerFunctionSet N.toSubgroup := fun g j => by rw [map_pow, y1 g j, mul_pow, ← map_pow, (c2 _ j.2).1, map_one, one_mul]
  obtain ⟨g, g1, g2, g3⟩ := s2 p X hp Q A N _ V ρ b h d _ fl ((p : ℝ) ^ 2)⁻¹ (by positivity) (fun s i => by rw [map_pow, y2 s i]) fun W i => pow_mem (y4 W i) p
  rw [fixedField_inf_stabilizer_eq gs rt] at g1
  rw [place_ev_pow V.2.1 (y4 _ h.2.1.1), y3, one_pow] at g2
  replace g3 : ∀ W, A.IsNearbyPlace V ρ b W → ‖X.ev W y ^ p - g.eval ((X.ev W A.t - X.ev V A.t) / ρ)‖ ≤ ((p : ℝ) ^ 2)⁻¹ := fun W i => place_ev_pow W.2.1 (y4 _ i.1) p ▸ g3 W i
  have g4 : ∀ W, A.IsNearbyPlace V ρ b W → ‖g.eval ((X.ev W A.t - X.ev V A.t) / ρ)‖ = 1 := fun W i => by
    have e : ‖X.ev W y ^ p‖ = 1 := by rw [norm_pow, y5 W i, one_pow]
    have l := (g3 W i).trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ p1 two_ne_zero))
    rw [← sub_sub_cancel (X.ev W y ^ p) (g.eval _), sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, e]; exact l.ne'), norm_neg, e, max_eq_left l.le]
  have pt : ∀ z : Qb p, ‖z‖ ≤ 1 → ∃ W : A.P, A.IsNearbyPlace V ρ b W ∧ X.ev W A.t = X.ev V A.t + ρ * z ∧ (X.ev W A.t - X.ev V A.t) / ρ = z := fun z l => by
    obtain ⟨W, i, e⟩ := (h.2.2.2.1 (X.ev V A.t + ρ * z) (by simpa using mul_le_of_le_one_right r0.le l)).2.1
    exact ⟨⟨W, mem_places_over_compl_of_mem_sheet h i⟩, i, e, by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ h.1]⟩
  choose W w1 w2 w3 using fun z : {z // z ∈ Cu.Kf Γ ∧ ‖z‖ ≤ 1} => pt z z.2.2
  have w4 : ∀ z, X.ev (W z) A.t ∈ Cu.Kf Γ := fun z => w2 z ▸ add_mem (eval_coordinate_mem_fixedField gs rt) (mul_mem k z.2.1)
  choose q q1 q2 using fun z => H _ (w1 z) (k0_r2 s0 hp gs rt k hN h (w1 z) (w4 z))
  have a0 : ∀ z, X.ev (W z) y ≠ 0 := fun z => norm_pos_iff.1 (y5 _ (w1 z) ▸ one_pos)
  have key : ∀ z z', (q z : Q ⧸ N'.toSubgroup) = q z' → X.ev (W z') y / X.ev (W z) y ∈ Cu.Kf Γ := fun z z' e => by
    rw [← fixedField_inf_stabilizer_eq gs rt, k0_kf]
    intro s i
    obtain ⟨-, κ, a, o⟩ := gs.2.2.2.2 s i.1
    have f : ∀ z, ∃ v ∈ N.toSubgroup, X.res s (X.ev (W z) y) * χ v = X.ev (W z) y ∧ ∀ l, A.HasWeight₂ O 1 l → l v = l (q z) - l (κ (q z)) := fun z => by
      obtain ⟨g, j, e⟩ := exists_smul_eq_smul_of_res_eval_eq s0 hp h d (w1 z) i (k0_kf.1 (w4 z) s i.1)
      have ym := y4 _ (w1 z).1
      have π1 : A.π 1 = 1 := A.mp.ur _ V.2 _ (one_mem _) (one_smul _ _)
      refine ⟨_, j.2, ?_, fun l w => ?_⟩
      · have := ev_smul_apply_of_fixes_c (W z).2.1 (mem_Fx_insert_Cs_iff.1 (k0_geo j.1)).2 ym
        rw [y1 g j, ← e, place_ev_c_mul (Pl_smul_valuationSubring (W z).2.1 s) _ (y2 s i ▸ apply_mem_smul_valuationSubring_iff.2 ym)] at this
        rw [← ev_smul_apply_eq_res_ev (W z).2.1 s ym, y2 s i, mul_comm, this]
      · have := q2 z s i.1 κ ![1, g] l a (Fin.forall_fin_two.2 ⟨⟨⟨one_mem _, π1 ▸ O.one_mem⟩, (show s • V.1 = V.1 from i.2).trans (one_smul _ _).symm⟩, ⟨j.1, nO _ j.2⟩, e⟩) w
        simp [π1, trivial_cocycle_map_one w.1] at this
        linear_combination -this
    obtain ⟨v, v1, v2, v3⟩ := f z
    obtain ⟨v', v1', v2', v3'⟩ := f z'
    have e' := hN'.le (QuotientGroup.eq.1 e)
    have e2 := k0_le _ _ (k0_kap a o e')
    have := c6 v v1 v' (hN'.ge (k0_of_eq _ (mul_mem (inv_mem (nO _ v1)) (nO _ v1')) (inv_mem e2) fun l w => by
      rw [additive_cocycle_inv w.1 e2.1, trivial_cocycle_map_mul w.1 (inv_mem (nO _ v1)) (nO _ v1'), additive_cocycle_inv w.1 (nO _ v1), v3 l w, v3' l w, trivial_cocycle_map_mul w.1 (inv_mem e'.1) (o _ e'.1).1, additive_cocycle_inv w.1 e'.1, map_mul, map_inv,
        trivial_cocycle_map_mul w.1 (inv_mem (q1 z)) (q1 z'), trivial_cocycle_map_mul w.1 (inv_mem (o _ (q1 z)).1) (o _ (q1 z')).1, additive_cocycle_inv w.1 (q1 z), additive_cocycle_inv w.1 (o _ (q1 z)).1]
      ring))
    have n0 : χ v ≠ 0 := fun e => a0 z (by rw [← v2, e, mul_zero])
    rw [map_div₀, ← mul_div_mul_right _ _ n0, v2, ← this, v2']
  have : Nonempty {z // z ∈ Cu.Kf Γ ∧ ‖z‖ ≤ 1} := ⟨⟨0, zero_mem _, by simp⟩⟩
  have := Fintype.ofFinite (Q ⧸ N'.toSubgroup)
  obtain ⟨f, f0, f1⟩ := st p _ ϖ g (Finset.univ.image fun c => X.ev (W (Function.invFun (fun z => (q z : Q ⧸ N'.toSubgroup)) c)) y ^ p) hp dv
    (fun i => ⟨g1 i, k0_poly g g2 (fun z l e => by obtain ⟨W, i, -, j⟩ := pt z l; simpa [j, e] using g4 W i) i⟩) g2 fun z i l =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (q ⟨z, i, l⟩ : Q ⧸ N'.toSubgroup)), _, key _ ⟨z, i, l⟩ (Function.invFun_eq (f := fun z => (q z : Q ⧸ N'.toSubgroup)) ⟨⟨z, i, l⟩, rfl⟩), by
      rw [← mul_pow, mul_div_cancel₀ _ (a0 _), norm_sub_rev, ← le_div_iff₀ (by positivity), one_div]
      have := g3 _ (w1 ⟨z, i, l⟩)
      rwa [w3] at this⟩
  let F := f.comp (C ρ⁻¹ * (Polynomial.X - C (X.ev V A.t)))
  have F1 : ∀ z, F.eval z = f.eval ((z - X.ev V A.t) / ρ) := fun z => by simp [F, div_eq_inv_mul]
  have F2 : ∀ g ∈ A.J, g (aeval A.t F) = aeval A.t F := fun g j => apply_eq_self_of_mem_adjoin (k0_geo j) (IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _))
  have ev : ∀ U ∈ X.PP A.t (Metric.closedBall (X.ev V A.t) ‖ρ * ϖ‖), y * aeval A.t F ∈ U ∧ X.ev U (y * aeval A.t F) = X.ev U y * f.eval ((X.ev U A.t - X.ev V A.t) / ρ) := fun U i => by
    have a := y4 U (PP_mono (Metric.closedBall_subset_closedBall rl) i)
    have c := aeval_mem_and_ev_aeval i.1 i.2.1 F
    exact ⟨mul_mem a c.1, by rw [place_ev_mul i.1 a c.1, c.2, F1]⟩
  have e1 : X.ev V (y * aeval A.t F) = 1 := by rw [(ev _ h'.2.1.1).2, y3, sub_self, zero_div, ← coeff_zero_eq_eval_zero, f0, one_mul]
  have n0 : y * aeval A.t F ≠ 0 := fun e => by simp [e, place_ev_zero V.2.1] at e1
  have ac : ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, (g (y * aeval A.t F) = y * aeval A.t F ↔ χ (A.π g) = 1) := fun g j => by
    rw [map_mul, y1 g j, F2 g j.1, mul_assoc, mul_eq_right₀ n0, map_eq_one_iff _ X.c.injective]
  refine s3 p X hp Q A N ⊥ V _ b h' (k0_bot _ _ _) _ (y * aeval A.t F) (fun g => ⟨fun j => ⟨⟨j.1, ((c3 _).1 j.2).1⟩, (ac g ⟨j.1, ((c3 _).1 j.2).1⟩).2 ((c3 _).1 j.2).2⟩,
    fun j => ⟨j.1.1, (c3 _).2 ⟨j.1.2, (ac g j.1).1 j.2⟩⟩⟩) (fun g j => by rw [mul_pow, map_mul, fl g j, map_pow, F2 g j.1]) e1 (fun U i => (ev U i).1) fun U i => ?_
  have i' := sheet_subset_sheet_of_mem h.2.1 rl i
  rw [(ev _ i.1).2, mul_pow]
  refine k0_num hp (g3 U i') (g4 U i') (f1 _ ?_)
  rw [norm_div, div_le_iff₀' r0, ← norm_mul]
  exact mem_closedBall_iff_norm.1 i.1.2.2
theorem k0_of (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) (st : ST) (s0 : S0) (s1p : S1') (s2p : S2') (s3 : S3) : K0 := by
  obtain ⟨co, -, ga, we, zg⟩ := hR
  intro p _ X hp Q _ _ _ _ _ _ A O tg Γ V₀ ρ₀ b gs ⟨l₀, z₀, li⟩ rt₀ h₀
  by_contra H₀
  push Not at H₀
  have p1 := rw_p1 (p := p)
  obtain ⟨ϖ, dv⟩ := gs.2.2.1
  have ϖ0 : 0 < ‖ϖ‖ := lt_trans (by positivity) dv.2.1
  obtain ⟨⟨_, x, -, g1, g2⟩, -⟩ := zg p X hp Q A O tg
  let N : ℕ → OpenSubgroup Q := fun n => ⟨valuesDivisibleSubgroup (𝓛 := {l | A.HasWeight₂ O.toSubgroup 1 l}) (fun _ h => h.1) n, k0_open _ O.isOpen' g1 g2 n⟩
  obtain ⟨l, G, w, G0, hG⟩ : ∃ l G, A.HasWeight₂ O.toSubgroup 1 l ∧ G ≠ 0 ∧ ∀ V, A.bz 1 l V = X.ev V G := by
    obtain ⟨m, n, e, l, G, a, -, c, d, f⟩ := we p X hp Q A tg O
    cases n with
    | succ n => exact ⟨l 0, G 0, (d 0).1, a.ne_zero 0, (d 0).2⟩
    | zero =>
      obtain ⟨⟨u, v⟩, i, -⟩ := f _ (z₀ 0)
      have k := cocycle_finset_sum_and_form_sum (A := A) hp co O.toOpenSubgroup .univ (fun i => (c i).1.1) u
      refine (li.ne_zero 0 ((((co p X hp _ _ _ Q _ A.mp O.toOpenSubgroup).2 _ _ (z₀ 0)).1 _ _ (fun _ _ => rfl) fun s m => ?_).trans (k.2.trans (by simp [fun i => (c i).2])))).elim
      simpa using i s m
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h₀.1) dv.2.2.1
  rw [← norm_pow] at hm
  have r0 := pow_ne_zero m (norm_pos_iff.1 ϖ0)
  have k := pow_mem dv.1 m
  generalize ϖ ^ m = ρ at hm r0 k
  have h₁ : A.LayerPlaceCondition O.toSubgroup V₀ ρ b := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h₀ _ h₀.2.1 _ r0 hm.le
  have inj : Function.Injective fun j : ℕ => X.ev V₀ A.t + ρ * ϖ ^ j := fun i j e => pow_right_injective₀ ϖ0 dv.2.2.1.ne (by
    simpa using congrArg norm (mul_left_cancel₀ r0 (add_left_cancel e)))
  obtain ⟨j, hj⟩ := (inj.tendsto_cofinite.eventually (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.2 G G0)).exists
  obtain ⟨V, v1, v2⟩ := (h₁.2.2.2.1 (X.ev V₀ A.t + ρ * ϖ ^ j) (by simpa using mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ϖ0.le dv.2.2.1.le))).2.1
  lift V to A.P using mem_places_over_compl_of_mem_sheet h₁ v1
  have GV := ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 (hj V ⟨V.2.1, V.2.2.1, v2⟩)).2
  have rt := k0_r2 (N := O.toOpenSubgroup) s0 hp gs rt₀ k (k0_zero _).symm h₁ v1 (v2 ▸ add_mem (eval_coordinate_mem_fixedField gs rt₀) (mul_mem k (pow_mem dv.1 j)))
  have v3 := sheet_subset_sheet_of_mem h₀.2.1 hm.le v1
  have H : ∀ W, A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace O.toSubgroup Γ W → A.DivisorClassKillsWeightOne O.toSubgroup Γ ![1, -1] ![V, W] := fun W i o => by
    obtain ⟨a, a1, a2⟩ := H₀ V v3 rt
    obtain ⟨c, c1, c2⟩ := H₀ W (sheet_subset_sheet_of_mem v3 hm.le i) o
    refine ⟨a⁻¹ * c, mul_mem (inv_mem a1) c1, fun s m κ g l e f w => ?_⟩
    obtain ⟨g₀, u⟩ := rt₀ s m
    have e1 := a2 s m κ ![g₀, g 0] l e (Fin.forall_fin_two.2 ⟨u, f 0⟩) w
    have e2 := c2 s m κ ![g₀, g 1] l e (Fin.forall_fin_two.2 ⟨u, f 1⟩) w
    obtain ⟨-, κ', e', o⟩ := gs.2.2.2.2 s m
    obtain rfl := (ga p X hp Q A tg).2.1 s κ κ' e e'
    rw [map_mul, map_inv, trivial_cocycle_map_mul w.1 (inv_mem a1) c1, trivial_cocycle_map_mul w.1 (inv_mem (o _ a1).1) (o _ c1).1, additive_cocycle_inv w.1 a1, additive_cocycle_inv w.1 (o _ a1).1]
    simp at e1 e2 ⊢
    linear_combination e2 - e1
  have rl : ∀ n, ‖ρ * ϖ ^ n‖ ≤ ‖ρ‖ := fun n => by simpa using mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ϖ0.le dv.2.2.1.le)
  have h : ∀ n, A.LayerPlaceCondition O.toSubgroup V (ρ * ϖ ^ n) b := fun n => (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h₁ _ v1 _ (mul_ne_zero r0 (pow_ne_zero _ (norm_pos_iff.1 ϖ0))) (rl n)
  have I : ∀ n, ∃ c, A.LayerPlaceCondition (N n).toSubgroup V (ρ * ϖ ^ n) c := fun n => by
    induction n with
    | zero => exact ⟨b, (show (N 0).toSubgroup = O.toSubgroup from k0_zero (𝓛 := {l | A.HasWeight₂ O.toSubgroup 1 l}) fun _ h => h.1).symm ▸ h 0⟩
    | succ n ih =>
      obtain ⟨c, i⟩ := ih
      rw [pow_succ, ← mul_assoc]
      exact k0_step st s0 s1p s2p s3 hp gs dv rt (mul_mem k (pow_mem dv.1 n)) rfl rfl i fun W o =>
        H W (sheet_subset_sheet_of_mem (by simpa using (h 0).2.1) (rl n) (k0_sub s0 hp i (M := O.toOpenSubgroup) (fun _ m => m.1) (h n) o))
  obtain ⟨M, hM⟩ := O.toOpenSubgroup.isClosed.isCompact.exists_bound_of_continuousOn w.1.2.1
  obtain ⟨μ, hμ⟩ := NormedField.exists_lt_norm ℂ_[p] (max M 0)
  have μ0 := (le_max_right _ _).trans_lt hμ
  have pn : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have r1 := norm_pos_iff.2 r0
  have G1 : 0 < ‖(X.ev V G : ℂ_[p])‖ := norm_pos_iff.2 (by simpa using GV)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p ^ 12 * ‖μ‖ / (‖ρ‖ * ‖(X.ev V G : ℂ_[p])‖)) ((inv_lt_iff_one_lt_mul₀ (zero_lt_one.trans p1)).1 dv.2.1)
  obtain ⟨c, i⟩ := I n
  have s := cocycle_finset_sum_and_form_sum (A := A) hp co (N n) {()} (l := fun _ => l) (fun _ => d1_mono (N := (N n).toSubgroup) (fun _ m => m.1) w.1 fun _ _ => rfl) fun _ => (μ * p ^ n)⁻¹
  simp only [Finset.sum_singleton] at s
  have := norm_mul_norm_le_pow_twelve hp i co s.1 fun u ⟨_, v, a, e⟩ => by
    rw [Pi.smul_apply, e l w, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ pn), norm_mul, norm_inv, inv_mul_le_one₀ μ0]
    exact (hM v a).trans ((le_max_left _ _).trans hμ.le)
  rw [s.2, Pi.smul_apply, hG, smul_eq_mul] at this
  simp only [norm_mul, norm_inv, norm_pow, norm_prime_eq_inv₂] at this
  rw [div_lt_iff₀ (by positivity), mul_pow] at hn
  refine hn.not_ge (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this μ0.le))
  rw [inv_pow]
  field_simp
end ProPGrothendieck.HyperbolicCurves
