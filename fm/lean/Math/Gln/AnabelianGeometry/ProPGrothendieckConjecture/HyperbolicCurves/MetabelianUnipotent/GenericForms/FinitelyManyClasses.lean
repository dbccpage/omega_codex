import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Open.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ZerosLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {A : Cu X Q} {O : Subgroup Q} {Γ : Subgroup X.Au} {V : A.P} {ρ ϖ : Qb p} {b : X.Ω} {N N' : OpenSubgroup Q}
theorem exists_finite_classes_mod_prime_pow {J : Type} [Finite J] (M : Submodule ℤ_[p] (J → ℤ_[p])) (m : ℕ) : ∃ (I : Type) (_ : Finite I) (q : (J → ℤ_[p]) → I), ∀ a ∈ M, ∀ a' ∈ M, q a = q a' → ∃ c ∈ M, a' = a + (p : ℤ_[p]) ^ m • c := by
  obtain ⟨n, f, o⟩ := Module.Finite.exists_fin' ℤ_[p] M
  let r := Function.invFun (M.subtype ∘ₗ f)
  have e : ∀ a ∈ M, (f (r a)).1 = a := fun a i => Function.invFun_eq (f := M.subtype ∘ₗ f) ((o ⟨a, i⟩).imp fun _ => congrArg Subtype.val)
  refine ⟨Fin n → ZMod (p ^ m), inferInstance, fun a j => PadicInt.toZModPow m (r a j), fun a i a' i' h => ?_⟩
  choose c hc using fun j => Ideal.mem_span_singleton'.1 (PadicInt.ker_toZModPow (p := p) m ▸ (RingHom.sub_mem_ker_iff _).2 (congrFun h j).symm)
  refine ⟨_, (f c).2, ?_⟩
  rw [← e a i, ← e a' i', ← Submodule.coe_smul, ← Submodule.coe_add, ← map_smul, ← map_add]
  congr 2
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -hc j
theorem exists_padicInt_combination_of_mem_closure {n : ℕ} (T : Finset (Fin n → ℂ_[p])) {c} (h : c ∈ closure (AddSubgroup.closure (T : Set (Fin n → ℂ_[p])) : Set (Fin n → ℂ_[p]))) :
    ∃ a : T → ℤ_[p], ∑ t, zC p (a t) • t.1 = c := by
  classical
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous
  let φ : (T → ℤ_[p]) →+ Fin n → ℂ_[p] := .mk' (fun a => ∑ t, zC p (a t) • t.1) fun a a' => by simp [add_smul, Finset.sum_add_distrib]
  refine closure_minimal (t := φ.range) ((AddSubgroup.closure_le φ.range).2 fun t m => ⟨Pi.single ⟨t, m⟩ 1, ?_⟩) (isCompact_range (f := φ) ?_).isClosed h
  · simp [φ, Pi.single_apply, apply_ite]
  · exact continuous_finsetSum _ fun t _ => (cz.comp (continuous_apply t)).smul continuous_const
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_stabilizer_preserving_sheet_data (gs : A.IsLayerInertiaGroup O Γ) (k : ρ ∈ Cu.Kf Γ) (c : ∀ s ∈ Γ, ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, A.π (s * g * s⁻¹) ∈ N.toSubgroup) : ∀ s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1,
    s A.t = A.t ∧ s • V.1 = V.1 ∧ X.res s ρ = ρ ∧ ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, s * g * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup := fun s m => by
  obtain ⟨e, κ, a, -⟩ := gs.2.2.2.2 s m.1
  exact ⟨e, m.2, k0_kf.1 k s m.1, fun g i => ⟨(a.2 g i.1).1, c s m.1 g i⟩⟩
theorem liesOverRationalPointOutside_of_near_place (s0 : S0) (hp : p ≠ 2) (gs : A.IsLayerInertiaGroup O Γ) (rt : A.IsOrbitStablePlace O Γ V) (nO : ∀ u ∈ N.toSubgroup, u ∈ O) (d : ∀ s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1,
    s A.t = A.t ∧ s • V.1 = V.1 ∧ X.res s ρ = ρ ∧ ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, s * g * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup)
    (h : A.LayerPlaceCondition N.toSubgroup V ρ b) {W : A.P} (m : A.IsNearbyPlace V ρ b W) (e : X.ev W A.t ∈ Cu.Kf Γ) : A.IsOrbitStablePlace O Γ W := fun s hs => by
  obtain ⟨g, i, j, -⟩ := k0_del gs rt hs
  obtain ⟨g', i', j'⟩ := exists_smul_eq_smul_of_res_eval_eq s0 hp h d m j (k0_kf.1 e _ j.1)
  have : g' ∈ A.LayerAutomorphismSet O := ⟨i'.1, nO _ i'.2⟩
  rw [← gs.2.1] at i this ⊢
  exact ⟨g * g', mul_mem i this, by rw [mul_smul, ← j', mul_smul, smul_inv_smul]⟩
theorem exists_sheet_mul_uniformizer_of_finite_classes (st : ST) (s0 : S0) (s1 : S1') (s2 : S2') (s3 : S3) (hp : p ≠ 2) (gs : A.IsLayerInertiaGroup O Γ) (dv : IsDiscretelyValuedFullResidue (Cu.Kf Γ) ϖ) (rt : A.IsOrbitStablePlace O Γ V) (k : ρ ∈ Cu.Kf Γ)
    (le : N'.toSubgroup ≤ N.toSubgroup) (nO : ∀ u ∈ N.toSubgroup, u ∈ O) (cm : ∀ a ∈ O, ∀ c ∈ O, (a * c)⁻¹ * (c * a) ∈ N') (pw : ∀ a ∈ N.toSubgroup, a ^ p ∈ N')
    (kap : ∀ s ∈ Γ, ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, (A.π g)⁻¹ * A.π (s * g * s⁻¹) ∈ N'.toSubgroup) (h : A.LayerPlaceCondition N.toSubgroup V ρ b) {I : Type} [Finite I] (q : A.P → I)
    (H : ∀ W W', A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace O Γ W → A.IsNearbyPlace V ρ b W' → A.IsOrbitStablePlace O Γ W' → q W = q W' → ∀ s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1, ∀ g ∈ A.LayerAutomorphismSet O, ∀ g' ∈ A.LayerAutomorphismSet O,
      s • W.1 = g • W.1 → s • W'.1 = g' • W'.1 → (A.π g)⁻¹ * A.π g' ∈ N'.toSubgroup) : ∃ b', A.LayerPlaceCondition N'.toSubgroup V (ρ * ϖ) b' := by
  classical
  have p1 := rw_p1 (p := p)
  have p0 := (Fact.out : p.Prime).ne_zero
  have r0 := norm_pos_iff.2 h.1
  have ϖ0 : ϖ ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) dv.2.1)
  have rl : ‖ρ * ϖ‖ ≤ ‖ρ‖ := (norm_mul _ _).trans_le (mul_le_of_le_one_right r0.le dv.2.2.1.le)
  have h' : A.LayerPlaceCondition N.toSubgroup V (ρ * ϖ) b := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h _ h.2.1 _ (mul_ne_zero h.1 ϖ0) rl
  have d := exists_stabilizer_preserving_sheet_data (V := V) gs k fun s i g j => (mul_mem_cancel_left (inv_mem j.2)).1 (le (kap s i g j))
  refine k0_inf le (fun M => ∃ b', A.LayerPlaceCondition M.toSubgroup V (ρ * ϖ) b') ⟨b, h'⟩ (fun M M' ⟨a, i⟩ ⟨a', i'⟩ => ⟨_, (s0 p X hp Q A M ⊥ V _ a i (k0_bot _ _ _)).2.2.1 M' a' i'⟩) fun u m o => ?_
  obtain ⟨χ, M, c1, c2, c3, c4, c5⟩ := k0_chi (p := p) N' le (fun a i c j => cm a (nO a i) c (nO c j)) pw m o
  refine ⟨M, ?_, c4, c5⟩
  have c6 : ∀ a ∈ N.toSubgroup, ∀ c, a⁻¹ * c ∈ N'.toSubgroup → χ c = χ a := fun a i c j => by
    rw [← mul_inv_cancel_left a c, (c2 a i).2 _ (le j), ((c3 _).1 (c4 j)).2, mul_one]
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := s1 p X hp Q A N _ V ρ b h d χ c1 c2 fun s i g j => by
    rw [k0_kf.1 (dv.2.2.2.2.2 _ (c2 _ j.2).1) s i.1]
    exact c6 _ j.2 _ (kap s i.1 g j)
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
  have w5 := fun z => liesOverRationalPointOutside_of_near_place s0 hp gs rt nO d h (w1 z) (w4 z)
  have a0 : ∀ z, X.ev (W z) y ≠ 0 := fun z => norm_pos_iff.1 (y5 _ (w1 z) ▸ one_pos)
  have key : ∀ z z', q (W z) = q (W z') → X.ev (W z') y / X.ev (W z) y ∈ Cu.Kf Γ := fun z z' e => by
    rw [← fixedField_inf_stabilizer_eq gs rt, k0_kf]
    intro s i
    have f : ∀ z, ∃ g ∈ A.LayerAutomorphismSet N.toSubgroup, X.res s (X.ev (W z) y) * χ (A.π g) = X.ev (W z) y ∧ s • (W z).1 = g • (W z).1 := fun z => by
      obtain ⟨g, j, e⟩ := exists_smul_eq_smul_of_res_eval_eq s0 hp h d (w1 z) i (k0_kf.1 (w4 z) s i.1)
      have ym := y4 _ (w1 z).1
      refine ⟨_, j, ?_, e⟩
      have := ev_smul_apply_of_fixes_c (W z).2.1 (mem_Fx_insert_Cs_iff.1 (k0_geo j.1)).2 ym
      rw [y1 g j, ← e, place_ev_c_mul (Pl_smul_valuationSubring (W z).2.1 s) _ (y2 s i ▸ apply_mem_smul_valuationSubring_iff.2 ym)] at this
      rw [← ev_smul_apply_eq_res_ev (W z).2.1 s ym, y2 s i, mul_comm, this]
    obtain ⟨v, v1, v2, v3⟩ := f z
    obtain ⟨v', v1', v2', v3'⟩ := f z'
    have := c6 _ v1.2 _ (H _ _ (w1 z) (w5 z) (w1 z') (w5 z') e s i v ⟨v1.1, nO _ v1.2⟩ v' ⟨v1'.1, nO _ v1'.2⟩ v3 v3')
    have n0 : χ (A.π v) ≠ 0 := fun e => a0 z (by rw [← v2, e, mul_zero])
    rw [map_div₀, ← mul_div_mul_right _ _ n0, v2, ← this, v2']
  have : Nonempty {z // z ∈ Cu.Kf Γ ∧ ‖z‖ ≤ 1} := ⟨⟨0, zero_mem _, by simp⟩⟩
  have := Fintype.ofFinite I
  obtain ⟨f, f0, f1⟩ := st p _ ϖ g (Finset.univ.image fun c => X.ev (W (Function.invFun (fun z => q (W z)) c)) y ^ p) hp dv
    (fun i => ⟨g1 i, k0_poly g g2 (fun z l e => by obtain ⟨W, i, -, j⟩ := pt z l; simpa [j, e] using g4 W i) i⟩) g2 fun z i l =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (q (W ⟨z, i, l⟩))), _, key _ ⟨z, i, l⟩ (Function.invFun_eq (f := fun z => q (W z)) ⟨⟨z, i, l⟩, rfl⟩), by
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
theorem primitivesFromValuesAndPairing_holds : DiscClassesNotFinitelyGenerated := by
  obtain ⟨co, -, -, -, zg⟩ := j_R
  have s0 := j_s0
  intro p _ X hp Q _ _ _ _ _ _ A O tg Γ V₀ ρ₀ b r l T gs rt₀ h₀ ⟨i₀, nz⟩ hl
  by_contra H₀
  push Not at H₀
  have p1 := rw_p1 (p := p)
  obtain ⟨ϖ, dv⟩ := gs.2.2.1
  have ϖ0 : 0 < ‖ϖ‖ := lt_trans (by positivity) dv.2.1
  obtain ⟨⟨_, x, -, g1, g2⟩, -⟩ := zg p X hp Q A O tg
  have zl : ∀ l' ∈ Set.range l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l' := Set.forall_mem_range.2 fun i => (hl i).1
  let N : ℕ → OpenSubgroup Q := fun n => ⟨valuesDivisibleSubgroup zl n, k0_open _ O.isOpen' g1 g2 n⟩
  have kap : ∀ n, ∀ s ∈ Γ, ∀ g ∈ A.LayerAutomorphismSet (N n).toSubgroup, (A.π g)⁻¹ * A.π (s * g * s⁻¹) ∈ (N (n + 1)).toSubgroup := fun n s m g ⟨j, u, v, k, e⟩ => by
    obtain ⟨-, κ, a, o⟩ := gs.2.2.2.2 s m
    obtain ⟨w, i, f⟩ := (o v k).2
    rw [(a.2 g j).2.2]
    refine ⟨mul_mem (inv_mem u) (o _ u).1, w, i, Set.forall_mem_range.2 fun i => ?_⟩
    have q : X.res s • ((p : ℂ_[p]) ^ n) = p ^ n := by simpa using galois_smul_zC (X.res s) (p ^ n)
    rw [trivial_cocycle_map_mul (hl i).1 (inv_mem u) (o _ u).1, additive_cocycle_inv (hl i).1 u, (hl i).2 s m κ a _ u, e _ ⟨i, rfl⟩, galois_smul_mul_padicComplex₂, q, mul_left_comm, ← (hl i).2 s m κ a _ k, f _ (hl i).1]
    ring
  have fz := Set.not_infinite.1 (mt ((zeros_lemma_holds p X hp _ _ A.mp.rc.1 A.mp.rc.2.1).1 _ (((co p X hp _ _ _ Q _ A.mp O.toOpenSubgroup).2 _ _ (hl i₀).1).2.2.1 rfl)) nz)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h₀.1) dv.2.2.1
  rw [← norm_pow] at hm
  have r0 := pow_ne_zero m (norm_pos_iff.1 ϖ0)
  have k := pow_mem dv.1 m
  generalize ϖ ^ m = ρ at hm r0 k
  have h₁ : A.LayerPlaceCondition O.toSubgroup V₀ ρ b := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h₀ _ h₀.2.1 _ r0 hm.le
  have inj : Function.Injective fun j : ℕ => X.ev V₀ A.t + ρ * ϖ ^ j := fun i j e => pow_right_injective₀ ϖ0 dv.2.2.1.ne (by
    simpa using congrArg norm (mul_left_cancel₀ r0 (add_left_cancel e)))
  obtain ⟨j, hj⟩ := (inj.tendsto_cofinite.eventually fz.compl_mem_cofinite).exists
  obtain ⟨V, v1, v2⟩ := (h₁.2.2.2.1 (X.ev V₀ A.t + ρ * ϖ ^ j) (by simpa using mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ϖ0.le dv.2.2.1.le))).2.1
  lift V to A.P using mem_places_over_compl_of_mem_sheet h₁ v1
  have GV : A.bz 1 (l i₀) V ≠ 0 := fun e => hj ⟨V, e, v2⟩
  have rt := k0_r2 (N := O.toOpenSubgroup) s0 hp gs rt₀ k (k0_zero _).symm h₁ v1 (v2 ▸ add_mem (eval_coordinate_mem_fixedField gs rt₀) (mul_mem k (pow_mem dv.1 j)))
  have v3 := sheet_subset_sheet_of_mem h₀.2.1 hm.le v1
  let D : (T → ℤ_[p]) → X.Au → Fin r → ℂ_[p] := fun a s i => zC p (X.χ s) * X.res s • (∑ t, zC p (a t) • t.1) i - (∑ t, zC p (a t) • t.1) i
  have DD : ∀ a (t : ℤ_[p]) a' s i, D (a + t • a') s i = D a s i + zC p t * D a' s i := fun a t a' s i => by
    have : (∑ u, zC p ((a + t • a') u) • u.1) i = (∑ u, zC p (a u) • u.1) i + zC p t * (∑ u, zC p (a' u) • u.1) i := by
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simp only [D]
    rw [this, show ∀ x y : ℂ_[p], X.res s • (x + y) = X.res s • x + X.res s • y from smul_add _, galois_smul_mul_padicComplex₂, galois_smul_zC]
    ring
  have D0 : ∀ s i, D 0 s i = 0 := fun s i => by simpa using DD 0 1 0 s i
  let L : Submodule ℤ_[p] (T → ℤ_[p]) :=
    { carrier := {a | ∀ s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1, ∃ v ∈ O.toSubgroup, ∀ i, l i v = D a s i}
      zero_mem' := fun s _ => ⟨1, one_mem _, fun i => by rw [D0, trivial_cocycle_map_one (hl i).1]⟩
      add_mem' := fun {a a'} u u' s m => by
        obtain ⟨v, j, e⟩ := u s m
        obtain ⟨v', j', e'⟩ := u' s m
        exact ⟨_, mul_mem j j', fun i => by simpa [trivial_cocycle_map_mul (hl i).1 j j', e, e'] using (DD a 1 a' s i).symm⟩
      smul_mem' := fun t a u s m => by
        obtain ⟨v, j, e⟩ := u s m
        obtain ⟨c, f⟩ := g2 v j
        obtain ⟨w, j', f'⟩ := g1 (t • c)
        refine ⟨w, j', fun i => ?_⟩
        rw [← zero_add (t • a), DD, D0, ← e, f' _ (hl i).1, f _ (hl i).1]
        simp [Finset.mul_sum, mul_assoc] }
  have H : ∀ W, A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace O.toSubgroup Γ W → ∃ a, ∀ s ∈ Γ ⊓ MulAction.stabilizer X.Au V.1, ∀ g ∈ A.LayerAutomorphismSet O.toSubgroup, s • W.1 = g • W.1 → ∀ i, l i (A.π g) = D a s i := fun W i o => by
    obtain ⟨_, a1, a2⟩ := H₀ V v3 rt
    obtain ⟨_, c1, c2⟩ := H₀ W (sheet_subset_sheet_of_mem v3 hm.le i) o
    obtain ⟨a, rfl⟩ := exists_padicInt_combination_of_mem_closure T a1
    obtain ⟨c, rfl⟩ := exists_padicInt_combination_of_mem_closure T c1
    refine ⟨c + (-1 : ℤ_[p]) • a, fun s m g j e i => ?_⟩
    obtain ⟨g₀, u, w, y⟩ := k0_del gs rt₀ m.1
    have u' : g₀⁻¹ ∈ A.LayerAutomorphismSet O.toSubgroup := by rw [← gs.2.1] at u ⊢; exact inv_mem u
    have j' : g₀⁻¹ * g ∈ A.LayerAutomorphismSet O.toSubgroup := by rw [← gs.2.1] at u' j ⊢; exact mul_mem u' j
    have e1 := a2 _ w.1 _ u' i w.2 (by rw [mul_smul, show s • V.1 = V.1 from m.2])
    have e2 := c2 _ w.1 _ j' i w.2 (by rw [mul_smul, e, mul_smul])
    rw [show X.χ (g₀⁻¹ * s) = X.χ s from congrArg padicCyclotomicChar y, y] at e1 e2
    rw [A.mp.mul _ u'.1 _ j.1, trivial_cocycle_map_mul (hl i).1 u'.2 j.2] at e2
    rw [DD, map_neg, map_one]
    simp only [D]
    linear_combination e2 - e1
  choose! a H using H
  have aL : ∀ W, A.IsNearbyPlace V ρ b W → A.IsOrbitStablePlace O.toSubgroup Γ W → a W ∈ L := fun W i o s m => (o s m.1).elim fun g j => ⟨_, j.1.2, H W i o s m g j.1 j.2⟩
  have rl : ∀ n, ‖ρ * ϖ ^ n‖ ≤ ‖ρ‖ := fun n => by simpa using mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ϖ0.le dv.2.2.1.le)
  have h : ∀ n, A.LayerPlaceCondition O.toSubgroup V (ρ * ϖ ^ n) b := fun n => (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ h₁ _ v1 _ (mul_ne_zero r0 (pow_ne_zero _ (norm_pos_iff.1 ϖ0))) (rl n)
  have I : ∀ n, ∃ c, A.LayerPlaceCondition (N n).toSubgroup V (ρ * ϖ ^ n) c := fun n => by
    induction n with
    | zero => exact ⟨b, (show (N 0).toSubgroup = O.toSubgroup from k0_zero zl).symm ▸ h 0⟩
    | succ n ih =>
      obtain ⟨c, i⟩ := ih
      rw [pow_succ, ← mul_assoc]
      obtain ⟨F, _, q, hq⟩ := exists_finite_classes_mod_prime_pow L (n + 1)
      have sb : ∀ W, A.IsNearbyPlace V (ρ * ϖ ^ n) c W → A.IsNearbyPlace V ρ b W := fun W o =>
        sheet_subset_sheet_of_mem (by simpa using (h 0).2.1) (rl n) (k0_sub s0 hp i (M := O.toOpenSubgroup) (fun _ m => m.1) (h n) o)
      refine exists_sheet_mul_uniformizer_of_finite_classes (N := N n) st_holds s0 (s1p_of j_R s0) (s2p_of j_R s0) (s3_of j_R s0) hp gs dv rt (mul_mem k (pow_mem dv.1 n)) (k0_le zl n) (fun _ m => m.1) (k0_cm zl _) (pow_mem_valuesDivisibleSubgroup_succ zl n)
        (kap n) i (q ∘ a) fun W W' o u o' u' e s m g j g' j' f f' => ?_
      obtain ⟨y, y1, y2⟩ := hq _ (aL W (sb W o) u) _ (aL W' (sb W' o') u') e
      obtain ⟨v, v1, v2⟩ := y1 s m
      refine ⟨mul_mem (inv_mem j.2) j'.2, v, v1, Set.forall_mem_range.2 fun i => ?_⟩
      rw [trivial_cocycle_map_mul (hl i).1 (inv_mem j.2) j'.2, additive_cocycle_inv (hl i).1 j.2, H W (sb W o) u s m g j f, H W' (sb W' o') u' s m g' j' f', y2, DD, v2]
      simp
  have w := hl i₀
  obtain ⟨M, hM⟩ := O.toOpenSubgroup.isClosed.isCompact.exists_bound_of_continuousOn w.1.2.1
  obtain ⟨μ, hμ⟩ := NormedField.exists_lt_norm ℂ_[p] (max M 0)
  have μ0 := (le_max_right _ _).trans_lt hμ
  have pn : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have r1 := norm_pos_iff.2 r0
  have G1 : 0 < ‖A.bz 1 (l i₀) V‖ := norm_pos_iff.2 GV
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p ^ 12 * ‖μ‖ / (‖ρ‖ * ‖A.bz 1 (l i₀) V‖)) ((inv_lt_iff_one_lt_mul₀ (zero_lt_one.trans p1)).1 dv.2.1)
  obtain ⟨c, i⟩ := I n
  have s := cocycle_finset_sum_and_form_sum (A := A) hp co (N n) {()} (l := fun _ => l i₀) (fun _ => d1_mono (N := (N n).toSubgroup) (fun _ m => m.1) w.1 fun _ _ => rfl) fun _ => (μ * p ^ n)⁻¹
  simp only [Finset.sum_singleton] at s
  have := norm_mul_norm_le_pow_twelve hp i co s.1 fun u ⟨_, v, a, e⟩ => by
    rw [Pi.smul_apply, e _ ⟨i₀, rfl⟩, smul_eq_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ pn), norm_mul, norm_inv, inv_mul_le_one₀ μ0]
    exact (hM v a).trans ((le_max_left _ _).trans hμ.le)
  rw [s.2, Pi.smul_apply, smul_eq_mul] at this
  simp only [norm_mul, norm_inv, norm_pow, norm_prime_eq_inv₂] at this
  rw [div_lt_iff₀ (by positivity), mul_pow] at hn
  refine hn.not_ge (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this μ0.le))
  rw [inv_pow]
  field_simp
end ProPGrothendieck.HyperbolicCurves
