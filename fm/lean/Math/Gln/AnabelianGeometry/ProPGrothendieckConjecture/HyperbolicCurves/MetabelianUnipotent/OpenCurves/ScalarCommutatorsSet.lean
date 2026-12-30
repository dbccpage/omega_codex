import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.CoordinateSystems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.LineGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.NontrivialCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix commutatorElement
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} {x : Fin (r + 1) → Q}
theorem scalar_on_family_of_generic {O : Subgroup Q} (H : dp_H p O x) (r1 : 1 ≤ r) {n : MulAut Q} (t : IsTrivialOnHoms p O n) {R G : CharacterSpace₂ p O → Prop} (den : ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, (∀ ψ, G ψ → φ ψ = 0) → ∀ ψ, R ψ → φ ψ = 0)
    (h : ∀ ψ, G ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)) (ψ) (d : R ψ) : ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c) := by
  have nx := fun i => (H.ch n t.1 _).2 (H.U.1 i)
  by_cases e : ∀ i, ψ.1 (x i) = 1
  · have o : ∀ u ∈ O, ψ.1 u = 1 := fun u m => sub_eq_zero.1 (dp_ext H.U (dp_bd ψ.2.1) ψ.2.1 (fun i => by simp [e]) m)
    refine ⟨1, fun c z => ⟨0, fun u m => ?_⟩⟩
    simpa [sub_eq_zero] using t.2 c ⟨continuousOn_const, z.2.1, rfl, fun a k b l => ⟨by simp, by simpa [o a k] using (z.2.2.2 a k b l).2⟩⟩ u m
  obtain ⟨i, e⟩ := not_forall.1 e
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, ki⟩ := exists_ne i
  let D : Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun j => (fun ψ => ψ.1 (x j)) - 1
  let E : (Fin (r + 1) → ℂ_[p]) → Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun w j ψ => ec O x ψ.1 w (n (x j))
  let ν := D i * E (Pi.single k 1) k - D k * E (Pi.single k 1) i
  have dm : ∀ j, D j ∈ AnalyticFunctionAlgebra₂ p O := fun j => sub_mem (H.W _) (one_mem _)
  have em : ∀ w j, E w j ∈ AnalyticFunctionAlgebra₂ p O := fun w j => cocycle_value_mem_analyticFunctionAlgebra H w (nx j)
  have nm : ν ∈ AnalyticFunctionAlgebra₂ p O := sub_mem (mul_mem (dm _) (em _ _)) (mul_mem (dm _) (em _ _))
  have K : ∀ w j, (D i * (D i * E w j - w j • ν) - D j * (D i * E w i - w i • ν)) ψ = 0 := fun w j => by
    refine den _ (sub_mem (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _))) (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _)))) (fun ξ o => ?_) ψ d
    obtain ⟨a, f⟩ := h ξ o
    have g : ∀ w, ∃ b, ∀ j, E w j ξ = a * w j + b * D j ξ := fun w => (f _ (H.U.2 _ w ξ.2.1).1).imp fun b l j => by
      have := l _ (H.U.1 j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dp_val H.U ξ.2.1] at this
      exact eq_add_of_sub_eq' this
    obtain ⟨b, g1⟩ := g w
    obtain ⟨b', g2⟩ := g (Pi.single k 1)
    simp only [ν, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g1, g2, Pi.single_eq_same, Pi.single_eq_of_ne ki.symm]
    ring
  have n' : D i ψ ≠ 0 := sub_ne_zero.2 e
  refine ⟨ν ψ / D i ψ, fun c z => coboundary_of_proportional_on_basis H.U (by convert dp_lin 1 (ν ψ / D i ψ) (character_comp_of_isTrivialOnHoms H t ψ ▸ dp_comp H.ch t.1 z) z using 1; ext; simp) i e fun j => ?_⟩
  have l : ∀ j, c (n (x j)) = E (c ∘ x) j ψ := fun j => (H.U.2 _ _ ψ.2.1).2.2 c z rfl (nx j)
  have := K (c ∘ x) j
  change D i ψ * _ = D j ψ * _
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, l] at this ⊢
  field_simp
  linear_combination this
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p} {A : Cu X Q}
theorem sd_near_one_of_set_commutators_scalar (H : dp_H p ⊤ x) (r1 : 1 ≤ r) (pr : ∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, ∀ φ' ∈ AnalyticFunctionAlgebra₂ p ⊤, (∃ ψ, A.KillsWeightOneKernel ψ ∧ φ ψ ≠ 0) → (∀ ψ, A.KillsWeightOneKernel ψ → φ ψ * φ' ψ = 0) → ∀ ψ, A.KillsWeightOneKernel ψ → φ' ψ = 0) {D : Set (MulAut Q)} (t : ∀ g ∈ D, IsTrivialOnHoms p ⊤ g) (so : A.HoldsGenericallyOnSubdisc (AutomorphismSetConditionAt ⊤ x D))
    (sd : ∀ g ∈ D, ∀ k ∈ D, A.ActsByScalarsOnSubdisc ⁅g, k⁆) : ∃ N : OpenSubgroup Q, ∀ g ∈ D, (∀ u, u⁻¹ * g u ∈ N) → A.ActsByScalarsOnSubdisc g := by
  obtain ⟨δ, dL, ⟨ξ, d1, d2⟩, so⟩ := so
  have G : ∀ {ψ : CharacterSpace₂ p ⊤}, ψ.1 (x 0) ≠ 1 → scalarCommutatorHypotheses x ψ := fun {ψ} y => ⟨H.ch, H.U.1, sub_ne_zero.2 y, fun w => H.U.2 _ w ψ.2.1⟩
  have m : ∀ ψ, ∀ g ∈ D, g ∈ characterStabilizer₇ ψ := fun ψ g o => ⟨(t g o).1, character_comp_of_isTrivialOnHoms H (t g o) ψ⟩
  obtain ⟨N, hN⟩ := exists_openNormal_trace_ne_zero (G (so ξ d1 d2).1) r1 isOpen_univ
  refine ⟨N.toOpenSubgroup, fun g o c => ?_⟩
  obtain ⟨a, ha⟩ := dp_mat H (t g o)
  have ev : ∀ ψ, (normalizedActionMatrix x ψ g).trace = (ψ.1 (x 0) - 1)⁻¹ * a.trace.1 ψ := fun ψ => by rw [normalizedActionMatrix, Matrix.trace_smul, ← ha]; simp [Matrix.trace]
  have t0 := right_ne_zero_of_mul ((ev ξ).symm.trans_ne (hN g (m ξ g o) fun u => by
    have := inv_mem (c (g.symm u))
    rwa [mul_inv_rev, inv_inv, g.apply_symm_apply] at this))
  refine scalar_on_family_of_generic H r1 (t g o) (G := fun ψ => A.KillsWeightOneKernel ψ ∧ δ ψ ≠ 0 ∧ a.trace.1 ψ ≠ 0) (fun φ f z => pr _ a.trace.2 _ f ⟨ξ, d1, t0⟩
    (pr _ dL _ (mul_mem a.trace.2 f) ⟨ξ, d1, d2⟩ fun ψ d => ?_)) fun ψ ⟨d, y, z⟩ => ?_
  · rw [mul_eq_zero, mul_eq_zero, or_iff_not_imp_left, or_iff_not_imp_left]
    exact fun y w => z ψ ⟨d, y, w⟩
  have s := so ψ d y
  exact (mem_scalarActionSubgroup_iff (G s.1) (m ψ g o)).1 (scalarCommutator_key (G s.1) s (m ψ g o) ((ev ψ).trans_ne (mul_ne_zero (inv_ne_zero (G s.1).ne) z)) fun k w =>
    ⟨m ψ k w, (mem_scalarActionSubgroup_iff (G s.1) (mul_mem (mul_mem (mul_mem (m ψ k w) (m ψ g o)) (inv_mem (m ψ k w))) (inv_mem (m ψ g o)))).2 (sd k w g o ψ d)⟩)
theorem le_and_fo_ne_zero_of_rk_free (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p ⊤ x) (tg : A.IsProPGroupOfCurve₂) {n : ℕ} (rk : A.HasRank₂ ⊤ (n + 1)) : n ≤ r ∧ ∀ l, A.HasCommonWeightOneKernel l → ∃ i, l (x i) ≠ 0 := by
  obtain ⟨β, b⟩ : ∃ β : (Fin (r + 1) → ℂ_[p]) →ₗ[ℂ_[p]] A.P → ℂ_[p], ∀ {l}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = β (l ∘ x) :=
    ⟨(Matrix.of (A.yv ⊤ x 1)).mulVecLin, fun z => funext fun V => (rowsStatement_holds p X hp Q A ⊤ r x r1 fr).2.1 _ _ V z⟩
  obtain ⟨m, m1, m2⟩ := rk
  refine ⟨?_, fun l fo => not_forall.1 fun o => m2.ne_zero 0 ?_⟩
  · simpa using (LinearIndependent.of_comp β (v := fun i => m i ∘ x) (by rwa [funext fun i => b (m1 i)] at m2)).fintype_card_le_finrank
  obtain ⟨_, _, E, L, G, -, -, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  obtain ⟨a, ha, -⟩ := un _ (m1 0)
  have z : ∀ j u, L j u = 0 := fun j u => ((fo.2 u).1 (dp_ext (z3_H A hp r1 fr).U fo.1.1 (dp_z0 fo.1.1) o trivial)).2 _ (hl j).1 (hl j).1.1
  change A.bz 1 (m 0) = 0
  rw [b (m1 0), show m 0 ∘ x = ∑ j, a.1 j • E j ∘ x from funext fun k => by simp [ha _ trivial, z], map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, ← b (he j).1.1, (he j).2, smul_zero]
theorem scalar_commutators_set_of_lemmas (cd : CD5) (dd5 : OpenSubdiscAutomorphismSubgroup) : AIf := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ n y r1 fr rfl tg ok Γ gq nb S₀ l r R B fS fo ⟨co, b, b1, b2⟩ tr
  obtain ⟨h6, nz⟩ := le_and_fo_ne_zero_of_rk_free hp r1 fr tg ok.2.2
  obtain ⟨i, x0⟩ := nz l fo
  obtain ⟨x, fr, x0⟩ : ∃ x : Fin (n + 1) → Q, Fr p ⊤ x ∧ l (x 0) ≠ 0 := ⟨_, z3_perm fr (Equiv.swap 0 i), by simpa using x0⟩
  have H := z3_H A hp r1 fr
  have hl := fo.1
  obtain ⟨Ψ, hΨ, gj⟩ := z3_psi hp hl
  have dΨ : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → A.KillsWeightOneKernel (Ψ z) := fun z o u m => by rw [hΨ z o, (fo.2 u).2 m, mul_zero, NormedSpace.exp_zero]
  have d0 : ∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x 0) ≠ 1 := by
    obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
    refine ⟨Ψ z0, dΨ z0 z2, fun v => ?_⟩
    have y := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 (norm_mul_line_le_inv hl z2 (u := x 0) trivial) (by simp)).2.1
    rw [NormedSpace.exp_zero, ← hΨ z0 z2, v, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
    exact mul_ne_zero (norm_pos_iff.1 z1) x0 y
  obtain ⟨w0, w1⟩ := (ringLawsAndGerms_holds p Q ⊤ n x hp r1 fr).2 l hl
  choose γ0 g2 g4 using fun φ : AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q) => ((w1 _ φ.1 (w0 φ.1 φ.2)).2.2 _ tr_trivialGroupCharacter).1
  have g3 := fun φ => gj _ _ (g2 φ)
  let γ : AnalyticFunctionAlgebra₂ p ⊤ →+* ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl }
  have g0 : ∀ φ, γ φ = 0 ↔ ∀ ψ, A.KillsWeightOneKernel ψ → φ.1 ψ = 0 := fun φ => ⟨fun q => (cd p X hp Q A ⊤ n x r1 fr rfl tg φ φ.2).1 l _ fo tr_trivialGroupCharacter (fun _ _ => rfl) ((show γ0 φ = 0 from q) ▸ g2 φ),
    fun q => seriesOnDisc_fst_eq (g3 φ) (zero_mem _) fun z o => q _ (dΨ z o)⟩
  obtain ⟨-, uq, gN, -⟩ := galoisActionAndLayers_holds p X hp Q A tg
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and gq (gN ⊤).1) (R' := (· ∈ X.PointwiseFixingSubgroup S₀)) ⟨S₀, fS, fun _ => id⟩
  choose κ' gκ _ using fun s : X.PointwiseFixingSubgroup T => (hT s s.2).1.2
  obtain ⟨κ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup T →* MulAut Q, ⇑k = κ' := ⟨.mk' κ' fun a b => uq _ _ _ (gκ _) (galoisAction_mul (gκ a) (gκ b)), rfl⟩
  let D := Γ.subgroupOf (X.PointwiseFixingSubgroup T)
  have nD : D.Normal := ⟨fun g m s => ((hT s s.2).1.1.2 g).1 m⟩
  have tv : ∀ s ∈ D, IsTrivialOnHoms p ⊤ (κ s) := fun s m => (hT s s.2).1.1.1 m _ (gκ s)
  have dd : ∀ E ≤ D, E.Normal → (∀ g ∈ E.map κ, A.ActsByScalarsOnSubdisc g) ∨ A.HoldsGenericallyOnSubdisc (AutomorphismSetConditionAt ⊤ x (E.map κ)) := fun E le nm =>
    dd5 p X hp Q A ⊤ n x r1 fr rfl tg ok _ d0 (by rintro _ ⟨s, m, rfl⟩; exact tv s (le m)) ⟨T, fT, fun s m k g => by
      rintro _ ⟨y, c, rfl⟩
      exact ⟨1, trivial, _, nm.1 y c ⟨s, m⟩, by rw [uq _ _ _ g (gκ ⟨s, m⟩), map_one, one_mul, map_mul, map_mul, map_inv]⟩⟩
  have bd : ∀ N : OpenSubgroup Q, ¬ ∀ g ∈ (D.map κ : Set _), (∀ u, u⁻¹ * g u ∈ N) → A.ActsByScalarsOnSubdisc g := fun N o =>
    nb (nearOne_mono (nearOne_and (gN N).1 (R' := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, fT, fun _ => id⟩) fun s ⟨⟨k, a, c⟩, m⟩ w k' a' => uq _ _ _ a a' ▸ o k ⟨⟨s, m⟩, w, uq _ _ _ (gκ _) a⟩ c)
  obtain ⟨δ, -, ⟨ψ, p1, p2⟩, so⟩ := (dd ⁅D, D⁆ (Subgroup.commutator_le_left _ _) inferInstance).resolve_left fun sd =>
    (sd_near_one_of_set_commutators_scalar H r1 (fun φ a φ' a' ⟨ξ, c, c'⟩ o => (g0 ⟨φ', a'⟩).1 ((mul_eq_zero.1 ((map_mul γ ⟨φ, a⟩ _).symm.trans ((g0 _).2 o))).resolve_left fun z => c' ((g0 _).1 z ξ c)))
      (by rintro _ ⟨s, m, rfl⟩; exact tv s m) ((dd D le_rfl nD).resolve_left fun o => bd ⊤ fun g m _ => o g m) (by
      rintro _ ⟨s, m, rfl⟩ _ ⟨t, k, rfl⟩
      exact sd _ ⟨_, Subgroup.commutator_mem_commutator m k, map_commutatorElement κ s t⟩)).elim bd
  have tw : ∀ s : (⁅D, D⁆ : Subgroup _), IsTrivialOnHoms p ⊤ (κ s) := fun s => tv _ (Subgroup.commutator_le_left _ _ s.2)
  have w : ∀ (s : (⁅D, D⁆ : Subgroup _)) u, l (κ s u) = l u := fun s u => (tw s).2 l hl.1 u trivial
  choose a ha using fun s => dp_mat H (tw s)
  obtain ⟨M, F, m1, -, hF, m2, -⟩ := line_germs_det_ne_zero A hp r1 fr hl x0 (fun s : (⁅D, D⁆ : Subgroup _) => s.1.1) (κ.comp (Subgroup.subtype _)) (fun s => gκ s) 1 (fun s u => by simp [w, cyclotomicScalar, k2_1]) ⊤ fun s _ => w s
  have := charZero_of_injective_ringHom (f := (C : ℂ_[p] →+* _)) C_injective
  obtain ⟨rfl, U, V, c, c0, c1, c2⟩ := exists_coordinate_change (formalCocycleModule l) R (freeClassCoordinates l x) (z3_d x0) F (fun k => (hF _).1) (fun k => funext fun j => by
      have f : ∀ i, F k (x i) = _ := congrFun (hF k).2
      simp [freeClassCoordinates, f, Pi.single_apply, (Fin.succ_ne_zero _).symm]) (fun _ T z _ o j => by
      simpa [z, mul_comm] using congrFun (congrArg T (z3_T H.U hl.1 hF o)) j)
    ((co _ (exp_sub_one_mem_formalCocycleModule hl.1)).2 ⟨1, one_ne_zero, 1, rfl⟩) (z3_P0 _ _) (fun d m o => by
      obtain ⟨u, u0, v, q⟩ := (co d m).1 o
      have := congrArg (freeClassCoordinates l x) q
      rw [map_smul, map_smul, z3_P0, smul_zero] at this
      exact (smul_eq_zero.1 this).resolve_left u0) b b1 b2
  refine ⟨by omega, c1 B (eq_zero_of_trace_mul_spanning_eq_zero ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom) γ (fun φ q => (g0 φ).1 q ψ p1) a
    (top_unique ((so ψ p1 p2).2.ge.trans (Submodule.span_mono ?_))) fun s => ?_)⟩
  · rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨⟨s, m⟩, ha ⟨s, m⟩ ψ⟩
  have w' : ∀ u, l ((κ s).symm u) = l u := fun u => by rw [← w s, MulEquiv.apply_symm_apply]
  have q : (a s).map γ = .of fun j k => freeClassCoordinates l x (F k ∘ (κ s).symm) j := Matrix.ext fun j k => (g4 (a s j k) _ (by
    rw [show (a s j k).1 = _ from funext fun ψ => congrFun (congrFun (ha s ψ) j) k]
    exact m1 s j k)).symm.trans (m2 s trivial j k)
  rw [q, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  refine tr s.1.1 ?_ _ c _ (gκ s) ⟨c0, c2 (LinearMap.funLeft _ _ (κ s).symm) (funext fun u => by simp [w']) fun d m =>
    ⟨fun k => (m.1 k).comp (dp_sym (tw s).1), fun u v => by simp [m.2, w']⟩⟩
  have le : D.map (X.PointwiseFixingSubgroup T).subtype ≤ Γ ⊓ X.PointwiseFixingSubgroup S₀ := by
    rintro _ ⟨t, m, rfl⟩
    exact ⟨m, (hT t t.2).2⟩
  exact Subgroup.commutator_mono le le ((Subgroup.map_commutator _ _ _).le ⟨s, s.2, rfl⟩)
end ProPGrothendieck.HyperbolicCurves
