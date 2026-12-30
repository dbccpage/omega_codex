import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.ScalarCommutatorsGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.KoszulCocycleGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Nonvanishing

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix commutatorElement
theorem irreducibility_closed_holds : ProPGrothendieck.HyperbolicCurves.AIc := by
  rintro p _ Y S _ h x hs ch X A tg cs rfl ⟨-, zg, rk⟩ Γ gq nb S₀ l r R B fS fo ⟨co, b, b1, b2⟩ tr
  obtain ⟨h6, nz⟩ := succ_le_and_fo_ne_zero_of_rk_surface S hs tg cs rk
  obtain ⟨i, x0⟩ := nz l fo
  obtain ⟨n, e, en⟩ := exists_enumeratesComplementOfPair i
  have n3 := add_self_le_of_enumeratesComplementOfPair en
  have H := m4_H S hs i
  have := isDomain_subdiscRing S A subdiscAnalyticVanishing_holds hs ch tg cs
  have hl := fo.1
  obtain ⟨Ψ, F, hΨ, hF, F3⟩ := exists_koszul_cocycle_germs S hs hl i
  have d0 : ∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1 := by
    obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
    refine ⟨Ψ z0, fun u o => by rw [hΨ z0 z2, (fo.2 u).2 o, mul_zero, NormedSpace.exp_zero], fun v => ?_⟩
    have y := ((ex_holds₂ p ℂ_[p] Y.odd norm_one.le).1 _ 0 (norm_mul_line_le_inv hl z2 (u := x i) trivial) (by simp)).2.1
    rw [NormedSpace.exp_zero, ← hΨ z0 z2, v, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
    exact mul_ne_zero (norm_pos_iff.1 z1) x0 y
  obtain ⟨-, uq, gN, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and gq (near_exists_galois_action A tg)) (R' := (· ∈ X.PointwiseFixingSubgroup S₀)) ⟨S₀, fS, fun _ => id⟩
  choose κ' gκ using fun s : X.PointwiseFixingSubgroup T => (hT s s.2).1.2
  obtain ⟨κ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup T →* MulAut Y.Q, ⇑k = κ' := ⟨.mk' κ' fun a b => uq _ _ _ (gκ _) (galoisAction_mul (gκ a) (gκ b)), rfl⟩
  let D := Γ.subgroupOf (X.PointwiseFixingSubgroup T)
  have nD : D.Normal := ⟨fun g m s => ((hT s s.2).1.1.2 g).1 m⟩
  have tv : ∀ s ∈ D, IsTrivialOnHoms p ⊤ (κ s) := fun s m => (hT s s.2).1.1.1 m _ (gκ s)
  have dd : ∀ E ≤ D, E.Normal → (∀ g ∈ E.map κ, A.ActsByScalarsOnSubdisc g) ∨ A.HoldsGenericallyOnSubdisc (MatricesSpanTop ⊤ x i e (E.map κ)) := fun E le nm =>
    subdiscAutomorphismSubgroup_of_subdiscAnalyticVanishing subdiscAnalyticVanishing_holds p Y S ⊤ h x hs ch X A tg cs rfl (nonhyperellipticGenusSixCondition_holds p Y S ⊤ h x hs ch X A tg cs rfl zg.2.2.1 h6) n i e _ en d0 (by rintro _ ⟨s, m, rfl⟩; exact tv s (le m)) ⟨T, fT, fun s m k g => by
      rintro _ ⟨y, c, rfl⟩
      exact ⟨1, trivial, _, nm.1 y c ⟨s, m⟩, by rw [uq _ _ _ g (gκ ⟨s, m⟩), map_one, one_mul, map_mul, map_mul, map_inv]⟩⟩
  have bd : ∀ N : OpenSubgroup Y.Q, ¬ ∀ g ∈ (D.map κ : Set _), (∀ u, u⁻¹ * g u ∈ N) → A.ActsByScalarsOnSubdisc g := fun N o =>
    nb (nearOne_mono (nearOne_and (gN N).1 (R' := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, fT, fun _ => id⟩) fun s ⟨⟨k, a, c⟩, m⟩ w k' a' => uq _ _ _ a a' ▸ o k ⟨⟨s, m⟩, w, uq _ _ _ (gκ _) a⟩ c)
  obtain ⟨δ, -, ⟨ψ, p1, p2⟩, so⟩ := (dd ⁅D, D⁆ (Subgroup.commutator_le_left _ _) inferInstance).resolve_left fun sd =>
    (sd_near_one_of_group_commutators_scalar H en d0 ⟨0, by omega⟩ (by omega) (by rintro _ ⟨s, m, rfl⟩; exact tv s m) ((dd D le_rfl nD).resolve_left fun o => bd ⊤ fun g m _ => o g m) (by
      rintro _ ⟨s, m, rfl⟩ _ ⟨t, k, rfl⟩
      exact sd _ ⟨_, Subgroup.commutator_mem_commutator m k, map_commutatorElement κ s t⟩)).elim bd
  have tw : ∀ s : (⁅D, D⁆ : Subgroup _), IsTrivialOnHoms p ⊤ (κ s) := fun s => tv _ (Subgroup.commutator_le_left _ _ s.2)
  choose a ha using fun s => exists_analytic_matrix_eq_actionMatrix (e := e) H (tw s)
  obtain ⟨w0, w1⟩ := (properRingLawsAndGerms_holds p Y S ⊤ h x hs ch).2 l hl
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, dp_z0 hl.1, fun u o => (o trivial).elim⟩
  have tζ : Tr ζ := ⟨0, fun u _ => one_pow _⟩
  choose γ0 g2 g4 using fun φ : AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q) => ((w1 _ φ.1 (w0 φ.1 φ.2)).2.2 ζ tζ).1
  have g3 : ∀ φ, (γ0 φ, φ.1 ∘ Ψ) ∈ k2T p := fun φ => ⟨(g2 φ).1, fun z o => ((g2 φ).2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩
  let γ : AnalyticFunctionAlgebra₂ p ⊤ →+* ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl }
  have := charZero_of_injective_ringHom (f := (C : ℂ_[p] →+* _)) C_injective
  obtain ⟨rfl, U, V, c, c0, c1, c2⟩ := exists_coordinate_change (formalCocycleModule l) R (formalClassCoordinates l x i e) (pow_ne_zero 2 (coeff_zero_exp_sub_one_and_ne_zero x0).2) (fun k => F (e k)) (fun k => (hF _).1) (rc_id en hF) (fun _ T z _ o => map_formalCocycle_eq_sum_formalClassCoordinates hs H.U hl.1 en hF T z o)
    ((co _ (exp_sub_one_mem_formalCocycleModule hl.1)).2 ⟨1, one_ne_zero, 1, rfl⟩) (formalClassCoordinates_exp_sub_one _ _ _ _) (fun d m o => by
      obtain ⟨u, u0, v, q⟩ := (co d m).1 o
      simpa [formalClassCoordinates_exp_sub_one, u0] using congrArg (formalClassCoordinates l x i e) q) b b1 b2
  refine ⟨by omega, c1 B (eq_zero_of_trace_mul_spanning_eq_zero ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom) γ
    (fun φ q => (subdiscAnalyticVanishing_holds p Y S ⊤ h x hs ch X A tg cs rfl φ φ.2).1 l ζ fo tζ (fun _ _ => rfl) ((show γ0 φ = 0 from q) ▸ g2 φ) ψ p1) a
    (top_unique ((so ψ p1 p2).2.ge.trans (Submodule.span_mono ?_))) fun s => ?_)⟩
  · rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨⟨s, m⟩, ha ⟨s, m⟩ ψ⟩
  have w : ∀ u, l (κ s u) = l u := fun u => (tw s).2 l hl.1 u trivial
  have w' : ∀ u, l ((κ s).symm u) = l u := fun u => by rw [← w, MulEquiv.apply_symm_apply]
  have q : (a s).map γ = .of fun j k => formalClassCoordinates l x i e (F (e k) ∘ (κ s).symm) j := Matrix.ext fun j k => (g4 (a s j k) _ (by
    have := isGermAt_formalClassCoordinates_galois (e := e) (σ := 1) H.U (κ := κ s) (fun u => by simp [w, cyclotomicScalar, k2_1]) hl hΨ (fun k u => (F3 k u).2) (o := ζ) rfl j k
    rwa [show ga 1 = id from funext fun _ => k2_g1, ← show (a s j k).1 = _ from funext fun ψ => congrFun (congrFun (ha s ψ) j) k] at this)).symm
  rw [q, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  refine tr s.1.1 ?_ _ c _ (gκ s) ⟨c0, c2 (LinearMap.funLeft _ _ (κ s).symm) (funext fun u => by simp [w']) fun d m =>
    ⟨fun k => (m.1 k).comp (dp_sym (tw s).1), fun u v => by simp [m.2, w']⟩⟩
  have le : D.map (X.PointwiseFixingSubgroup T).subtype ≤ Γ ⊓ X.PointwiseFixingSubgroup S₀ := by
    rintro _ ⟨t, m, rfl⟩
    exact ⟨m, (hT t t.2).2⟩
  exact Subgroup.commutator_mono le le ((Subgroup.map_commutator _ _ _).le ⟨s, s.2, rfl⟩)
end ProPGrothendieck.HyperbolicCurves
