import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.ContinuityAtHomomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {hh : ℕ} {x : Ix hh → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂)
def exponentialGermFunctions (L : Set ℂ_[p]) : Subring (ℂ_[p] → ℂ_[p]) := (k2T p ⊓ (ExponentialSumRing L).comap (RingHom.fst _ _)).map (RingHom.snd _ _)
theorem mem_exponentialGermFunctions {L : Set ℂ_[p]} {F : ℂ_[p] → ℂ_[p]} : F ∈ exponentialGermFunctions L ↔ ∃ f ∈ ExponentialSumRing L, (f, F) ∈ k2T p := ⟨by rintro ⟨⟨f, _⟩, a, rfl⟩; exact ⟨f, a.2, a.1⟩, fun ⟨f, a, b⟩ => ⟨(f, F), ⟨b, a⟩, rfl⟩⟩
include S fr tg
set_option maxHeartbeats 800000 in
theorem exponentialGerm_operator_condition (da : RowDerivativeAnalytic) (nc : ∀ V, ¬ A.IsCuspPlace V) (nh : A.NonhyperellipticSeparation) {T} (hT : p3O ⊤ T) (ct : isContinuousAtHoms T) (k : ℕ)
    (gj : ∀ l i j u, IsBoundedHom ⊤ l → ∃ f ∈ ExponentialSumRing (l '' (⊤ : Subgroup Y.Q)), IsGermAt l (trivialSurfaceCharacter Y) (fun ψ => T (kc ⊤ x i ψ.1 j) u) f)
    (ei : HoldsNearIdentity₃ X fun s => ∀ κ (ψ' : CharacterSpace₂ p ⊤) ψ c c', A.IsCompatibleAutomorphismPair s κ → A.KillsWeightOneKernel ψ' → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ'.1 c' → (∀ u, c' (κ u) = X.res s • c u) →
      ∃ α β : ℂ_[p], ∀ u, (α • c' + (β • (ψ'.1 - 1) + 0) + (cyclotomicScalar (X.res s) ^ k)⁻¹ • T c') (κ u) = X.res s • T c u) : A.PreservesOrthogonalVanishing x T := by
  intro l n V lp b0 l' zl' o' b'
  have hp := Y.odd
  have hl := lp.1
  have z1 : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (T c) := fun z => cocycle_map_of_map_character_sub_one_eq_zero hT z fun u n => by rw [sub_self, p3_z0 hT n]
  have lin : ∀ {ψ c c'} (a : ℂ_[p]), NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c' → T (a • c + c') = a • T c + T c' := fun a z z' => funext fun u => hT.lin _ _ _ a z z' u trivial
  have bz0 : ∀ {ψ c}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c → ∀ W, A.bz ψ 0 W = 0 := fun z W => by simpa using twistedForm_smul_add A hp W 1 (dp_z0 z) (dp_z0 z)
  obtain ⟨i₀, x0⟩ : ∃ i, l (x i) ≠ 0 := Function.ne_iff.1 fun e => by
    obtain ⟨G, ⟨-, -, ze⟩, hG⟩ := lp.2.2.1
    obtain rfl : l = 0 := funext fun u => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 hh x fr).2.2.1 _ _ _ _ hl.1 (d1_zero _) rfl).2 e trivial
    exact not_forall_conjugate_finite_places V fun W => ((ze W).1 ((algebraMap (Qb p) ℂ_[p]).injective (((hG W).symm.trans (bz0 hl.1 W)).trans (map_zero _).symm))).imp fun _ => .inl
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, ψ.1 u = NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl (trivialSurfaceCharacter Y) o).imp fun _ a _ u => (a u trivial).trans (one_mul _)
    · exact ⟨trivialSurfaceCharacter Y, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  obtain ⟨gR, bz⟩ := coboundary_of_rows_vanish_on_line S fr tg lp hΨ (i₀ := i₀)
  have zm : ∀ (z : ℂ_[p]) {m : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (z • m) := fun z m w => by simpa using d1_lin z w (d1_zero _)
  have t0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, T ((Ψ z).1 - 1) u = (Ψ z).1 u * (z • T l) u := fun z o u =>
    (hT.ex l (trivialSurfaceCharacter Y) z _ hl ⟨0, fun _ _ => one_pow _⟩ o (fun u _ => (hΨ z o u).trans (one_mul _).symm) u trivial).trans (mul_assoc _ _ _)
  have DT : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 c → IsFirstOrderDeformation₂ (Ψ z).1 (z • T l) c (T c) := fun z o c w =>
    ⟨w, zm z (z1 hl.1), continuousOn_univ.1 (hT.con _ _ w), fun a b => by rw [hT.lb _ _ w a trivial b trivial, t0 z o, add_right_comm]⟩
  have tn : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → A.g6n (Ψ z).1 (z • T l) (V 0) = 0 := fun z o => by
    rw [twistedDirection_eq_form_of_exp A hp _ (Ψ z).2.1 (zm z hl.1) (fun u => norm_mul_line_le_inv hl o trivial) (hΨ z o) (zm z (z1 hl.1)), ← add_zero (z • T l), twistedForm_smul_add A hp _ z (z1 hl.1) (d1_zero _), b0, bz0 hl.1]; simp
  have key := @row_parallel_row_at_first_zero p _ X Y S hh x fr A tg i₀ l n V lp Ψ hΨ x0 k (fun z c => A.co (Ψ z).1 (z • T l) c (T c) (V 0))
    (fun z o => ⟨fun c c' _ e => by rw [show c = c' from funext fun u => e trivial], fun a c c' w w' => by
      beta_reduce; rw [lin a w w', corner_smul_add A hp _ a (DT z o w) (DT z o w')], (corner_coboundary A hp _ (DT z o (cocycle_character_sub_one₂ (Ψ z).2.1)) (t0 z o)).trans (tn z o)⟩) (fun j => ?_)
    (nearOne_mono ei fun s H κ g z z' c c' Γ st g1 g2 o o' w w' e b => ?_)
  · have n := fun z o u => norm_exp_sub_one_and_norm_exp_le hp (norm_mul_line_le_inv hl (z := z) o (u := u) trivial)
    have n' : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, ‖(Ψ z).1 u - 1‖ ≤ ‖z‖ := fun z o u => hΨ z o u ▸ ((n z o u).1.trans (norm_mul _ _)).trans_le (mul_le_of_le_one_right (norm_nonneg z) (hl.2 u trivial))
    have t1 : TendstoUniformly (fun z => (Ψ z).1) 1 (𝓝[≠] 0) := tendstoUniformly_of_norm_sub_le (tendsto_nhdsWithin_of_tendsto_nhds tendsto_norm_zero) (eventually_ne_zero_and_norm_lt_inv.mono fun z o => n' z o.2)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (z1 hl.1).2.1
    have lm : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → sy (l ∘ x) (c ∘ x) = 0 → ∃ t ≠ (0 : ℂ_[p]), ∃ γ : ℂ_[p] → Y.Q → ℂ_[p], (∀ᶠ z in 𝓝[≠] 0, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 (γ z)) ∧
        Tendsto (fun z => A.bz (Ψ z).1 (γ z) (V 0)) (𝓝[≠] 0) (𝓝 (t * A.bz 1 c (V 0))) ∧ Tendsto (fun z => A.co (Ψ z).1 (z • T l) (γ z) (T (γ z)) (V 0)) (𝓝[≠] 0) (𝓝 (t * A.bz 1 (T c) (V 0))) := fun c w o => by
      obtain ⟨t, t0, hb⟩ := exists_smul_isBoundedHom w
      obtain ⟨γ, a, b⟩ := exists_cocycle_family_tendstoUniformly S fr hΨ hl x0 hb (by rw [add_zero]; exact (symplecticForm_smul_right₂ t _ _).trans (mul_eq_zero_of_right _ o))
      have c1 := tendsto_corner_of_tendstoUniformly A hp (V 0) (μ := 0) (γ := 0) (a.mono fun z w => firstOrderCocycle_zero_of_cocycle w (d1_zero _)) (d1_zero _) hb.1 t1 (by rw [mul_zero]; exact tendsto_const_nhds.tendstoUniformly_const)
        tendsto_const_nhds.tendstoUniformly_const b
      have c2 := tendsto_corner_of_tendstoUniformly A hp (V 0) ((a.and eventually_ne_zero_and_norm_lt_inv).mono fun z w => DT z w.2.2 w.1) hb.1 (z1 hb.1) t1 (tendstoUniformly_of_norm_sub_le (b := fun z => ‖z‖ * B)
        (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_norm_zero (E := ℂ_[p]))).mul_const B) (eventually_ne_zero_and_norm_lt_inv.mono fun z o u => by
          simpa [hΨ z o.2] using norm_mul_le_mul_of_le_of_le (n z o.2 u).2 (norm_mul_le_mul_of_le_of_le (le_refl ‖z‖) (hB u trivial)))) b
        (ct _ γ _ ((a.and eventually_ne_zero_and_norm_lt_inv).mono fun z w => ⟨w.1, fun u => (n' z w.2.2 u).trans w.2.2.le⟩) hb b)
      rw [twistedForm_smul_add A hp _ t w (d1_zero _), bz0 w, add_zero] at c1
      rw [lin t w (d1_zero _), twistedForm_smul_add A hp _ t (z1 w) (z1 (d1_zero _)), show T 0 = 0 from funext fun u => p3_z0 hT trivial, bz0 w, add_zero] at c2
      exact ⟨t, t0, γ, a, c1.congr' (a.mono fun z w => corner_zero_eq_form A hp _ (firstOrderCocycle_zero_of_cocycle w (d1_zero _))), c2⟩
    obtain ⟨c, w, o, b⟩ := exists_orthogonal_hom_form_ne_zero S fr tg nc nh lp.2.1 (V 0)
    obtain ⟨t, t0, γ, a1, a2, a3⟩ := lm c w o
    obtain ⟨t', t0', γ', a1', a2', a3'⟩ := lm l' zl' o'
    simpa [b', b, t0, t0'] using tendsto_nhds_unique ((a3'.mul a2).congr' ((eventually_ne_zero_and_norm_lt_inv.and (a1'.and a1)).mono fun z w => key w.1.2 w.1.1 w.2.1 w.2.2)) (a3.mul a2')
  · obtain ⟨f, f1, f2, f3⟩ := da p Y S ⊤ hh x fr characteristic_top_surfaceGroup X A tg nc rfl l (T l) i₀ j (V 0) hl (z1 hl.1)
    have s1 : ∀ u a, (fun z => NormedSpace.exp (z * l u) * a) ∈ exponentialGermFunctions (Set.range l) := fun u a => by
      have := mul_mem (exp_mem_seriesOnDisc (hl.2 u trivial)) (C_mem_seriesOnDisc a)
      exact mem_exponentialGermFunctions.2 ⟨_, exp_mul_C_mem_exponentialRing (Set.mem_range_self (f := l) u) a, this⟩
    have s2 : (fun z => z) ∈ exponentialGermFunctions (Set.range l) := mem_exponentialGermFunctions.2 ⟨.X, Subring.subset_closure fun ρ => ⟨1, fun _ => ⟨0, 1, dp_one hl.1⟩, fun _ => .X, |ρ|, fun _ k => by
        rw [coeff_X]; split_ifs with o <;> simp [o, le_abs_self], by simp [expSeries_zero₃]⟩, ⟨(p : ℝ)⁻¹, fun k => by rw [coeff_X]; split_ifs with o <;> simp [o]⟩, fun z _ => mp_X z⟩
    have s5 : sv f ∈ exponentialGermFunctions (Set.range l) := mem_exponentialGermFunctions.2 ⟨f, f1, f2, fun _ _ => rfl⟩
    have s3 := fun j => mem_exponentialGermFunctions.2 (gR 0 j)
    have s4 := fun i => mem_exponentialGermFunctions.2 (exists_series_pair_of_isGermAt hΨ (gj l i₀ j (x i) hl))
    refine (mem_exponentialGermFunctions.1 (add_mem (mul_mem (sub_mem (s1 (x i₀) 1) (one_mem _)) s5) (sub_mem
      (sum_mem (t := Finset.univ) fun i _ => sub_mem (mul_mem (s3 (.inl i)) (s4 (.inr i))) (mul_mem (s3 (.inr i)) (s4 (.inl i))))
      (mul_mem s2 (sub_mem (mul_mem (s1 (x i₀) (T l (x i₀))) (s3 j)) (mul_mem (s1 (x j) (T l (x j))) (s3 i₀))))))).imp fun F a => ⟨a.1, a.2.1, fun z o => (a.2.2 z o).trans ?_⟩
    obtain ⟨d, d1, d2, d3⟩ := f3 z _ o (hΨ z o)
    have e1 := corner_smul_add A hp (V 0) (-1) d1 (DT z o d1.1)
    have e2 := firstOrderCocycle_smul_add (-1) d1 (DT z o d1.1)
    rw [neg_one_smul, neg_add_cancel, neg_one_smul, neg_add_eq_sub] at e1 e2
    have e3 := (koszulCocycleRows_holds p Y S ⊤ hh x fr characteristic_top_surfaceGroup X A i₀ i₀).2.1 _ _ _ (cocycle_of_firstOrderCocycle_zero e2) ((bz z o).1 0)
    rw [← corner_zero_eq_form A hp _ e2, e1, d3, show (_ - d) ∘ x = _ ∘ x - d ∘ x from rfl, symplecticForm_sub_right, d2, symplecticForm_koszulVector] at e3
    simp only [sy, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Finset.sum_apply, ← hΨ z o, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at e3 ⊢
    linear_combination -e3
  · obtain ⟨α, β, H⟩ := H κ (Ψ z) _ c c' Γ (fun a m => by rw [hΨ z o, m.2 l lp.2.1 hl.1, mul_zero, NormedSpace.exp_zero]) w w' fun u => (e u).2
    have z2 := d1_lin β (cocycle_character_sub_one₂ w') (Ψ z).2.1
    have D := firstOrderCocycle_smul_direction (cyclotomicScalar (X.res s) ^ k)⁻¹ (DT z o w')
    have e1 := corner_smul_add A hp (V 0) 1 (firstOrderCocycle_zero_of_cocycle (d1_lin α w' z2) D.2.1) D
    have e2 := firstOrderCocycle_smul_add 1 (firstOrderCocycle_zero_of_cocycle (d1_lin α w' z2) D.2.1) D
    rw [one_smul, one_smul, zero_add] at e1 e2
    rw [← corner_galois_equivariant A hp (V 0) (DT z' o' w) e2 Γ st g1 g2 (fun u => ⟨(e u).1, (e u).2, H u⟩) ((bz z' o').1 0) (tn z' o') b, e1, corner_smul_direction A hp _ _ (DT z o w'),
      corner_zero_eq_form A hp _ (firstOrderCocycle_zero_of_cocycle (d1_lin α w' z2) D.2.1), twistedForm_smul_add A hp _ α w' z2, twistedForm_smul_add A hp _ β (cocycle_character_sub_one₂ w') (Ψ z).2.1, b, (bz z o).1 0, bz0 w']
    have := cyclotomicScalar_ne_zero (X.res s)
    field_simp
    ring
end
section
variable {p : ℕ} [Fact p.Prime] {I Q : Type} [Group Q] (θ : I →₀ ℂ_[p]) (f : I → MulAut Q)
theorem logCombination_eq_linearCombination : lw (θ.mapDomain f) = Finsupp.linearCombination ℂ_[p] (lg ∘ f) θ := by
  rw [← Finsupp.linearCombination_mapDomain]
  exact funext fun f => by simp [Finsupp.linearCombination_apply, lw, Finsupp.sum]
theorem logCombination_conj_sub_smul [TopologicalSpace Q] (τ : I → I) {κ : MulAut Q} (t : ∀ e, f (τ e) = κ * f e * κ⁻¹) (h : ∀ e ∈ θ.support, quotientsConvergeUniformly p ⊤ (f e)) (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) {ψ c c' : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c)
    (e : ∀ u, c' (κ u) = σ • c u) (u : Q) : lw ((∑ e ∈ θ.support, Finsupp.single (τ e) (σ • θ e) - a • θ).mapDomain f) c' (κ u) = σ • lw (θ.mapDomain f) c u - a * lw (θ.mapDomain f) c' (κ u) := by
  rw [logCombination_eq_linearCombination, logCombination_eq_linearCombination, map_sub, map_smul, map_sum]
  refine congrArg₂ (fun a b : ℂ_[p] => a - b) ?_ rfl
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, t]
  refine Eq.trans (Finset.sum_congr rfl fun i m => ?_) (map_sum (galoisExtendCompletion σ) _ _).symm
  rw [map_mul]
  refine congrArg (_ * ·) (log_eq_of_tendsto_autDifferenceQuotient ((((galoisExtendCompletion_continuous σ).tendsto _).comp (((h i m).2 ψ c z).tendsto_at (x := u) trivial)).congr fun k => ?_))
  simp only [autDifferenceQuotient, Function.comp_apply, conj_pow, MulAut.mul_apply, MulAut.inv_apply_self, e, map_mul, map_inv₀, map_pow, map_natCast, map_sub]
  rfl
end
theorem g6_of (da : ProPGrothendieck.HyperbolicCurves.RowDerivativeAnalytic) (d2p : ProPGrothendieck.HyperbolicCurves.D2') : ProPGrothendieck.HyperbolicCurves.G6 := by
  rintro p _ Y S _ h x fr ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd
  obtain ⟨S₁, f₁, sm, sc⟩ := d2p p Y S ⊤ h x fr ch X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd
  obtain ⟨h₀, x₀, fr₀⟩ := (systemsCocyclesSecondHomology_holds p Y₀ ⊤).1 isOpen_univ
  refine ⟨S₁, f₁, fun θ k sp ev => ?_⟩
  have sK : ∀ e ∈ θ.support, ActsTriviallyOnFrattiniQuotient p ⊤ e.1 ∧ ActsTriviallyOnFrattiniQuotient p ⊤ e.2 := fun e m => by
    obtain ⟨s, m, a, b⟩ := sp e m
    obtain ⟨μ, κ, a', b', c⟩ := sm s m
    rwa [(galoisActionAndLayers_holds p X Y.odd _ A₀ tg₀).2.1 _ _ _ a a', (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 _ _ _ b b']
  have cK := fun e m => quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 S fr ch (sK e m).2
  have mT : lw (θ.mapDomain Prod.snd) ∈ Submodule.span ℂ_[p] ((lg ∘ Prod.snd) '' θ.support) := (Finsupp.mem_span_image_iff_linearCombination _).2 ⟨θ, Set.Subset.rfl, (logCombination_eq_linearCombination ..).symm⟩
  refine exponentialGerm_operator_condition S fr tg da nc nh (condition_of_mem_span_operators (by rintro _ ⟨e, m, rfl⟩; exact p3_op Y.odd ch (cK e m)) _ mT) (isContinuousAtHoms_of_mem_span (by rintro _ ⟨e, m, rfl⟩; exact isContinuousAtHoms_logarithm S fr (sK e m).2) _ mT) k
    (fun l i j v hl => exists_isGermAt_of_mem_span hl _ (fun ψ => kc ⊤ x i ψ.1 j) v (by
      rintro _ ⟨e, m, rfl⟩
      exact (j_p1 p Y S ⊤ h x fr ch _ (sK e m).2).1 l i j hl v trivial _ ⟨0, fun _ _ => one_pow _⟩) _ mT)
    (nearOne_mono (nearOne_and ev ⟨S₁, f₁, fun _ m => m⟩) fun s ⟨a, m⟩ κ ψ' ψ c c' g o z z' e => ?_)
  obtain ⟨μ, -, g₀, -⟩ := sm s m
  have k0 := pow_ne_zero k (cyclotomicScalar_ne_zero (X.res s))
  refine (sc (∑ e ∈ θ.support, Finsupp.single (μ * e.1 * μ⁻¹, κ * e.2 * κ⁻¹) (X.res s • θ e) - (cyclotomicScalar (X.res s) ^ k)⁻¹ • θ)
    (sub_mem (S := Submodule ℂ_[p] _) (H := Finsupp.supported ℂ_[p] ℂ_[p] {k : MulAut Y₀.Q × MulAut Y.Q | ∃ s ∈ X.PointwiseFixingSubgroup S₁, A₀.IsCompatibleAutomorphismPair s k.1 ∧ A.IsCompatibleAutomorphismPair s k.2}) (sum_mem fun e n => Finsupp.single_mem_supported _ _ (
      let ⟨_, a, b, c⟩ := sp e n
      ⟨_, mul_mem (mul_mem m a) (inv_mem m), galois_action_graph_mul (galois_action_graph_mul g₀ b) (galois_action_graph_inv g₀), galois_action_graph_mul (galois_action_graph_mul g c) (galois_action_graph_inv g)⟩)) (Submodule.smul_mem _ _ ((Finsupp.mem_supported _ θ).2 sp))) (fun l w => funext fun v => ?_) ψ' o).elim fun α hα => ?_
  swap
  · obtain ⟨β, hβ⟩ := hα c' z'
    refine ⟨α, β, fun v => ?_⟩
    have := hβ (κ v) trivial
    rw [Pi.sub_apply, logCombination_conj_sub_smul θ Prod.snd (fun e => (μ * e.1 * μ⁻¹, κ * e.2 * κ⁻¹)) (fun _ => rfl) cK _ _ z e] at this
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at this ⊢
    linear_combination -this
  obtain ⟨v, rfl⟩ := μ.surjective v
  have w' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (galoisExtendCompletion (X.res s)⁻¹ ∘ l ∘ μ) := d1_mono le_rfl (cocycle_galoisExtendCompletion (cocycle_comp_mulAut w μ g₀.1 (characteristic_top_surfaceGroup _ g₀.1)) _) (by simp)
  have y : ∀ v, l (μ v) = X.res s • (galoisExtendCompletion (X.res s)⁻¹ ∘ l ∘ μ) v := fun v => (smul_inv_smul (X.res s) _).symm
  have := congrFun (a μ g₀ _ w') v
  rw [show X.res s • (galoisExtendCompletion (X.res s)⁻¹ ∘ l ∘ μ) ∘ μ.symm = l from funext fun v => (y _).symm.trans (congrArg l (μ.apply_symm_apply v)), Function.comp_apply] at this
  rw [logCombination_conj_sub_smul θ Prod.fst (fun e => (μ * e.1 * μ⁻¹, κ * e.2 * κ⁻¹)) (fun _ => rfl) (fun e m => quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 S₀ fr₀ characteristic_top_surfaceGroup (sK e m).1) _ _ w' y, this]
  exact sub_eq_zero.2 (inv_mul_cancel_left₀ k0 _).symm
end ProPGrothendieck.HyperbolicCurves
