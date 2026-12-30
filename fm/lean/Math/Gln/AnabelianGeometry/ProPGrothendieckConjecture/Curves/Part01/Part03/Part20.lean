import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Open.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves
open scoped Matrix commutatorElement
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem Gq_of_le {Q : Type} [Group Q] [TopologicalSpace Q] {A : HyperbolicCurves.Cu X Q} {Γ Δ : Subgroup X.Au} (g : A.IsStableHomTrivialSubgroup Γ) (le : Δ ≤ Γ) (k : ∀ c : X.Au →* X.Au, Γ.map c ≤ Γ → Δ.map c ≤ Δ) : A.IsStableHomTrivialSubgroup Δ :=
  nearOne_mono g fun s o => ⟨fun m => o.1 (le m), fun γ => ⟨fun m => k (MulAut.conj s).toMonoidHom (by rintro _ ⟨y, a, rfl⟩; exact (o.2 y).1 a) ⟨γ, m, rfl⟩, fun m => by
    simpa [mul_assoc] using k (MulAut.conj s⁻¹).toMonoidHom (by rintro _ ⟨y, a, rfl⟩; exact (o.2 _).2 (by simpa [mul_assoc] using a)) ⟨_, m, rfl⟩⟩⟩
theorem map_closure_pow_image_le {G H : Type} [Group G] [Group H] (c : G →* H) (m : ℕ) {T : Set G} {U : Set H} (h : c '' T ⊆ U) : (Subgroup.closure ((· ^ m) '' T)).map c ≤ Subgroup.closure ((· ^ m) '' U) := by
  rw [MonoidHom.map_closure]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨_, ⟨y, a, rfl⟩, rfl⟩
  exact ⟨_, h ⟨y, a, rfl⟩, (map_pow c y m).symm⟩
variable {Y : ClosedProPSurfaceGroup p} {A : HyperbolicCurves.Cu X Y.Q} {h : ℕ} {x : Ix h → Y.Q} (S : NodalCurveWithGroup p Y.Q Y.g) (hs : Y.IsSurfaceSystemOf ⊤ x) (ok : A.IsAdmissibleRankSixCurveGroup) (cs : ∀ V, ¬ A.IsCuspPlace V)
include S hs ok cs
theorem not_Bd3_of_pow_or_commutator {Γ Δ : Subgroup X.Au} (gq : A.IsStableHomTrivialSubgroup Γ) (nb : ¬ A.SubgroupScalarNearOne Γ) (m : ℕ) (w : Δ = Subgroup.closure ((· ^ (m + 1)) '' Γ) ∨ Δ = ⁅Γ, Γ⁆) : ¬ A.SubgroupScalarNearOne Δ := fun b' => by
  obtain ⟨tg, zg, rk⟩ := ok
  have ch : HyperbolicCurves.SubgroupLayerCondition (⊤ : Subgroup Y.Q) := characteristic_top_subgroup
  obtain ⟨h6, nz⟩ := succ_le_and_fo_ne_zero_of_rk_surface S hs tg cs rk
  obtain ⟨l, fo⟩ := (subdiscAnalyticVanishing_holds p Y S _ h x hs ch X A tg cs rfl 0 (zero_mem _)).2.2
  obtain ⟨i, x0⟩ := nz l fo
  obtain ⟨n, e, en⟩ := exists_enumeratesComplementOfPair i
  have n3 := add_self_le_of_enumeratesComplementOfPair en
  have H := m4_H S hs i
  have := isDomain_subdiscRing S A subdiscAnalyticVanishing_holds hs ch tg cs
  have hl := fo.1
  obtain ⟨Ψ, -, hΨ, -⟩ := exists_koszul_cocycle_germs S hs hl i
  have d0 : ∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1 := by
    obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
    refine ⟨Ψ z0, fun u o => by rw [hΨ z0 z2, (fo.2 u).2 o, mul_zero, NormedSpace.exp_zero], fun v => ?_⟩
    have y := ((ex_holds₂ p ℂ_[p] Y.odd norm_one.le).1 _ 0 (norm_mul_line_le_inv hl z2 (u := x i) trivial) (by simp)).2.1
    rw [NormedSpace.exp_zero, ← hΨ z0 z2, v, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
    exact mul_ne_zero (norm_pos_iff.1 z1) x0 y
  obtain ⟨-, uq, gN, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and gq (near_exists_galois_action A tg)) b'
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
  let o : Fin n := ⟨0, by omega⟩
  rcases w with rfl | rfl
  swap
  · exact (sd_near_one_of_group_commutators_scalar H en d0 o (by omega) (by rintro _ ⟨s, m, rfl⟩; exact tv s m) ((dd D le_rfl nD).resolve_left fun o => bd ⊤ fun g m _ => o g m) (by
      rintro _ ⟨s, m, rfl⟩ _ ⟨t, k, rfl⟩
      exact map_commutatorElement κ s t ▸ (hT _ (⁅s, t⁆).2).2 (Subgroup.commutator_mem_commutator (H₁ := Γ) (H₂ := Γ) m k) _ (gκ _))).elim bd
  obtain ⟨ξ, dξ, y0⟩ := id d0
  obtain ⟨N, hN⟩ := exists_openSubgroup_near_one_ne_zero H en y0 m
  refine bd N ?_
  rintro _ ⟨t, k, rfl⟩ c
  have s : A.ActsByScalarsOnSubdisc (κ t ^ (m + 1)) := map_pow κ t _ ▸ (hT _ (t ^ (m + 1)).2).2 (Subgroup.subset_closure ⟨t, k, rfl⟩) _ (gκ _)
  obtain ⟨g, q⟩ : ∃ g : trivialOnHomsSubgroup₃ p H.ch, g.1 = κ t := ⟨⟨_, tv t k⟩, rfl⟩
  rw [← q] at s c ⊢
  have h2 : 2 ≤ h := by omega
  obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H g.2
  have ev : ∀ ψ, (b1_D (m + 1) a).1 ψ = b1_D (m + 1) (my ⊤ x i e g ψ.1) := fun ψ => ha ψ ▸ b1_map (m + 1) ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom) a
  refine sd_of_scalar_off_thin_set H en d0 o h2 g.2 ⟨_, (b1_D (m + 1) a).2, ⟨ξ, dξ, (ev ξ).trans_ne (hN _ g.2 c)⟩, fun ψ d z y j l => ?_⟩
  obtain ⟨τ, b1, b2⟩ := exists_rep_scalar_iff_bo H en y
  obtain ⟨c, q⟩ := (b2 (g ^ (m + 1))).2 (s ψ d)
  exact b1_sc (m + 1) (by rw [b1, smul_pow, ← map_pow, q, smul_smul]) ((ev ψ).symm.trans_ne z) j l o
theorem line_of_all_characters {P : Type} [Group P] {k k' : P →* Y.Q} (e : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l ∘ k = l ∘ k') (sm : AgreeOnCocyclesAtCommutators p k k') {l} (fo : A.HasCommonWeightOneKernel l) {c} (F : IsFormalCocycle l c) : ∃ b : ℂ_[p]⟦X⟧, c ∘ k = c ∘ k' + b • (ex ∘ l ∘ k - 1) ∨ l ∘ k = 0 := by
  obtain ⟨i, x0⟩ := (succ_le_and_fo_ne_zero_of_rk_surface S hs ok.1 cs ok.2.2).2 l fo
  obtain ⟨n, η, en⟩ := exists_enumeratesComplementOfPair i
  have H := m4_H S hs i
  have z := fo.1.1
  have el := congrFun (e l z)
  obtain ⟨Ψ, G, -, hG, G3⟩ := exists_koszul_cocycle_germs S hs fo.1 i
  have cm : ∀ y ∈ commutator P, c (k y) = c (k' y) := fun y m => by
    have := map_formalCocycle_eq_sum_formalClassCoordinates hs H.U z en hG (a := 1) (LinearMap.funLeft _ _ (fun _ => k y) - LinearMap.funLeft _ _ fun _ => k' y) (sub_eq_zero.2 (funext fun _ => congrArg (ex · - 1) (el y))) F 0
    replace this := this.trans (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (sub_eq_zero.2 (seriesOnDisc_fst_eq (G3 _ (k y)).2 (G3 _ (k' y)).2 fun t _ =>
      have w := H.U.k (Ψ t).2.1 i (η j)
      sm ⟨⟨(Ψ t).1, w.2.2.1⟩, fun a b => (w.2.2.2 a trivial b trivial).1⟩ (continuousOn_univ.1 w.1) _
        (Submodule.subset_span ⟨continuousOn_univ.1 w.2.1, fun a b => (w.2.2.2 a trivial b trivial).2⟩) y m)) _)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (coeff_zero_exp_sub_one_and_ne_zero x0).2))
  obtain ⟨d, hd⟩ : ∃ d, d = c ∘ k - c ∘ k' := ⟨_, rfl⟩
  have d1 : ∀ a b, d (a * b) = d a + ex (l (k a)) * d b := fun a b => by
    simp only [hd, Pi.sub_apply, Function.comp_apply, map_mul, F.2, show l (k' a) = l (k a) from (el a).symm]; ring
  have d2 : ∀ a b, d a * (ex (l (k b)) - 1) = d b * (ex (l (k a)) - 1) := fun a b => by
    have m : ⁅a, b⁆ ∈ commutator P := Subgroup.commutator_mem_commutator trivial trivial
    have u := d1 ⁅a, b⁆ (b * a)
    have v := map_mul_of_trivial_cocycle z (k ⁅a, b⁆) (k (b * a))
    rw [← map_mul, show ⁅a, b⁆ * (b * a) = a * b by group, map_mul, map_mul, map_mul_of_trivial_cocycle z, map_mul_of_trivial_cocycle z, add_comm, right_eq_add] at v
    rw [show ⁅a, b⁆ * (b * a) = a * b by group, v, expSeries_zero₃, show d ⁅a, b⁆ = 0 from (congrFun hd _).trans (sub_eq_zero.2 (cm _ m)), d1, d1] at u
    linear_combination -u
  by_cases n0 : l ∘ k = 0
  · exact ⟨0, .inr n0⟩
  obtain ⟨a, n1⟩ := Function.ne_iff.1 n0
  obtain ⟨u0, u1⟩ := coeff_zero_exp_sub_one_and_ne_zero (l := l) (x := fun _ : Ix h => k a) (i := i) n1
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ ex (l (k a)) - 1 := X_dvd_iff.2 ((coeff_zero_eq_constantCoeff_apply _).symm.trans u0)
  obtain ⟨v, hv⟩ : PowerSeries.X ∣ d a := X_dvd_iff.2 (by
    rw [← coeff_zero_eq_constantCoeff_apply, hd, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (e _ (cocycle_lowest_coeff_of_mem_formalCocycleModule (l := l) F 0 (by simp))) a)
  have un : constantCoeff u ≠ 0 := fun o => n1 (by simpa [coeff_exp_series, coeff_one, coeff_succ_X_mul, o] using congrArg (coeff 1) hu)
  refine ⟨v * u⁻¹, .inl (eq_add_of_sub_eq' (hd.symm.trans (funext fun b => mul_right_cancel₀ u1 ?_)))⟩
  have := PowerSeries.mul_inv_cancel u un
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Pi.one_apply, smul_eq_mul]
  rw [d2, hv, hu]
  linear_combination -PowerSeries.X * v * (ex (l (k b)) - 1) * this
end ProPGrothendieck.CurveTowers.A
end
noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.HyperbolicCurves
theorem cocycle_of_continuous_hom {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (l : Q →* Multiplicative ℤ_[p]) (c : Continuous l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 fun u => zC p (l u).toAdd :=
  ⟨continuousOn_const, (isometry_padicInt_coe_padicComplex.continuous.comp (continuous_toAdd.comp c)).continuousOn, rfl, fun _ _ _ _ => by simp⟩
theorem cocycle_eq_of_forall_hom_eq {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {a b : Y.Q} (e : ∀ l : HomSpace p Y.Q, l a = l b) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : l a = l b := by
  obtain ⟨c, c1, -, -, -, c2⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p Y.Q Y.g Y.a Y.b (proP_su_group Y) Y.sf
  let F : Y.Q →* Multiplicative ℂ_[p] := .mk' (fun x => .ofAdd (l x)) fun x y => trivial_cocycle_map_mul z trivial trivial
  exact (div_eq_one (a := F a)).1 ((map_div F a b).symm.trans (c2 F.ker (show IsClosed {x | l x = 0} from isClosed_eq (continuousOn_univ.1 z.2.1) continuous_const) (fun x y => by simp) (a / b) (.inl fun i => by
    rw [map_div, show c i a = c i b from e ⟨c i, (c1 i).1⟩, div_self']; rfl)))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem layerGivesCurveMap_holds : LayerGivesCurveMap := by
  intro p _ Ω _ _ _ Y M h G Y' M' h' φ L C S Γ m g6 nh G' cv _ _ hΓ m0 H
  have hp := Y.odd
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨A, J, i⟩ := exists_Cu_of_Gh hp (X := X) G
  obtain ⟨⟨t₀, B₀, J₀, π₀, m₀⟩, j₀, i₀⟩ := exists_Cu_of_Gh hp (X := X) G'
  obtain rfl : J₀ = _ := j₀
  have nc := dualBasis_not_Cs (Y := Y) A G J i
  obtain ⟨St', -⟩ := curveRestriction_T0 p Y X M h G
  have hs := symplectic_generators_sumElim Y
  have ok : A.IsAdmissibleRankSixCurveGroup := by
    obtain ⟨l, li, la, -⟩ := mu_co Y
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 * 6)) (β := Fin Y.g ⊕ Fin Y.g) (by simp; omega)
    refine (curveTypeReduction_holds p X hp Y.Q A M ∅ h G J i ⟨6, 0, l ∘ e, Fin.elim0, li.comp e e.injective, fun k => ⟨la _, fun u o => ?_⟩, fun k => k.elim0, .inr ⟨le_rfl, .inr G.2.2.2, fun t => ?_⟩⟩).1
    · rw [show h u = 1 from G.2.2.2.ge o]
      simpa using la (e k) 1 1
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (Qb p) X.Ω), sup_bot_eq, sup_bot_eq]
    refine fun a o => nh ⟨t, a⟩ ?_
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ M.val, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact o
  let ι : X.Au →* RingAut Ω := .mk' AlgEquiv.toRingEquiv fun _ _ => rfl
  have mΓ : ∀ s ∈ X.PointwiseFixingSubgroup S, ι s ∈ Γ := fun s o => (hΓ _).2 ⟨mem_Fx_iff_forall_apply_eq.1 o, s.commutes⟩
  replace H := fun s o μ κ (a : HyperbolicCurves.Cu.IsCompatibleAutomorphismPair ⟨t₀, B₀, _, π₀, m₀⟩ s μ) (b : A.IsCompatibleAutomorphismPair s κ) => H _ (mΓ s o) κ μ (fun u => (exists_intertwining_of_ga J i b u).imp fun _ w => ⟨w.1, w.2.symm⟩) fun u => (exists_intertwining_of_ga rfl i₀ a u).imp fun _ w => ⟨w.1, w.2.symm⟩
  have zφ : ∀ {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (φ : P ≃ₜ* Q) {l : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ φ) := fun φ l z =>
    ⟨continuousOn_const, ((continuousOn_univ.1 z.2.1).comp φ.continuous_toFun).continuousOn, rfl, fun _ _ _ _ => by simp [trivial_cocycle_map_mul z trivial trivial]⟩
  have uq : IsInjectiveLinearOnHoms ⟨t₀, B₀, _, π₀, m₀⟩ A (· ∘ φ) := ⟨fun l z => ⟨zφ φ z, fun o => funext (φ.surjective.forall.2 (congrFun o)), fun _ _ _ => rfl⟩, S, S.finite_toSet, fun s o μ κ a b l z =>
    ⟨funext fun y => (cocycle_eq_of_forall_hom_eq (fun l => (H s o μ κ a b).1 l y) z).symm, rfl⟩⟩
  have tg₀ : HyperbolicCurves.Cu.IsProPGroupOfCurve₂ ⟨t₀, B₀, _, π₀, m₀⟩ := ⟨M', ∅, h', G', rfl, i₀⟩
  have := charZero_ambientField (X := X)
  choose R r1 r2 r3 r4 k K using fun n => exists_isProPCurveGroup (X := X) (p := p) (cv n)
  choose r5 r6 t B π mp j using fun n => existsUnramifiedContinuousMap_holds p X hp _ _ (R n) (k n) (K n)
  let Z := fun n => (⟨t n, B n, _, π n, mp n⟩ : HyperbolicCurves.Cu X (R n))
  have tz : ∀ n, (Z n).IsProPGroupOfCurve₂ := fun n => ⟨_, _, k n, K n, rfl, j n⟩
  let Γ₀ := (Z 0).HomTrivialGaloisSubgroup ⊓ (Z 1).HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup ⊓ X.PointwiseFixingSubgroup S
  have g0 : A.IsStableHomTrivialSubgroup Γ₀ := nearOne_mono (nearOne_and (nearOne_and (forAllCurveGroups_inf_kernel hp ok.1 _ _ (tz 0)) (forAllCurveGroups_inf_kernel hp ok.1 _ _ (tz 1))) (R' := (· ∈ X.PointwiseFixingSubgroup S)) ⟨S, S.finite_toSet, fun _ => id⟩) fun s ⟨⟨a, b⟩, c⟩ =>
    ⟨fun o => a.1 ⟨o.1.1.1, o.1.2⟩, fun γ => and_congr (and_and_right.trans ((and_congr (a.2 γ) (b.2 γ)).trans and_and_right.symm))
      ((mul_mem_cancel_right (inv_mem c)).trans (mul_mem_cancel_left c)).symm⟩
  have n0 : ¬ A.SubgroupScalarNearOne Γ₀ := fun b => complete_curve_above_holds p Y St' ⊤ _ _ hs characteristic_top_subgroup X A ok.1 nc rfl ok.2.1.2.2.1 g6 _ _ (tz 0) _ _ (tz 1)
    (nearOne_mono (nearOne_and b (R' := (· ∈ X.PointwiseFixingSubgroup S)) ⟨S, S.finite_toSet, fun _ => id⟩) fun s a o => a.1 ⟨o, a.2⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0
  have l1 : Subgroup.closure ((· ^ (m + 1)) '' Γ₀) ≤ Γ₀ := (Subgroup.closure_le _).2 (by rintro _ ⟨y, a, rfl⟩; exact pow_mem a _)
  have g1 := Gq_of_le g0 l1 fun c => map_closure_pow_image_le c _
  have l2 := Subgroup.commutator_le_self (Subgroup.closure ((· ^ (m + 1)) '' (Γ₀ : Set X.Au)))
  have g2 := Gq_of_le g1 l2 fun c o => (Subgroup.map_commutator _ _ c).trans_le (Subgroup.commutator_mono o o)
  have ai := irreducibility_closed_holds p Y St' ⊤ _ _ hs characteristic_top_subgroup X A ok.1 nc rfl ok _ g2 (not_Bd3_of_pow_or_commutator St' hs ok nc g1 (not_Bd3_of_pow_or_commutator St' hs ok nc g0 n0 m (.inl rfl)) 0 (.inr rfl))
  have tv : ∀ s ∈ Γ₀, ∀ κ, A.IsCompatibleAutomorphismPair s κ → IsTrivialOnHoms p ⊤ κ := fun s o κ c => (exists_isTrivialOnHoms_of_mem_kernel o.1.2).elim fun μ d => (galoisActionAndLayers_holds p X hp _ A ok.1).2.1 s μ κ d.1 c ▸ d.2
  have g3 : HyperbolicCurves.Cu.IsStableHomTrivialSubgroup ⟨t₀, B₀, _, π₀, m₀⟩ (PowerCommutatorSubgroup (m + 1) (Γ₀ : Set X.Au)) := nearOne_mono g2 fun s a => ⟨fun o μ b => ⟨b.1, fun l z y _ => by
    obtain ⟨κ, c, d⟩ := exists_isTrivialOnHoms_of_mem_kernel (l1 (l2 o)).1.2
    simpa using (cocycle_eq_of_forall_hom_eq (fun l => (H s (l1 (l2 o)).2 μ κ b c).1 l y) (zφ φ.symm z)).trans (d.2 _ (zφ φ.symm z) _ trivial)⟩, a.2⟩
  have sb : ι '' Γ₀ ⊆ {δ ∈ Γ | ∀ i, ActsByRelation (.id (Ge (L i))) δ fun y z => ∀ l : HomSpace p (Ge (L i)), MaxProPUnramifiedKernel (L i) (C i) p ≤ l.ker → l z = l y} := by
    rintro _ ⟨s, o, rfl⟩
    refine ⟨mΓ s o.2, fun n u => ?_⟩
    obtain ⟨κ, c, d⟩ := exists_isTrivialOnHoms_of_mem_kernel ((Fin.forall_fin_two (p := fun n => s ∈ (Z n).HomTrivialGaloisSubgroup)).2 o.1.1 n)
    refine (exists_intertwining_of_ga (A := Z n) rfl (j n) c u).imp fun v w => ⟨w.1, fun l q => ?_⟩
    obtain ⟨f, f1, f2⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker (X := X) (K n) l.toMonoidHom l.continuous_toFun q
    exact (f2 v).symm.trans (.trans (w.2 ▸ isometry_padicInt_coe_padicComplex.injective (d.2 _ (cocycle_of_continuous_hom f f1) _ trivial)) (f2 u))
  have ub : LiftsToCocyclesOnSubgroup ⟨t₀, B₀, _, π₀, m₀⟩ A (· ∘ φ) (PowerCommutatorSubgroup (m + 1) (Γ₀ : Set X.Au)) := ⟨∅, Set.finite_empty, fun l fo => ⟨LinearMap.funLeft _ _ φ, fun c F => ⟨⟨fun n => (F.1 n).comp φ.continuous_toFun, fun a b =>
    (congrArg c (map_mul φ a b)).trans (F.2 _ _)⟩, rfl⟩, rfl, fun s o μ κ a b => ⟨0, fun c F => by
      have o' := l1 (l2 o.1)
      have q : l ∘ κ.toMonoidHom.comp φ.toMonoidHom = l ∘ φ := funext fun y => (tv s o' κ b).2 l fo.1.1 _ trivial
      obtain ⟨d, e⟩ := line_of_all_characters St' hs ok nc (k := κ.toMonoidHom.comp φ.toMonoidHom) (k' := φ.toMonoidHom.comp μ.toMonoidHom) (fun l z => funext fun y => (cocycle_eq_of_forall_hom_eq (fun l => (H s o'.2 μ κ a b).1 l y) z).symm)
        (fun ψ u c v y w => ((H s o'.2 μ κ a b).2 (((Subgroup.map_commutator _ _ ι).trans_le (Subgroup.commutator_mono (map_closure_pow_image_le ι _ sb) (map_closure_pow_image_le ι _ sb))) ⟨s, o.1, rfl⟩) ψ u c v y w).symm) fo F
      rw [q] at e
      refine ⟨d, (e.resolve_right fun z => ?_).trans (by rw [expSeries_zero₃, one_smul]; rfl)⟩
      obtain ⟨n, w⟩ := (succ_le_and_fo_ne_zero_of_rk_surface St' hs ok.1 nc ok.2.2).2 l fo
      exact w (congrFun ((uq.1 l fo.1.1).2.1 z) _)⟩⟩⟩
  obtain ⟨⟨t', B', J', π', mp'⟩, e1, e2, n⟩ := existsModelOfSeenCusps_holds p X hp _ A ok _ _ tg₀ _ uq fun V c => (dualBasis_not_Cs (Y := Y') _ G' rfl i₀ V c).elim
  dsimp only at e1 e2
  subst e1 e2
  have K5 : ∀ {T}, A5 T → T p X Y'.Q Y.Q ⟨t', B', _, _, mp'⟩ A (· ∘ φ) := fun H => H p X hp _ A ok _ ⟨t', B', _, _, mp'⟩ tg₀ _ uq
  have m5 := threeMatchedPointsOfLift_of_rowsOfRankTwo rowsOfRankTwo_holds y8_holds
  obtain ⟨ψ, A₁, θ, c, im, z⟩ := K5 u5_holds n (K5 m5 _ g3 g2 ub ai)
  replace z := K5 (h5_of rowsOfRankTwo_holds y8_holds m5 openFrequentParallelPair_holds weightZeroClassesLift_holds) _ g3 g2 ub ai n ψ A₁ θ c im z
  obtain ⟨f, a, s⟩ := (th_geo (k' := h) i₀ ψ θ).1 fun σ m => by
    obtain ⟨σ', m', c', d⟩ := im σ (c.2.2.1.ge m)
    obtain ⟨v, c'', d'⟩ := i σ' m'
    exact ⟨v, fun y => (c' y).trans (congrArg θ (c'' y)), d'.trans (d.trans (congrFun c.2.2.2 σ))⟩
  obtain ⟨g, q1, q2, q3⟩ := (genusBasicProperties_holds _ M' M _ (gn_of_gq (X := X) G')).2 f fun e => by
    obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (G.1.2.1 ▸ one_ne_zero : Algebra.trdeg (Qb p) M ≠ 0)).transcendental
    exact notMem_bot_of_transcendental (fun a => ht ((isAlgebraic_algHom_iff _ f.injective).1 a)) (e ▸ ⟨t, rfl⟩)
  obtain rfl := genus_unique₂ (gn_of_gq (X := X) G) q2
  have su := q3 Y.sf.1 (q1.antisymm (rank_le_of_Uq_surjective (symplectic_generators_sumElim Y') hs uq fun l y => ⟨_, zφ φ.symm y, funext fun _ => by simp⟩))
  refine ⟨θ.symm, le_antisymm ?_ fun y o => ⟨_, (f ⟨y, o⟩).2, θ.symm_apply_eq.2 (a ⟨y, o⟩).symm⟩, fun u v o l => ?_⟩
  · rintro _ ⟨y, o, rfl⟩
    obtain ⟨w, e⟩ := su ⟨y, o⟩
    exact (θ.symm_apply_eq.2 ((a w).trans (congrArg Subtype.val e)).symm : θ.symm y = w) ▸ w.2
  rw [← s u v fun y => θ.symm_apply_eq.1 ((o _).symm.trans (congrArg v.1 (θ.symm_apply_apply y)))]
  exact isometry_padicInt_coe_padicComplex.injective (congrFun (z _ (cocycle_of_continuous_hom l.toMonoidHom l.continuous_toFun)) _).symm
end ProPGrothendieck.CurveTowers.A
