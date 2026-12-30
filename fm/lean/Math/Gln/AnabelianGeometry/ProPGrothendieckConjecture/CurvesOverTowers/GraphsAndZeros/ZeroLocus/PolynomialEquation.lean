import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.ZeroLocus.DisjointSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.RankBound.Part02

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X}
theorem frequently_eval_ne_zero_and_algebraic {I J : Type} [Fintype I] [Fintype J] (T : (I → ℂ_[p]) →ₗ[ℂ_[p]] J → ℂ_[p]) (s : Function.Surjective T) {F : MvPolynomial I ℂ_[p]} (n : F ≠ 0) (a : I → ℂ_[p]) :
    ∃ᶠ w in 𝓝 a, MvPolynomial.eval w F ≠ 0 ∧ ∃ c : J → Qb p, (fun i => algebraMap _ _ (c i)) = T w := by
  refine mem_closure_iff_frequently.1 (Dense.inter_of_isOpen_left (fun a => mem_closure_iff_frequently.2 fun h => n ?_) ((DenseRange.piMap fun _ : J => denseRange_algebraMap_padicComplex).preimage (T.isOpenMap_of_finiteDimensional s))
    (isOpen_ne_fun (MvPolynomial.continuous_eval F) continuous_const) a)
  obtain ⟨δ, d, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact MvPolynomial.funext_set _ (fun i => infinite_of_mem_nhds _ (ball_mem_nhds (a i) d)) fun x m => (not_not.1 (h x (ball_pi a d ▸ m))).trans (map_zero _).symm
set_option maxHeartbeats 600000 in
theorem exists_zeros_root_of_polynomial (p2 : p ≠ 2) (c0 : A.C = ∅) (hy : A.IsHyperbolic₂) {r c k : ℕ} (er : A.RankCuspCondition r c) (r0 : r ≠ 0) {e : Fin k → X.Au → ℤ_[p]} (sp : ∀ x, A.IsPadicClass p x ↔ x ∈ Submodule.span ℤ_[p] (Set.range e)) (x : Fin k → ℤ_[p]) (nz : ¬ IsClassWithoutForm A (∑ i, x i • e i)) :
    ∃ (t u : X.Ω) (P : (MvPolynomial (Fin k) ℂ_[p])[X]), Transcendental (Qb p) t ∧ A.J ≤ X.PointwiseFixingSubgroup {t} ∧ (∀ s ∈ A.J, s u = u) ∧ (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ A.J) ∧ (∀ t V ρ b, A.AllClassesExpandOnSheet t V ρ b → ¬ A.Lo t V ρ b (∑ i, x i • e i) 0 0) ∧
      P.map (MvPolynomial.eval (zC p ∘ x)) ≠ 0 ∧ ∃ᶠ w in 𝓝 (zC p ∘ x), ∃ W : Fin r → X.ValuationRings, (Function.Injective fun i => X.ev (W i) t) ∧ ∀ i, W i ∈ X.PP t Set.univ ∧ zlZ A e w (W i) ∧ (P.map (MvPolynomial.eval w)).eval (X.ev (W i) t : ℂ_[p]) = 0 := by
  have br := kummerCorner_main l1_holds
  obtain ⟨M, g, gn, jM⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet jM
  have rk := rank_add_two_le_two_mul_genus_add_card p2 hy er gn jM hS
  obtain ⟨u₀, uM, hu, cnt⟩ := exists_zero_places_injective_ev_of_le_genus p2 gn S (.inr <| by
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun b m => by
      obtain ⟨_, _, _, -⟩ := gn
      have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
      obtain ⟨W, w⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M X.Ω X.ζ b X.ep).1
      simpa [c0] using (hS b W w).1 m
    rw [Finset.card_empty] at rk
    exact ⟨rfl, by omega⟩)
  have fu s (m : s ∈ A.J) : s u₀ = u₀ := mem_Fx_iff_forall_apply_eq.1 (jM.le m) _ uM
  obtain ⟨t, ht, ft, tu⟩ := exists_coordinate_generating_field_with p2 A hu fun s m => mem_Fx_singleton_iff.2 (fu s m)
  obtain ⟨Q, _, _, _, _, _, _, B, π, mp, -, h⟩ := exists_proPGroupOf p2 A ht ft Set.finite_empty
  have rc : IsUnramifiedContinuousRep X t B A.J (n := 0) 1 := mp.rc
  have le := re_le rc ft
  generalize hE : (⟨t, B, A.J, π, mp⟩ : HyperbolicCurves.Cu X Q) = E at h
  obtain ⟨one, ⟨H, H0, H1, H2⟩, cnt⟩ := cnt Q E (h.2.1.trans jM) fun b V o => (hS b V o).trans ⟨by simp [c0], h.2.2.2.1 V⟩
  obtain ⟨m₀, m, e₀, l, G, li, sG, w0, w1, un⟩ := weightsZeroAndOne_holds p X p2 Q E h.1 ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  replace sG : ∀ f, E.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G) := sG
  have he := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  choose L z q using fun i => formRoots_dn1 p2 h (he i)
  choose M hM _ using fun i => un _ (z i)
  have bz : ∀ (w : Fin k → ℂ_[p]) W, E.bz 1 (∑ i, w i • L i) W = ∑ j, X.ev W (G j) * ∑ i, (M i).2 j * w i := fun w W => by
    have : ∀ i, E.bz 1 (L i) W = ∑ j, (M i).2 j * X.ev W (G j) := fun i => by
      have := congrFun (auxiliary_property_of_function p2 (E := E) Finset.univ (c := Sum.elim e₀ l) (by rintro (i | i); exacts [(w0 i).1.1, (w1 i).1.1]) (Sum.elim (M i).1 (M i).2)).2 W
      rw [show ∑ j, Sum.elim (M i).1 (M i).2 j • Sum.elim e₀ l j = L i from funext fun u => by simp [hM i u trivial]] at this
      simpa [(w0 _).2, (w1 _).2] using this
    simp only [(auxiliary_property_of_function p2 (E := E) Finset.univ z w).2, Finset.sum_apply, Pi.smul_apply, this, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have on : ∀ c : Fin m → ℂ_[p], ∃ w : Fin k → ℂ_[p], ∀ j, ∑ i, (M i).2 j * w i = c j := fun c => by
    have zc := (auxiliary_property_of_function p2 (E := E) Finset.univ (fun i => (w1 i).1.1) c).1
    obtain ⟨N, f, β, f1, f2⟩ := exists_eq_sum_integralClass_mul h zc
    choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 (f1 i))
    obtain ⟨w, hw⟩ : ∃ w : Fin k → ℂ_[p], ∀ u, (∑ i, c i • l i) u = ∑ i, w i * L i u := ⟨fun i => ∑ j, zC p (a j i) * β j, fun u => by
      obtain ⟨s, -, rfl⟩ := (galoisActionAndLayers_holds p X p2 Q E h.1).1 u
      rw [f2]
      simp only [← ha, show ∀ i, L i (E.π s) = _ from fun i => congrFun (q i) s, Finset.sum_apply s, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
    refine ⟨w, congrFun (congrArg Prod.snd ((un _ zc).unique (y₁ := (fun j => ∑ i, (M i).1 j * w i, fun j => ∑ i, (M i).2 j * w i)) (y₂ := (0, c)) (fun u o => ?_) fun u _ => by simp))⟩
    simp only [hw, hM _ u o, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have RC : ∀ {l : Q → ℂ_[p]} {f : X.Au → ℤ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (l ∘ E.π = fun s => zC p (f s)) → IsUnramifiedContinuousRep X E.t E.B A.J fun s => !![1, zC p (f s); 0, 1] := fun {l f} z q => by
    obtain ⟨J, a, c, -⟩ := (co_holds p X p2 E.t E.B E.J Q E.π E.mp ⊤).1
    obtain rfl : A.J = J := Subgroup.ext fun s => by rw [a, h.2.1]; exact ⟨fun o => ⟨o, trivial⟩, And.left⟩
    have := continuousOn_univ.1 z.2.1
    convert c 2 (fun u => !![1, l u; 0, 1]) (Continuous.continuousOn (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)) (by rw [twistedCocycle_one_eq_zero z, Matrix.one_fin_two])
      fun u _ w _ => by simp [(z.2.2.2 u trivial w trivial).2, add_comm] using 2
    exact congrArg (!![1, ·; 0, 1]) (congrFun q _).symm
  have lg := fun i => (sG _).2 (Submodule.subset_span ⟨i, rfl⟩)
  simp only [sG] at one cnt H1 H2
  subst hE
  have g1 : ∀ i, ∀ s ∈ A.J, s (G i) = G i := fun i s m => (lg i).1 s ⟨m, trivial⟩
  have g2 : ∀ W ∈ X.PP t Bᶜ, ∀ i, G i ∈ W := fun W w i => (lg i).2.1 ⟨W, w⟩
  have : (A.J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht le (go_geo A).2).1⟩
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ A.J.subgroupOf _)
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) A.J
  obtain ⟨N, d, hN⟩ := exists_normFormQuotient ht R g1
  let j := algebraMap (Qb p) ℂ_[p]
  have Z := (rc.2.1.image j).eventually_cofinite_notMem.and (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := j) hN.1)).compl_mem_cofinite
  obtain ⟨a, a1, a2⟩ := rankBound_aux_of_odd_prime p2 rc ft g1 g2 (j.injective.tendsto_cofinite.eventually Z) one (eventually_cofinite_exists_form_separating_places p2 ht R H0 fu tu H1 H2)
  obtain ⟨W, W1, W2⟩ := cnt _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) a1 a2 r rk
  obtain ⟨w, hw⟩ := on fun i => j (a i)
  obtain ⟨P, hP⟩ : ∃ P : (MvPolynomial (Fin k) ℂ_[p])[X], ∀ x, P.map (MvPolynomial.eval x) = normFormEval j (fun l => ∑ i, (M i).2 l * x i) N :=
    ⟨normFormEval (MvPolynomial.C.comp j) (fun l => ∑ i, MvPolynomial.C ((M i).2 l) * MvPolynomial.X i) N, fun x => by
      rw [map_normFormEval]; congr 1
      · ext; simp
      · ext; simp⟩
  have hd : ∀ (x : Fin k → ℂ_[p]) s, ((∏ z ∈ (mem_cofinite.1 Z).toFinset, (Polynomial.X - C (MvPolynomial.C z))).map (MvPolynomial.eval x)).eval s ≠ 0 ↔ s ∉ (mem_cofinite.1 Z).toFinset := fun x s => by
    generalize (mem_cofinite.1 Z).toFinset = F
    simp [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  simp only [Set.Finite.mem_toFinset, Set.notMem_compl_iff] at hd
  obtain ⟨F, F0, hF⟩ := exists_ne_zero_isSimpleRootOffRoots_map P (∏ z ∈ (mem_cofinite.1 Z).toFinset, (Polynomial.X - C (MvPolynomial.C z))) (MvPolynomial.eval w) (fun i => j (X.ev (W i) t)) (j.injective.comp W2) fun i => by
    have o := (a2 _ (W1 i).1 (W1 i).2).1
    obtain ⟨s1, s2, -⟩ := formRoots_root rc ft R g1 g2 hN a2 (W1 i).1 (W1 i).2 fun c => o.2 (by rw [Set.mem_ofPred_eq, IsRoot, eval_map, eval₂_at_apply, c, map_zero])
    rw [hP, funext hw, show normFormEval j (fun i => j (a i)) N = _ from (map_normFormEval (.id _) a N j).symm]
    exact ⟨by rw [eval_map, eval₂_at_apply, s1, map_zero], by rwa [derivative_map, eval_map, eval₂_at_apply, _root_.map_ne_zero], (hd _ _).2 o⟩
  clear hw W1 W2 a1 a2 W a w cnt one H1 H2 un
  have key : ∀ W ∈ X.PP t Bᶜ, ∀ u V ρ b (φ : Fin k → _), A.IsDiscSheet₂ u V ρ b → (∀ i, A.Lo u V ρ b (e i) 0 (φ i)) → W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X u V ρ b → ∃ γ ≠ 0, ∀ w : Fin k → ℂ_[p], ∑ i, w i * dv (φ i) (X.ev W u) 0 = γ * ∑ l, X.ev W (G l) * ∑ i, (M i).2 l * w i :=
    fun W w u V ρ b φ sh lo m => by
    obtain ⟨σ, β, s⟩ := exists_sheet_of_unramified p2 ht le (go_geo A).2 Set.finite_empty w.1 w.2.1 id fun s a o => (rc.2.2.2.2.2.2 W w s a o).1
    have al := (l1_holds p X p2 A _ _ _ _ ⟨transcendental_sub_const ht, fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (le m))).1, (ev_sub_const w.1 w.2.1).trans (sub_self _), Sh_sub_c s _, by simp [c0]⟩).1
    obtain ⟨a1, -, a2⟩ := exists_localForm_recentre p2 c0 sh m sh.2.2.2.1.1 le_rfl
    obtain ⟨γ, n, g⟩ := (l2_holds p X p2 A _ _ _ _ _ _ _ (localExpansion_zero_of_sheet al.1)).2.2.2.2 _ _ _ a1.1
    refine ⟨γ, (_root_.map_ne_zero j).2 n, fun y => ?_⟩
    rw [← bz y ⟨W, w⟩, (auxiliary_property_of_function p2 (E := ⟨t, B, _, π, mp⟩) Finset.univ z y).2, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨c, χ, o⟩ := al.2 _ (he i)
    obtain rfl := localForm_residue_eq_zero p2 c0 o
    obtain ⟨ψ, v, v'⟩ := a2 _ _ (lo i)
    obtain ⟨_, _, _, g1, g2⟩ := (g _ _).1 ⟨_, _, _, o, ((br p X p2 A t _ _ _ _ _ 0 _ B o (RC (z i) (q i)) W al.1.2.2.2.1.2.1 w.2.2).2 rfl).symm⟩
    rw [← zero_add (X.ev W u : ℂ_[p]), ← v' 0 (norm_zero.trans_le (norm_nonneg _)), dv, ser, tsum_eq_single 0 fun n a => by simp [a], (localForm_unique p2 v g1).2, g2, ← q i]
    simp [mul_left_comm]; exact .inl (.inl rfl)
  have sm : ∀ u V ρ b, A.AllClassesExpandOnSheet u V ρ b → ∃ ψ, A.Lo u V ρ b (∑ i, x i • e i) 0 ψ ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X u V ρ b, W ∈ X.PP t Bᶜ → (dv ψ (X.ev W u) 0 = 0 ↔ ∑ l, X.ev W (G l) * ∑ i, (M i).2 l * zC p (x i) = 0) := fun u V ρ b al => by
    choose c φ lo using fun i => al.2 _ (he i)
    replace lo := fun i => localForm_residue_eq_zero p2 c0 (lo i) ▸ lo i
    exact (exists_localForm_sum p2 al.1 lo x _).imp fun ψ o => ⟨o.1, fun W m w => (key W w _ _ _ _ φ al.1 lo m).elim fun γ g => by rw [o.2 _ (norm_ev_le_of_mem_sheet al.1 m), g.2, mul_eq_zero_iff_left g.1]⟩
  obtain ⟨i₀, n⟩ : ∃ l, ∑ i, (M i).2 l * zC p (x i) ≠ 0 := not_forall.1 fun o => nz ⟨(sp _).2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), fun u V ρ b c φ lo => by
    have al := (l1_holds p X p2 A _ _ _ _ lo.2.1).1
    obtain ⟨ψ, v, v'⟩ := sm _ _ _ _ al
    refine (localForm_unique p2 lo v).imp_right (·.trans (by_contra fun n => ?_))
    have ex := exists_formCoeff_ne_zero (z := 0) al.1.2.2.2.1.1 v.1 (norm_zero.trans_le (norm_nonneg _)) n
    obtain ⟨δ, d0, ct⟩ := eventually_card_near_zeros_le (I := Unit) (φ := fun _ => ψ) (ρ := j _) (z := 0) ((_root_.map_ne_zero j).2 al.1.2.2.2.1.1) (fun _ => (norm_algebraMap' ℂ_[p] (p ^ 2 * ρ)).symm ▸ v.1) (norm_zero.trans_le (norm_nonneg _)) (a := 1) (by simp)
      (fun i l => by simpa using Nat.find_min ex l) (by simpa using Nat.find_spec ex)
    obtain ⟨T, t1, t2⟩ := (infinite_sheet_values_avoiding_finite p2 ht al.1 rc.2.1 d0).exists_subset_card_eq (Nat.find ex + 1)
    refine (ct.self_of_nhds (T.image j) (Finset.forall_mem_image.2 fun y m => ?_)).not_gt (by rw [T.card_image_of_injective j.injective]; omega)
    obtain ⟨a, W, w, rfl, w'⟩ := t1 m
    exact ⟨by rwa [sub_zero, norm_algebraMap'], (Fintype.sum_unique _).trans ((one_mul _).trans ((v' W w w').2 (by simp [o])))⟩⟩
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero (Qb p) n
  have Y : ∀ᶠ y in cofinite, y ∉ B ∧ ∀ W ∈ X.PP t {y}, ∑ l, X.ev W (G l) * ∑ i, (M i).2 l * zC p (x i) ≠ 0 := (rc.2.1.eventually_cofinite_notMem.and (((ev_holds₂ p X p2).2 t ht).2.2 _ fun o =>
    hψ (Fintype.linearIndependent_iff.1 li (fun l => ψ (∑ i, (M i).2 l * zC p (x i))) o i₀))).mono fun y o => ⟨o.1, fun W w v => ((valuation_eq_one_iff_mem_and_ev_ne_zero w.1).1 (o.2 W w)).2 (by
      have g := g2 W (PP_mono (by simpa using o.1) w)
      rw [place_ev_sum w.1 _ _ fun l _ => by rw [Algebra.smul_def]; exact mul_mem (c_mem_valuationSubring w.1 _) (g l), ← map_zero ψ, ← v, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_c_mul w.1 _ (g l), coe_Qb_eq_algebraMap, ← Algebra.smul_def, map_smul, mul_comm]; rfl)⟩
  have ev : ∀ w y, y ∉ B → d.eval y ≠ 0 → (P.map (MvPolynomial.eval w)).eval (j y) = 0 → ∃ W ∈ X.PP t {y}, ∑ l, X.ev W (G l) * ∑ i, (M i).2 l * w i = 0 := fun w y a b o => by
    obtain ⟨W, v⟩ := (((ev_holds₂ p X p2).2 _ ht).2.1 y).1
    have gm := fun s i => show _ ∈ W by simpa [mem_smul_valuationSubring_iff_inv_apply_mem] using g2 _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 s)) (PP_mono (by simpa using a) v)) i
    obtain rfl : X.ev W t = y := v.2.2
    rw [hP, eval_normFormEval, normForm_eval_at_place_eq_mul_prod hN v.1 v.2.1 gm, mul_eq_zero_iff_left ((_root_.map_ne_zero j).2 b), Finset.prod_eq_zero_iff] at o
    exact o.elim fun s o => ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 s)) v, by simp only [ev_inv_smul_eq_ev_apply (R.1 _) v.1 (gm _ _)]; exact o.2⟩
  have P0 : P.map (MvPolynomial.eval (zC p ∘ x)) ≠ 0 := fun o => (Y.and (finite_setOfPred_isRoot hN.1).compl_mem_cofinite).exists.elim fun y a => (ev (zC p ∘ x) y a.1.1 a.2 (by rw [o, eval_zero])).elim fun W w => a.1.2 W w.1 w.2
  refine ⟨t, u₀, P, ht, ft, fu, tu, fun u V ρ b al lo => ?_, P0, (frequently_eval_ne_zero_and_algebraic (Matrix.of fun l i => (M i).2 l).mulVecLin (fun c => (on c).imp fun _ => funext) F0 _).mono fun w ⟨o, c, hc⟩ => ?_⟩
  · obtain ⟨χ, v, v'⟩ := sm _ _ _ _ al
    obtain ⟨_, -, W, w, -, w'⟩ := (infinite_sheet_values_avoiding_finite p2 ht al.1 (mem_cofinite.1 Y) one_pos).nonempty
    have a := not_not.1 w'.2.2
    exact a.2 W ⟨w'.1, w'.2.1, rfl⟩ ((v' W w ⟨w'.1, w'.2.1, a.1⟩).1 (by simp [← (localForm_unique p2 lo v).2, dv, ser]))
  obtain ⟨s, s1, s2⟩ := hF _ o
  have : ∀ i, ∃ W ∈ X.PP t Set.univ, zlZ A e w W ∧ j (X.ev W t) = s i := fun i => by
    have e : P.map (MvPolynomial.eval w) = (normFormEval (.id _) c N).map j := (hP w).trans ((congrArg (normFormEval j · N) hc.symm).trans (map_normFormEval (.id _) c N j).symm)
    obtain ⟨y, v⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (i := j) (fun a => (s2 i).2.1 (by simp [e, a])) (e ▸ (s2 i).1 :)
    have a := (hd _ _).1 (s2 i).2.2
    have b : y ∉ B := fun m => a.1 ⟨y, m, v⟩
    obtain ⟨W, u, u'⟩ := ev w y b (fun o => a.2 (by rw [← v, Set.mem_ofPred_eq, IsRoot, eval_map, eval₂_at_apply, o, map_zero])) (v ▸ (s2 i).1)
    exact ⟨W, PP_mono (by simp) u, fun _ _ _ _ φ sh lo m => (key W (PP_mono (by simpa using b) u) _ _ _ _ φ sh lo m).elim fun γ g => by rw [g.2, u', mul_zero], (congrArg j u.2.2).trans v⟩
  choose W w1 w2 w3 using this
  exact ⟨W, fun a b o => s1 ((w3 a).symm.trans ((congrArg j o).trans (w3 b))), fun i => ⟨w1 i, w2 i, (congrArg (eval · _) (w3 i)).trans (s2 i).1⟩⟩
end ProPGrothendieck.CurvesOverTowers
