import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.RankBound.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.FewerCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.SecondOrderExpansion

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology
open scoped Pointwise Classical
theorem goodClassesGenericAtPoint_holds : GoodClassesGenericAtPoint₂ := by
  intro p hp X p2 A r c k e hy hC er sp
  have l1 := l1_holds
  have br := kummerCorner_main l1
  rcases eq_or_ne r 0 with rfl | r0
  · exact ⟨1, one_ne_zero, fun a _ => ⟨Fin.elim0, fun i => i.elim0⟩⟩
  obtain ⟨M, g, gn, jM⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet jM
  have rk := rank_add_two_le_two_mul_genus_add_card p2 hy er gn jM hS
  obtain ⟨u₀, uM, hu, cnt⟩ := exists_zero_places_injective_ev_of_le_genus p2 gn S (hC.symm.imp (fun ⟨U, u⟩ => by
      choose f hf using fun i => (pl_iff_exists_place_comap_eq₂ (L := M) _).1 (A.st _ (u i).1).1
      simpa using (Nat.le_succ 3).trans ((Finset.card_fin 4).ge.trans (Finset.card_le_card_of_injOn f (fun i _ => (hS _ _ (hf i)).2 (u i).1) fun i _ j _ o =>
        ((comap_eq_comap_iff_exists_smul_eq _ _).1 ((hf j).trans ((congrArg (·.1) o).symm.trans (hf i).symm))).elim fun s a => (u i).2 j s (jM.ge a.1) a.2))) fun o => by
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun b m => by
      obtain ⟨_, _, _, -⟩ := gn
      have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
      obtain ⟨W, w⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M X.Ω X.ζ b X.ep).1
      simpa [o] using (hS b W w).1 m
    rw [Finset.card_empty] at rk
    exact ⟨rfl, by omega⟩)
  have fu s (m : s ∈ A.J) : s u₀ = u₀ := mem_Fx_iff_forall_apply_eq.1 (jM.le m) _ uM
  obtain ⟨t, ht, ft, tu⟩ := exists_coordinate_generating_field_with p2 A hu fun s m => mem_Fx_singleton_iff.2 (fu s m)
  obtain ⟨T, fT, hT⟩ := A.fin
  obtain ⟨Q, _, _, _, _, _, _, B, π, mp, tB, h⟩ := exists_proPGroupOf p2 A ht ft (fT.image (X.ev · t))
  have rc : IsUnramifiedContinuousRep X t B A.J (n := 0) 1 := mp.rc
  have le := re_le rc ft
  have nc : ∀ W ∈ X.PP t Bᶜ, W ∉ A.C := fun W w c => by
    obtain ⟨s, a, b⟩ := hT W c
    exact (smul_mem_PP_of_mem_Fx_insert_Cs (le a) w).2.2 (tB ⟨_, b, rfl⟩)
  generalize hE : (⟨t, B, A.J, π, mp⟩ : HyperbolicCurves.Cu X Q) = E at h
  have cs : ∀ W ∈ A.C, E.IsCuspPlace W := fun W w => by
    obtain ⟨U, u⟩ := chF_chF_C_nonempty_of_C4 (hC.resolve_left fun o => by simp [o] at w) W W
    obtain ⟨f, a, s, m, o, u⟩ := exists_Hz_stabilizer_apply_eq_one (eulerRankExistsUnique_of_levelsRanksParameters CurvesOverTowers.levelsRanksParameters_holds) p2 w ⟨U, u.1⟩
    obtain ⟨l, z, q⟩ := formRoots_dn1 p2 h a
    exact ⟨(A.st W w).1, s, h.2.1.ge m, o, fun n => by simpa [n, twistedCocycle_one_eq_zero z, u] using congrFun q s⟩
  obtain ⟨one, ⟨H, H0, H1, H2⟩, cnt⟩ := cnt Q E (h.2.1.trans jM) fun b V o => (hS b V o).trans ⟨cs V, h.2.2.2.1 V⟩
  obtain ⟨m₀, m, e₀, l, G, -, sG, w0, w1, un⟩ := weightsZeroAndOne_holds p X p2 Q E h.1 ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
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
  have Z := ((formRoots_sh p2 ht R le fu tu).and (eventually_cofinite_eventually_comap_nhds rc.2.1.eventually_cofinite_notMem)).and (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := j) hN.1)).compl_mem_cofinite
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
  refine ⟨F, F0, fun a o => ?_⟩
  have hz := (sp _).2 (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩))
  have qa : (∑ i, zC p (a i) • L i) ∘ π = fun s => zC p ((∑ i, a i • e i) s) := funext fun s => by simp [show ∀ i, L i (π s) = _ from fun i => congrFun (q i) s]
  obtain ⟨x, x1, x2⟩ := hF _ o
  have x3 := fun i => (hd _ _).1 (x2 i).2.2
  obtain ⟨δ, d2, d0⟩ := (((eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun c : i ≠ l =>
    eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 (x1.ne c)))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  choose y σ U f k1 k2 k3 k4 φ ζ k5 k6 k7 using fun i => (x3 i).1.1.elim fun f o => exists_sheet_simple_zero_of_simple_root_normForm l1 br p2 ft R hz (RC (auxiliary_property_of_function p2 (E := ⟨t, B, _, π, mp⟩) Finset.univ z _).1 qa)
    (fun W w => ⟨nc W w, g2 W w, qa ▸ bz _ ⟨W, w⟩⟩) hN o.1 ((x3 i).1.2.and o.2) ⟨hP _ ▸ (x2 i).1, hP _ ▸ (x2 i).2.1, (x3 i).2⟩ d0
  choose τ t1 t0 tm using exists_compatible_roots_all_orders (X := X)
  have nr i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (y i)) (U i) (σ i) (f i)) : t ∈ W ∧ ‖x i - j (X.ev W t)‖ < δ := by
    have m : t ∈ W := by simpa using add_mem w.1.2.1 (c_mem_valuationSubring w.1.1 (y i))
    have := w.1.2.2
    rw [(k4 i).1.2.2.1, mem_closedBall_zero_iff, place_ev_sub w.1.1 m (c_mem_valuationSubring w.1.1 _), placeValue_const w.1.1, ← norm_algebraMap' ℂ_[p], map_sub] at this
    exact ⟨m, sub_sub_sub_cancel_right (x i) _ (j (y i)) ▸ ultrametric_norm_sub_lt₂ (k1 i) (this.trans_lt (k2 i))⟩
  refine ⟨fun i => ⟨τ (t - X.c (y i)), f i, U i, σ i, 0, 0, φ i, ζ i⟩, fun i => ⟨⟨fun η _ => ⟨tm _, t0 _, by simpa only [t1] using k5 i, ⟨by simpa only [t1] using (k4 i).1, ⟨by simp, by simp, fun W w => ⟨_, (curveWithCusps_le_refl A).1, fun _ _ => mem_of_mem_nhds w⟩⟩, fun m =>
    ⟨1, 1, by simp [l1_ap], placeValue_one (k4 i).1.2.2.2.1.2.1.1.1, fun s _ => by simp [l1_ap], fun W w => ⟨one_mem _, by simp [placeValue_one w.1.1]⟩⟩⟩, k6 i, k7 i⟩, rfl, rfl, k3 i, by simpa only [t1] using k4 i⟩, fun l s m W w w' => by_contra fun n => ?_⟩⟩
  simp only [SheetWithZero.P, t1] at w w'
  have b := (nr l _ w').2
  rw [← (mem_Fx_insert_Cs_iff.1 (le m)).1, ev_smul_apply_of_fixes_c w.1.1 (mem_Fx_insert_Cs_iff.1 (le m)).2 (nr i W w).1] at b
  exact (d2 i l n).not_gt (sub_sub_sub_cancel_right (x i) (x l) _ ▸ ultrametric_norm_sub_lt₂ (nr i W w).2 b)
theorem goodClassesGenericAtPoint : GoodClassesGenericAtPoint₂ := goodClassesGenericAtPoint_holds
end ProPGrothendieck.CurvesOverTowers
