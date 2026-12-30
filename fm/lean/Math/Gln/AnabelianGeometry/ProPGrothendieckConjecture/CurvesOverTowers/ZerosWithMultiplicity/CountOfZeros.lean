import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ZerosWithMultiplicity.VanishingForms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.M
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime]
variable {X : ClosedCurveField p} {A : CurveWithCusps X}
set_option maxHeartbeats 600000 in
theorem exists_zeros_root_of_polynomial_count (p2 : p ≠ 2) (c0 : A.C4) (hy : A.IsHyperbolic₂) {r c k : ℕ} (er : A.RankCuspCondition r c) {e : Fin k → X.Au → ℤ_[p]} (sp : ∀ x, A.IsPadicClass p x ↔ x ∈ Submodule.span ℤ_[p] (Set.range e)) (x : Fin k → ℤ_[p]) (po : ∀ V ∈ A.C, ¬ A.Z0 V (∑ i, x i • e i)) :
    ∃ (t u : X.Ω) (P : (MvPolynomial (Fin k) ℂ_[p])[X]), Transcendental (Qb p) t ∧ A.J ≤ X.PointwiseFixingSubgroup {t} ∧ (∀ s ∈ A.J, s u = u) ∧ (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ A.J) ∧ (∀ t V ρ b, V ∉ A.C → A.AllClassesExpandOnSheet t V ρ b → ¬ A.Lo t V ρ b (∑ i, x i • e i) 0 0) ∧
      P.map (MvPolynomial.eval (zC p ∘ x)) ≠ 0 ∧ ∃ᶠ w in 𝓝 (zC p ∘ x), ∃ W : Fin r → X.ValuationRings, (Function.Injective fun i => X.ev (W i) t) ∧ ∀ i, W i ∈ X.PP t Set.univ ∧ zlZ A e w (W i) ∧ (P.map (MvPolynomial.eval w)).eval (X.ev (W i) t : ℂ_[p]) = 0 := by
  have br := kummerCorner_main l1_holds
  obtain ⟨M, g, gn, jM⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet jM
  have rk := rank_add_two_le_two_mul_genus_add_card p2 hy er gn jM hS
  obtain ⟨u₀, uM, hu, cnt⟩ := exists_zero_places_injective_ev_of_le_genus p2 gn S (.inl (c0.elim (fun U u => by
      choose f hf using fun i => (pl_iff_exists_place_comap_eq₂ (L := M) _).1 (A.st _ (u i).1).1
      simpa using (Nat.le_succ 3).trans ((Finset.card_fin 4).ge.trans (Finset.card_le_card_of_injOn f (fun i _ => (hS _ _ (hf i)).2 (u i).1) fun i _ j _ o =>
        ((comap_eq_comap_iff_exists_smul_eq _ _).1 ((hf j).trans ((congrArg (·.1) o).symm.trans (hf i).symm))).elim fun s a => (u i).2 j s (jM.ge a.1) a.2)))))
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
    obtain ⟨U, u⟩ := chF_chF_C_nonempty_of_C4 c0 W W
    obtain ⟨f, a, s, m, o, u⟩ := exists_Hz_stabilizer_apply_eq_one (eulerRankExistsUnique_of_levelsRanksParameters CurvesOverTowers.levelsRanksParameters_holds) p2 w ⟨U, u.1⟩
    obtain ⟨l, z, q⟩ := formRoots_dn1 p2 h a
    exact ⟨(A.st W w).1, s, h.2.1.ge m, o, fun n => by simpa [n, twistedCocycle_one_eq_zero z, u] using congrFun q s⟩
  obtain ⟨one, ⟨H, H0, H1, H2⟩, cnt⟩ := cnt Q E (h.2.1.trans jM) fun b V o => (hS b V o).trans ⟨cs V, h.2.2.2.1 V⟩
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
  have key : ∀ W ∈ X.PP t Bᶜ, ∀ u V ρ b (φ : Fin k → _), V ∉ A.C → A.IsDiscSheet₂ u V ρ b → (∀ i, A.Lo u V ρ b (e i) 0 (φ i)) → W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X u V ρ b → ∃ γ ≠ 0, ∀ w : Fin k → ℂ_[p], ∑ i, w i * dv (φ i) (X.ev W u) 0 = γ * ∑ l, X.ev W (G l) * ∑ i, (M i).2 l * w i :=
    fun W w u V ρ b φ vc sh lo m => by
    obtain ⟨σ, β, al⟩ := zd_at p2 ht ft rc nc w
    obtain ⟨a1, -, a2⟩ := exists_localForm_recentre_at_point p2 vc sh m sh.2.2.2.1.1 le_rfl
    obtain ⟨γ, n, g⟩ := (l2_holds p X p2 A _ _ _ _ _ _ _ (localExpansion_zero_of_sheet al.1)).2.2.2.2 _ _ _ a1.1
    refine ⟨γ, (_root_.map_ne_zero j).2 n, fun y => ?_⟩
    rw [← bz y ⟨W, w⟩, (auxiliary_property_of_function p2 (E := ⟨t, B, _, π, mp⟩) Finset.univ z y).2, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨c, χ, o⟩ := al.2 _ (he i)
    obtain rfl := localForm_residue_eq_zero_of_sheet p2 (nc W w) o
    obtain ⟨ψ, v, v'⟩ := a2 _ _ (lo i)
    obtain ⟨_, _, _, g1, g2⟩ := (g _ _).1 ⟨_, _, _, o, ((br p X p2 A t _ _ _ _ _ 0 _ B o (RC (z i) (q i)) W al.1.2.2.2.1.2.1 w.2.2).2 rfl).symm⟩
    rw [← zero_add (X.ev W u : ℂ_[p]), ← v' 0 (norm_zero.trans_le (norm_nonneg _)), dv, ser, tsum_eq_single 0 fun n a => by simp [a], (localForm_unique p2 v g1).2, g2, ← q i]
    simp [mul_left_comm]; exact .inl (.inl rfl)
  have sm : ∀ u V ρ b, V ∉ A.C → A.AllClassesExpandOnSheet u V ρ b → ∃ ψ, A.Lo u V ρ b (∑ i, x i • e i) 0 ψ ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X u V ρ b, W ∈ X.PP t Bᶜ → (dv ψ (X.ev W u) 0 = 0 ↔ ∑ l, X.ev W (G l) * ∑ i, (M i).2 l * zC p (x i) = 0) := fun u V ρ b vc al => by
    choose c φ lo using fun i => al.2 _ (he i)
    replace lo := fun i => localForm_residue_eq_zero_of_sheet p2 vc (lo i) ▸ lo i
    exact (exists_localForm_sum p2 al.1 lo x _).imp fun ψ o => ⟨o.1, fun W m w => (key W w _ _ _ _ φ vc al.1 lo m).elim fun γ g => by rw [o.2 _ (norm_ev_le_of_mem_sheet al.1 m), g.2, mul_eq_zero_iff_left g.1]⟩
  obtain ⟨i₀, n⟩ : ∃ l, ∑ i, (M i).2 l * zC p (x i) ≠ 0 := not_forall.1 fun o => by
    obtain ⟨U, u⟩ := c0
    obtain ⟨s, ρ, b, sh⟩ := exists_sheet_at_place p2 A (A.st _ (u 0).1).1
    obtain ⟨δ, d0, q⟩ := eventually_no_zero_near_pole p2 he (u 0).1 (po _ (u 0).1) (allClassesExpand_of_sheet p2 sh)
    obtain ⟨_, a, W, w, rfl, w'⟩ := (infinite_sheet_values_avoiding_finite p2 ht (allClassesExpand_of_sheet p2 sh).1 rc.2.1 d0).nonempty
    exact q.self_of_nhds W w a.le ⟨nc W w', fun _ _ _ _ φ vc sh lo m => (key W w' _ _ _ _ φ vc sh lo m).elim fun γ g => by rw [g.2]; simp [o]⟩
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
  refine ⟨t, u₀, P, ht, ft, fu, tu, fun u V ρ b vc al lo => ?_, P0, (frequently_eval_ne_zero_and_algebraic (Matrix.of fun l i => (M i).2 l).mulVecLin (fun c => (on c).imp fun _ => funext) F0 _).mono fun w ⟨o, c, hc⟩ => ?_⟩
  · obtain ⟨χ, v, v'⟩ := sm _ _ _ _ vc al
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
    exact ⟨W, PP_mono (by simp) u, ⟨nc W (PP_mono (by simpa using b) u), fun _ _ _ _ φ vc sh lo m => (key W (PP_mono (by simpa using b) u) _ _ _ _ φ vc sh lo m).elim fun γ g => by rw [g.2, u', mul_zero]⟩, (congrArg j u.2.2).trans v⟩
  choose W w1 w2 w3 using this
  exact ⟨W, fun a b o => s1 ((w3 a).symm.trans ((congrArg j o).trans (w3 b))), fun i => ⟨w1 i, w2 i, (congrArg (eval · _) (w3 i)).trans (s2 i).1⟩⟩
theorem zd_l (p2 : p ≠ 2) {e r c} (hy : A.IsHyperbolic₂) (c0 : A.C4) (er : A.RankCuspCondition r c) (hz : A.IsPadicClass p e) (po : ∀ V ∈ A.C, ¬ A.Z0 V e) : ∃ (k : ℕ) (d : Fin k → _) (μ : Fin k → ℕ), HasZerosOfExactOrders A e d μ ∧ r ≤ ∑ i, μ i := by
  obtain ⟨k, b, -, sp⟩ := (smallTowerSecondLemma_holds p X p2 A).1
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 hz)
  obtain ⟨t, u, P, ht, ft, u1, u2, n, P0, fr⟩ := exists_zeros_root_of_polynomial_count p2 c0 hy er sp x po
  generalize hY : (P.map (MvPolynomial.eval (zC p ∘ x))).roots.toFinset = Y
  obtain ⟨ε, ⟨e1, e2⟩, e0⟩ := ((((eventually_all.2 fun y : Y => eventually_all.2 fun y' : Y => eventually_all.2 fun o : y ≠ y' => eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 (Subtype.val_injective.ne o)))).and (eventually_all.2 fun y : Y =>
    (show ContinuousAt (fun ε : ℝ => (ε + ‖y.1‖) * ε) 0 by fun_prop).eventually_lt_const (u := 1) (by simp))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have t0 : t ≠ 0 := fun o => ht (o ▸ isAlgebraic_zero)
  choose κ _ v β V ρ z z1 h1 h2 using show ∀ o : Option Y, zlC A (o.elim t⁻¹ fun _ => t) (o.elim 0 (·.1)) ε from fun o => by
    cases o with
    | none => simpa using zeroLocus_condition_of_algebraic p2 (fun o => ht (IsAlgebraic.inv_iff.1 o)) (fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (map_inv₀ s t).trans (congrArg _ (mem_Fx_iff_forall_apply_eq.1 (ft m) t rfl))) e0 0
    | some y => exact zeroLocus_condition_of_stabilizer p2 ht ft e0 u1 u2 _
  have he i := (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  choose d μ δ d0 D i1 i2 using fun i : {i : Σ o, κ o // V _ i.2 ∉ A.C} => exists_zero_subsheet_near_value p2 i.2 he (n _ _ _ _ i.2 (h1 _ i.1.2).1) (h1 _ i.1.2).1 (z1 _).1
  choose δ' d0' D' using fun i : {i : Σ o, κ o // V _ i.2 ∈ A.C} => eventually_no_zero_near_pole p2 he i.2 (po _ i.2) (h1 _ i.1.2).1
  have dj : ∀ i j : Σ o, κ o, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (v _ i.2) (V _ i.2) (ρ i.1) (β _ i.2), W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (v _ j.2) (V _ j.2) (ρ j.1) (β _ j.2) → i = j := by
    have q : ∀ (y : Y) i j, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (v none i) (V _ i) (ρ none) (β _ i), W ∉ PadicSimpsonCocycles.SheetPlacesOverDisc X (v (some y) j) (V _ j) (ρ (some y)) (β _ j) := fun y i j W w w' => by
      obtain ⟨a, a'⟩ := ((h1 _ _).2 W w).1
      obtain ⟨b, b'⟩ := ((h1 _ _).2 W w').1
      have := congrArg (fun a : Qb p => ‖algebraMap _ ℂ_[p] a‖) (place_ev_mul w.1.1 b a)
      simp only [Option.elim, mul_inv_cancel₀ t0, placeValue_one w.1.1, map_one, norm_one, map_mul, sub_zero] at this a' b'
      exact (e2 y).not_ge (this.trans_le (padicComplex_norm_mul_le_mul (sub_le_iff_le_add.1 ((norm_sub_norm_le _ _).trans b')) a'))
    rintro ⟨_ | y, i⟩ ⟨_ | y', j⟩ W w w'
    · exact congrArg _ (((h1 _ _).2 W w).2 j w')
    · exact (q _ _ _ W w w').elim
    · exact (q _ _ _ W w' w).elim
    obtain rfl : y = y' := by_contra fun o => (e1 y y' o).not_ge (by simpa using ultrametric_norm_sub_le₂ ((h1 _ _).2 W w').1.2 ((h1 _ _).2 W w).1.2)
    exact congrArg _ (((h1 _ _).2 W w).2 j w')
  obtain ⟨γ, ⟨g1, g2⟩, g0⟩ := ((((eventually_all.2 fun i => eventually_le_nhds (d0 i)).and (eventually_all.2 fun i => eventually_le_nhds (d0' i))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  choose η n0 h2 using fun o => h2 o γ g0
  obtain ⟨θ, f1, f0⟩ := (((eventually_all.2 fun i => eventually_le_nhds (n0 i)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨w, ⟨W, w1, w2⟩, w3, w4, w5⟩ := (fr.and_eventually ((eventually_root_large_or_near_root P P0 f0).and ((eventually_all.2 fun i => (D i).2).and (eventually_all.2 D')))).exists
  choose g hg using fun l => show ∃ i, W l ∈ (d i).P by
    have m := (w2 l).1
    have nc {o j} (q : W l ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (v o j) (V o j) (ρ o) (β o j) ∧ ‖X.ev (W l) (v o j) - z o‖ ≤ γ) (c : V o j ∈ A.C) := w5 ⟨⟨o, j⟩, c⟩ _ q.1 (le_trans (by simpa [(z1 o).2 j c, norm_coe_Qb] using q.2) (g2 _)) (w2 l).2.1
    obtain a | ⟨y, a, a'⟩ := w3 _ (w2 l).2.2
    · obtain ⟨s, s'⟩ := inv_mem_and_ev_inv m.1 m.2.1 fun o => by simpa [o] using (inv_pos.2 f0).trans a
      exact (h2 none _ ⟨m.1, s, trivial⟩ (show ‖algebraMap _ ℂ_[p] (X.ev _ t⁻¹) - 0‖ < _ by rw [s', sub_zero, map_inv₀, norm_inv]; exact (inv_lt_of_inv_lt₀ f0 a).trans_le (f1 _))).elim fun j o => ⟨⟨⟨_, j⟩, nc o⟩, i2 _ _ o.1 (o.2.trans (g1 _))⟩
    exact (h2 (some ⟨y, hY ▸ Multiset.mem_toFinset.2 a⟩) _ m (a'.trans_le (f1 _))).elim fun j o => ⟨⟨⟨_, j⟩, nc o⟩, i2 _ _ o.1 (o.2.trans (g1 _))⟩
  have := Fintype.ofFinite {i : Σ o, κ o // V _ i.2 ∉ A.C}
  let σ := (Fintype.equivFin {i // μ i ≠ 0}).symm
  refine ⟨_, fun i => d (σ i), fun i => μ (σ i), fun i => ⟨⟨(D _).1.1, (D _).1.2.1, (σ i).2, (D _).1.2.2⟩, fun j s m U a a' => have o := (D (σ i)).1.2.1.2.1
    σ.injective (Subtype.ext (Subtype.ext (dj _ _ _ (i1 _ (smul_mem_sheetPlaces o.2.2.2.1 (l1_le o.2.1) m a)) (i1 _ a'))))⟩, ?_⟩
  rw [σ.sum_comp fun i => μ i, ← Finset.sum_subtype (Finset.univ.filter (μ · ≠ 0)) (by simp), Finset.sum_filter_ne_zero, ← Finset.card_fin r, Finset.card_eq_sum_card_fiberwise (f := g) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun i _ => (Finset.card_image_of_injective _ (.of_comp (f := (X.ev · t)) w1)).ge.trans (w4 i _ (Finset.forall_mem_image.2 fun l m => ⟨(Finset.mem_filter.1 m).2 ▸ hg l, (w2 l).2.1, Finset.forall_mem_image.2 fun l' _ s a o => congrArg W (w1 ?_)⟩))
  exact (o ▸ smul_mem_PP_of_mem_Fx_insert_Cs (Z := {X.ev (W l) t}) (l1_le ft a) ⟨(w2 l).1.1, (w2 l).1.2.1, rfl⟩).2.2.symm
theorem zd_4 (p2 : p ≠ 2) {e r c} (hy : A.IsHyperbolic₂) (c0 : A.C = ∅ ∨ A.C4) (er : A.RankCuspCondition r c) (hz : A.IsPadicClass p e) (nz : ¬ IsClassWithoutForm A e) (po : ∀ V ∈ A.C, ¬ A.Z0 V e) : ∃ (k : ℕ) (d : Fin k → _) (μ : Fin k → ℕ), HasZerosOfExactOrders A e d μ ∧ ∑ i, μ i = r := by
  obtain ⟨k, d, μ, zm, l⟩ := c0.elim (fun o => zeroCountLowerBound_holds p X p2 A e r c hy o er hz nz) fun o => zd_l p2 hy o er hz po
  obtain ⟨D, le, nb⟩ := exists_level_base_point_free p2 hy
  obtain ⟨k₁, d₁, f, z₁, -, s₁⟩ := ((lm_of p X p2 A).2 D le).1 e k d μ 0 _ zm (hom_indicator_of_le hz le) (by rw [pow_zero, one_smul])
  exact ⟨k, d, μ, zm, (Nat.le_of_mul_le_mul_right (s₁.ge.trans (sum_zero_orders_le_rank p2 nb z₁ lm_of zeroSplits_aux ((ev_holds p X p2 A).2 r c D er le))) (Nat.pos_of_ne_zero ((levelsRanksParameters_holds p X p2 A).2.1 D le).2.2.2.1)).antisymm l⟩
end ProPGrothendieck.CurvesOverTowers.M
