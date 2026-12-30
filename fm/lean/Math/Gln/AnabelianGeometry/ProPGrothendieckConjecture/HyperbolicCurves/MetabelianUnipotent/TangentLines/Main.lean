import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.MapOnForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem g3_main (mv : ∀ {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (A : Cu X Y.Q), A.IsProPGroupOfCurve₂ → (∀ V, ¬ A.IsCuspPlace V) → ∀ n (f : Fin n → X.Ω) (l : Fin n → Y.Q → ℂ_[p]) (Θ : Set X.Au) (E : Set A.P), Θ.Finite → E.Finite →
    LinearIndependent (Qb p) f → (∀ r, A.HasWeight₂ ⊤ 1 (l r)) → (∃ r, l r ≠ 0) → (∀ θ ∈ Θ, θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ¬ classesConjInvariantNearOne A l θ) → ∃ᶠ (V : A.P) in A.𝓩, ∀ W : A.P, (W ∈ E ∨ ∃ θ ∈ Θ, θ • W.1 = V.1) →
      ∀ L, L = ∑ r, (X.ev V (f r) : ℂ_[p]) • l r → ∀ c ∈ Set.range L, ¬ A.IsBoundaryOfFourPointClass ⊤ L ![V, W, V, V] c) (ne : formHyperplaneNotDescend) : G3 := by
  rintro p _ Y S O h x sy ch X A tg nc rfl nh h6 ξ lm wv
  have hp := Y.odd
  have ht := A.mp.rc.1
  obtain ⟨ex, ⟨T, sp⟩, Ξ, hΞ⟩ := exists_linear_map_on_forms tg (ξ := ξ) ⟨fun l z => (lm l z).2, wv⟩
  obtain ⟨D, dt⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  refine (generalMovingFormExists_holds p Y S _ h x sy ch X A tg nc rfl nh h6 Ξ D dt fun G m => (hΞ G m).1).imp (fun ⟨μ, W, a, b, c⟩ => ⟨μ, W, a, b, fun l G z m e r => funext fun V => ?_⟩) ?_
  swap
  · rw [(hΞ G m).2 l z e, c G m r, Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_c_mul V.2.1 _ (m.2.1 V), Pi.smul_apply, e, coe_Qb_mul, smul_eq_mul]
  rintro ⟨n, f, H, G₀, n3, lf, li, hG, lw, z1, z2, si, rg, bp⟩
  choose l l1 l2 using fun r => ex _ (lw r)
  obtain ⟨Θ, fΘ, hΘ, co⟩ := movingZerosFinitelyManyBranches_holds p X hp _ A tg nc nh n f H lf li lw
  let o : Fin n := ⟨0, by omega⟩
  have jl := re_le A.mp.rc A.mp.ft
  have jg := homomorphismSpace_gm_of_rc A.mp.rc
  obtain ⟨R, pR, fR, hR⟩ := exists_finite_place_representatives hp ht jl jg ((mem_cofinite.1 (((ev_holds₂ p X hp).2 _ ht).2.2 _ (li.ne_zero o))).union A.mp.rc.2.1)
  obtain ⟨R', pR', fR', hR'⟩ := exists_finite_place_representatives (t := A.t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  have fE := fR.preimage (f := fun W : A.P => W.1) Subtype.val_injective.injOn
  have me := fun y => eventually_places_of_eventually_cofinite (A := A) (eventually_cofinite_mem_of_mem_PP ht y)
  refine ((mv A tg nc n f l (Θ \ A.J) _ fΘ.sdiff fE lf l1 ⟨o, fun e => li.ne_zero o (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp ht A.mp.rc.2.1 fun V v => ?_)⟩ fun θ m =>
    ⟨(hΘ θ m.1).1, fun i => m.2 (ne p X hp _ A tg nc n H l G₀ n3 li hG (fun r => ⟨lw r, l1 r, l2 r⟩) θ (hΘ θ m.1).1 i)⟩).and_eventually
    ((co.and (eventually_all.2 fun r => me (f r))).and (((eventually_all_finite fΘ).2 fun θ m => (eventually_all.2 fun r => me (θ (D (H r)))).and ((neBot_and_eventually_eval_ne_zero hp).2 _ (si θ (hΘ θ m).1 (hΘ θ m).2))).and
      ((eventually_all_finite (fR.union fR')).2 fun W m => eventually_all.2 (valuation_le_moving_form lf li (fun r => (lw r).1) (m.elim (fun m => (pR m).1) fun m => (pR' m).1)))))).mono ?_
  · have := (wv_sum_and_bz_sum_eq_ev_sum (A := A) (l := l) (g := H) (fun r => ⟨l1 r, lw r, l2 r⟩) 0).2 ⟨V, v⟩
    simp only [Pi.zero_apply, zero_smul, coe_Qb_eq_algebraMap, map_zero, Finset.sum_const_zero, place_ev_zero v.1] at this
    rw [← e, l2] at this
    exact (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 this
  rintro V ⟨q, ⟨co, mf⟩, si, mx⟩
  have cm := wv_sum_and_bz_sum_eq_ev_sum (A := A) (l := l) (g := H) fun r => ⟨l1 r, lw r, l2 r⟩
  have lG : A.Lw ⊤ (∑ r, X.ev V (f r) • H r) := (sp _).2 (sum_mem fun r _ => T.smul_mem _ ((sp _).1 (lw r)))
  have eG := fun W : A.P => (sum_smul_mem_and_eval_sum W.2.1 (fun r => X.ev V (f r)) fun r => (lw r).2.1 W).2
  have y1 : X.ev V (∑ r, X.ev V (f r) • H r) = 0 := by rw [eG, ← ev_sum_mul V.2.1 mf fun r => (lw r).2.1 V, z1, place_ev_zero V.2.1]
  have y2 : X.ev V (Ξ (∑ r, X.ev V (f r) • H r)) = 0 := by
    have m := fun r => (hΞ _ (lw r)).1.2.1 V
    simp only [map_sum, map_smul]
    rw [(sum_smul_mem_and_eval_sum V.2.1 _ m).2, ← ev_sum_mul V.2.1 mf m, z2, place_ev_zero V.2.1]
  have y3 : ∀ W : A.P, X.ev W (∑ r, X.ev V (f r) • H r) = 0 → (∃ U : A.P, (U.1 ∈ R ∨ ∃ θ ∈ Θ, θ • U.1 = V.1) ∧ A.AreConjugatePlaces₂ ⊤ U W) ∧
      W.1.valuation (A.t - X.c (X.ev W A.t)) ≤ W.1.valuation (∑ r, X.ev V (f r) • H r) := fun W z => by
    rcases co W (eG W ▸ z) with a | ⟨θ, m, U, a, s, b, c⟩
    · obtain ⟨U, m, s, b, c⟩ := hR W ⟨W.2.1, W.2.2.1, .inl fun k => ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (k W ⟨W.2.1, W.2.2.1, rfl⟩)).2 (a o)⟩
      obtain ⟨r, e⟩ := bp W
      exact ⟨⟨⟨U, by simpa [← c] using smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (jl b)) W.2⟩, .inl m, s, ⟨b, trivial⟩, c⟩, e.trans (c ▸ mx U (.inl m) r s b)⟩
    refine ⟨⟨U, .inr ⟨θ, m, a⟩, s, b, c⟩, (valuation_eq_of_simple_zero dt lG z fun e => (si θ m).2 ?_).ge⟩
    have k := fun r => apply_mem_smul_valuationSubring_iff.1 (a.symm ▸ (si θ m).1 r)
    rw [← c, eval_smul_eq_of_mem_fibreSums b fun g j => aut_fixes_derivation_of_fixes dt j.1 (lG.1 g j)] at e
    simp only [map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum U.2.1 _ k).2, fun r => (ev_smul_apply_of_fixes_c U.2.1 (geometricAutAlgHom (hΘ θ m).1).commutes (k r)).symm, a] at e
    rw [ev_sum_mul V.2.1 mf (si θ m).1, e]
  replace q := fun W m => q W m _ rfl
  obtain ⟨wL, eL⟩ := cm fun r => X.ev V (f r)
  generalize ∑ r, X.ev V (f r) • H r = G, ∑ r, (X.ev V (f r) : ℂ_[p]) • l r = L at *
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn wL.1.2.1
  have M0 : 0 < |M| + 1 := by positivity
  obtain ⟨τ, t0, t1⟩ := NormedField.exists_norm_lt (Qb p) (inv_pos.2 M0)
  rw [norm_pos_iff] at t0
  obtain ⟨w', e'⟩ := wv_sum_and_bz_sum_eq_ev_sum (A := A) (l := ![L]) (g := ![G]) (Fin.forall_fin_one.2 ⟨wL, lG, eL⟩) ![τ]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at w' e'
  have l' := (sp _).2 (T.smul_mem τ ((sp _).1 lG))
  have sv : ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → W.valuation (τ • G) = W.valuation G := fun W v => by rw [Algebra.smul_def, map_mul, ← c_eq_algebraMap₂, valuation_c_eq_one v t0, one_mul]
  have sz : ∀ W : A.P, X.ev W (τ • G) = 0 ↔ X.ev W G = 0 := fun W => by rw [ev_eq_zero_iff_valuation_lt_one W.2.1 (l'.2.1 W), ev_eq_zero_iff_valuation_lt_one W.2.1 (lG.2.1 W), sv _ W.2.1]
  have eq : Equivalence (A.AreConjugatePlaces₂ ⊤) := ⟨fun _ => ⟨1, ⟨one_mem _, trivial⟩, one_smul _ _⟩, fun ⟨s, m, e⟩ => ⟨s⁻¹, mv_inv m, inv_smul_eq_iff.2 e.symm⟩,
    fun ⟨s, m, e⟩ ⟨s', m', e'⟩ => ⟨s' * s, mv_mul m' m, by rw [mul_smul, e, e']⟩⟩
  have cz : ∀ U W, A.AreConjugatePlaces₂ ⊤ U W → X.ev U G = 0 → X.ev W G = 0 := fun U W ⟨s, m, e⟩ z => by rw [← e, eval_smul_eq_of_mem_fibreSums m lG.1, z]
  obtain ⟨m, U, hU, inj⟩ := exists_fin_representatives_of_equivalence (fun W : A.P => X.ev W G = 0 ∧ ¬ A.AreConjugatePlaces₂ ⊤ V W) eq (R := {U | U.1 ∈ R ∨ ∃ θ ∈ Θ, θ • U.1 = V.1})
    (fE.union (((fΘ.image (·⁻¹ • V.1)).preimage Subtype.val_injective.injOn).subset fun U ⟨θ, a, b⟩ => ⟨θ, a, inv_smul_eq_iff.2 b.symm⟩)) (fun W z => (y3 W z.1).1)
    fun U W j z => ⟨cz U W j z.1, fun k => z.2 (eq.trans k (eq.symm j))⟩
  have zU := fun i => (hU _).2 ⟨i, eq.refl _⟩
  refine ⟨(τ : ℂ_[p]) • L, m, Fin.cons V U, rfl, ⟨⟨w'.1, fun u _ => ?_⟩, w', ⟨τ • G, ⟨gd_of_valuation_le l' (fun W w w' pm => ?_) fun W z => sv _ W.2.1 ▸ (y3 W ((sz W).1 z)).2, ?_, fun W => ?_⟩, e'⟩, ?_⟩, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, PadicComplex.norm_extends]
    exact (mul_le_mul t1.le ((hM u trivial).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (inv_pos.2 M0).le).trans_eq (inv_mul_cancel₀ M0.ne')
  · have v := pl_of_pm_homomorphismSpace pm
    obtain ⟨r, k⟩ := rg W
    obtain ⟨Z, a, s, b, rfl⟩ : ∃ Z ∈ R ∪ R', ∃ s ∈ A.J, s • Z = W := pm.elim (fun q => (hR W (PP_mono Set.subset_union_right q.1)).imp fun _ k => ⟨.inl k.1, k.2⟩)
      fun q => (hR' W ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v q.2.1⟩).imp fun _ k => ⟨.inr k.1, k.2⟩
    exact ⟨_, lw r, k, sv _ v ▸ mx Z a r s b⟩
  · exact Fin.forall_fin_succ.2 ⟨Fin.forall_fin_succ.2 ⟨fun _ => rfl, fun j k => ((zU j).2 k).elim⟩,
      fun i => Fin.forall_fin_succ.2 ⟨fun k => ((zU i).2 (eq.symm k)).elim, fun j k => congrArg _ (inj i j k)⟩⟩
  · rw [sz, Fin.exists_fin_succ]
    exact ⟨fun z => or_iff_not_imp_left.2 fun k => (hU W).1 ⟨z, k⟩, fun z => z.elim (cz _ _ · y1) fun k => ((hU W).2 k).1⟩
  · refine Fin.forall_fin_succ.2 ⟨fun _ _ _ => rfl, ?_⟩
    rintro i _ ⟨u, rfl⟩ k
    obtain ⟨Z, a, b⟩ := (y3 _ (zU i).1).1
    obtain ⟨c, c1, c2⟩ := exists_mem_range_qd_of_qd_smul tg wL t0 b k
    exact (q Z (a.imp_right fun ⟨θ, a1, a2⟩ => ⟨θ, ⟨a1, fun j => (zU i).2 (eq.trans (eq.symm ⟨θ, ⟨j, trivial⟩, a2⟩) b)⟩, a2⟩) c c1 c2).elim
  · rw [(hΞ _ l').2 _ w'.1 e', map_smul, Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_c_mul V.2.1 _ ((hΞ _ lG).1.2.1 V), y2]
    simp
end ProPGrothendieck.HyperbolicCurves
