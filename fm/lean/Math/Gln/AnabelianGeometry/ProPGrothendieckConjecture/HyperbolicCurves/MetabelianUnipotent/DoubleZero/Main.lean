import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.DoubleZero.GenericForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.DoubleZero.ValuesDetermineClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.DoubleZero.ProportionalValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.HyperellipticFibres

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise
theorem f9_of (cd : SubdiscAnalyticVanishing) (b9 : B9) : F9 := by
  classical
  rintro p _ Y S _ h x fr ch X A tg cs rfl nh h6 κ ⟨_, _, _, _, mp₁⟩ μ - ⟨rfl, rfl, rfl, rfl⟩ sc ek ζ c c' V W tn dz zc zc' e
  obtain rfl : W = V := Subtype.ext e
  have hp := Y.odd
  obtain ⟨m, n, E, l, G, li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨_, _, _, -, ⟨gd, -⟩, -⟩ := s9_i6_of_forms_separate_points p Y S _ h x fr ch X A tg cs nh h6 n G ∅ _ univ_mem sp
  have n4 : 4 ≤ n := by
    obtain ⟨Φ, f1, -⟩ := p5_lin A.mp fr
    have k1 := (Submodule.finrank_mono (show LinearMap.ker Φ ≤ A.KernelCocycleValues ⊤ x 1 from fun α a => Submodule.subset_span ⟨_, (Zc_hm_and_hm_comp₂ fr α).1, (Zc_hm_and_hm_comp₂ fr α).2, (f1 α).trans a⟩)).trans_eq
      (kernelValuesFinrank_holds p Y S ⊤ h x fr ch X A tg cs ⟨1, duality_isCocycle_aux, fun _ m => (m trivial).elim⟩ ⟨0, by simp⟩)
    have k2 := Φ.finrank_range_add_finrank_ker
    have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun i (U : A.P) => (X.ev U (G i) : ℂ_[p]))
    have k3 := (Submodule.finrank_mono (show LinearMap.range Φ ≤ Submodule.span _ (Set.range fun i (U : A.P) => (X.ev U (G i) : ℂ_[p])) by
      rintro _ ⟨α, rfl⟩
      obtain ⟨a, ha, -⟩ := un _ (Zc_hm_and_hm_comp₂ fr α).1
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a.2, (funext fun U => by simpa using (bz_eq_sum_ev ⊤ he hl ha U).symm : _ = A.bz 1 _).trans (f1 α)⟩)).trans (finrank_range_le_card _)
    simp at k2 k3
    omega
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
  obtain ⟨ν, -, -, -, -, -, hν⟩ := exists_abelianization_coordinates fr
  let B : Fin 2 → Cu X Y.Q := ![A, ⟨_, _, _, _, mp₁⟩]
  have cf := fun k c z => (koszulCocycleRows_holds p Y S ⊤ h x fr ch X (B k) (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)).2.2.1 ζ c tn.1 z
  have Z := (zeros_lemma_holds p X hp _ _ A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun (U : A.P) i => ![A.bz ζ.1 c, (B 1).bz ζ.1 c', A.bz ζ.1 c', (B 1).bz ζ.1 c] i U)
    (fun i => by fin_cases i; exacts [cf 0 c zc, cf 1 c' zc', cf 0 c' zc', cf 1 c zc]) (.X 0 * .X 1 - .X 2 * .X 3)) fun f => ?_
  · have := congrFun Z W
    simp only [map_sub, map_mul, MvPolynomial.eval_X] at this
    exact sub_eq_zero.1 this
  obtain ⟨V, a, ω, v, la, hω, rg, z0, z1, v2, zs⟩ := exists_generic_form_one_double_zero hp A isOpen_univ d li n4 sp (fun U => ⟨_, gd.1, gd.2.1 U⟩) nh (Finset.univ.image fun u : _ × _ => l u.1 (x u.2)) f
  refine v ⟨V, ?_, rfl⟩
  have lw : A.Lw ⊤ ω := (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, hω.symm⟩)
  have lg : ChartFunctionCondition A.t A.B A.J ω := ⟨fun s m => lw.1 s ⟨m, trivial⟩, fun U u => lw.2.1 ⟨U, u⟩, fun U w w' o => (lw.2.2 U w w' o).1⟩
  have zl := fun t : ℂ_[p] => cocycle_sum_mul (fun i => (hl i).1.1) fun i => t * a i
  have bl : ∀ (t : ℂ_[p]) U, A.bz 1 (fun u => ∑ i, t * a i * l i u) U = t * X.ev U ω := fun t U => by
    rw [bz_eq_sum_ev ⊤ he hl (a := 0) (b := fun i => t * a i) (by simp), hω, (sum_smul_mem_and_eval_sum U.2.1 a fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 U).2]
    simp only [PadicComplex.coe_eq, map_sum, map_mul, Finset.mul_sum, mul_assoc]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (zl 1).2.1
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := 1 / (|M| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at t1
  have t2 := norm_pos_iff.1 t0
  have ng : (-fun u => ∑ i, t * a i * l i u) = fun u => ∑ i, -t * a i * l i u := funext fun u => by simp
  have o2 : ∀ j < 2, X.ev V (D^[j] ω) = 0 := fun j o => by interval_cases j; exacts [z0, z1]
  have b1 : ∀ U : A.P, (B 1).bz 1 (fun u => ∑ i, t * a i * l i u) U = μ * t * X.ev U ω := fun U => (congrFun (sc _ (zl t)) U).trans (by rw [Pi.smul_apply, bl, mul_assoc]; rfl)
  have := f9_key S fr ch cd tg cs (G := ω) ⟨⟨zl t, fun u m => ?_⟩, fun u => ⟨fun o => ⟨trivial, fun w k _ => ?_⟩, fun o => Finset.sum_eq_zero fun i _ => by rw [o.2 _ (hl i).1 (hl i).1.1, mul_zero]⟩⟩
    (fun U o => ng ▸ vanishingOrder_of_iterate_derivation_eq_zero lg (bl _) d U 1 fun j k => by interval_cases j; exact o) (ng ▸ bl _) (neg_ne_zero.2 t2) (exists_coboundary_combination_of_double_zero b9 S fr ch tg cs nh lw rg z0 v2 zs) B (Fin.cons V (Fin.cons V finZeroElim))
    (Fin.forall_fin_two.2 ⟨(bl t V).trans (by simp [z0]), (b1 V).trans (by simp [z0])⟩) (Fin.forall_fin_two.2 ⟨vanishingOrder_of_iterate_derivation_eq_zero lg (bl t) d V 2 o2, vanishingOrder_of_iterate_derivation_eq_zero (A := B 1) lg b1 d V 2 o2⟩)
    (Fin.forall_fin_two.2 ⟨fun _ _ _ _ _ => .rfl, ek⟩) tn dz zc zc'
  · simp only [map_sub, map_mul, MvPolynomial.eval_X]
    exact sub_eq_zero.2 this
  · have := (hM u m).trans (le_abs_self M)
    simp only [one_mul, mul_assoc, ← Finset.mul_sum, norm_mul] at this ⊢
    nlinarith
  · obtain ⟨b, hb⟩ := weight_one_class_no_weight_zero_part hp tt_holds ch (nearOne_mono ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1 fun s o => o.imp fun _ => And.left) (fun i => (he i).1) (fun i => (hl i).1) un k
    have := eq_zero_of_dotProduct_eq_zero_of_linearIndependent la (γ := fun i => l i u) (fun i => hν u trivial _ (hl i).1.1 ▸ sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) (mul_left_cancel₀ t2 (by
        rw [mul_zero, ← o, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring))
    rw [hb u trivial]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun this i)
end ProPGrothendieck.HyperbolicCurves
