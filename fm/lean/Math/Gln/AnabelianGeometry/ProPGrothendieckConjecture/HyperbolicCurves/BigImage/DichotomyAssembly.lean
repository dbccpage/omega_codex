import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.ConjugationDichotomy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisConjugationOfMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EigenvectorSpan

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem bigImageOnGoodLayers_of_bigImageGeneric (zp : ProPGrothendieck.HyperbolicCurves.PowersReducibleOfScalarOpenSubgroup) (b1 : ProPGrothendieck.HyperbolicCurves.B1) (b2 : ProPGrothendieck.HyperbolicCurves.B2) (bt : ProPGrothendieck.HyperbolicCurves.BigImageGeneric) : ProPGrothendieck.HyperbolicCurves.BigImageOnGoodLayers := by
  have _ := bt
  intro p hp Y st O h x hs ch X A tg cs ky nb r i e S en fS
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle st characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y st O h x hs ch X A i j).1) i
  have := H.dm
  have ex : ∀ a : Ix h, ∃ k : Fin h, (.inl k ≠ a ∧ .inl k ≠ a.swap) ∧ .inr k ≠ a ∧ .inr k ≠ a.swap := fun a => by
    have := Fin.nontrivial_iff_two_le.2 (hs.2.elim fun _ s => s.2.1)
    rcases a with a | a <;> exact (exists_ne a).imp fun k n => by simp [n]
  have r2 : 2 ≤ r := by
    obtain ⟨k, a, b⟩ := ex i
    obtain ⟨u, a⟩ := (en.2 _).2 a
    obtain ⟨v, b⟩ := (en.2 _).2 b
    exact Fin.nontrivial_iff_two_le.1 ⟨u, v, fun c => by simp [c, b] at a⟩
  obtain ⟨E, _, _, _, _, _, k, T, fT, ST, gl, sm, kc, cj⟩ := exists_compact_group_conj_stable st hs ch A tg S fS
  have tv := fun g => ((gl _).2 ⟨g, rfl⟩).2
  choose a ha using fun g => exists_analytic_matrix_eq_actionMatrix (e := e) H (tv g)
  let d : AnalyticFunctionAlgebra₂ p O := (⟨_, H.W (x i)⟩ - 1) ^ 2
  have a1 : a 1 = d • 1 := matrix_ext_of_map_apply fun ψ => by
    rw [ha, matrix_map_eval_smul, Matrix.map_one _ rfl rfl, map_one]; exact actionMatrix_one_eq_smul_one H.U en ψ.2.1
  have am : ∀ g g', a g * a g' = d • a (g * g') := fun g g' => matrix_ext_of_map_apply fun ψ => by
    have := actionMatrix_mul_eq_smul_actionMatrix H.U en ch (tv g).1 (tv g').1 (dp_sym (tv g').1) ψ.2.1
    rw [character_comp_eq_of_tv H (tv g), show ψ.1 _ = ψ.1 (x i) from congrFun (character_comp_eq_of_tv H (tv g) ψ) _] at this
    rw [matrix_map_eval_mul, matrix_map_eval_smul, ha, ha, ha, map_mul]; exact this
  let ev : CharacterSpace₂ p O → AnalyticFunctionAlgebra₂ p O →+* ℂ_[p] := fun ψ => ((Pi.evalAlgHom ℂ_[p] _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val).toRingHom
  have R : ∀ ψ : CharacterSpace₂ p O, ψ.1 (x i) ≠ 1 → ∃ (ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p]) (c : ℂ_[p]), c ≠ 0 ∧ (∀ g, my O x i e (k g) ψ.1 = c • ρ g) ∧ Continuous ρ ∧
      ∀ g, Tendsto (fun j => ρ g ^ p ^ j) atTop (𝓝 1) := fun ψ n => by
    have n' : ev ψ d ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 n)
    obtain ⟨ρ, q⟩ := exists_monoidHom_map_eq_smul am a1 _ n'
    replace q : ∀ g, my O x i e (k g) ψ.1 = ev ψ d • ρ g := fun g => (ha g ψ).symm.trans (q g)
    have key : ∀ {I : Type} (F : Filter I) (g : I → E) g₀, (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → ∀ u ∈ O, Tendsto (fun j => c (k (g j)⁻¹ u)) F (𝓝 (c (k g₀⁻¹ u)))) → Tendsto (ρ ∘ g) F (𝓝 (ρ g₀)) := fun F g g₀ t => by
      simp only [Function.comp_def, fun g => (eq_inv_smul_iff₀ n').2 (q g).symm, map_inv] at t ⊢
      refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l => Tendsto.const_mul _ ?_
      simp only [my_apply, character_comp_eq_of_tv H (tv _)]
      exact (((t _ (H.U.k ψ.2.1 _ _) _ (H.U.m _)).const_mul _).sub ((t _ (H.U.k ψ.2.1 _ _) _ (H.U.m _)).mul_const _)).const_mul _
    refine ⟨ρ, _, n', q, continuous_iff_continuousAt.2 fun g => key _ id g fun c z u m =>
      ((z.2.1.comp_continuous (kc u) fun e => ((sm e).2.1 u).2 m).comp continuous_inv).tendsto g, fun g => ?_⟩
    simpa [Function.comp_def] using key atTop (fun j => g ^ p ^ j) 1 fun c z u m => by
      simpa using p3_val (((quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 st hs ch (sm g⁻¹)).2 _ c z).tendsto_at m)
  have m0 : r.factorial * p ^ r ≠ 0 := mul_ne_zero r.factorial_ne_zero (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨j, m', nd, em⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.out.ne_one
  let N := Subgroup.closure (Set.range fun g : E => g ^ (r.factorial * p ^ r))
  rcases properPointwiseDichotomy_holds p Y st O h x hs ch X A tg cs ky r i e (N.map k) en (by rintro _ ⟨g, -, rfl⟩; exact tv g) ⟨T, fT, fun s u κ ga => by
      rintro _ ⟨g, v, rfl⟩
      obtain ⟨c, f⟩ := cj κ ⟨s, u, ga⟩
      refine ⟨1, one_mem _, c g, ((Subgroup.closure_le (N.comap c)).2 ?_) v, by simp [f]⟩
      rintro _ ⟨g, rfl⟩
      exact Subgroup.subset_closure ⟨c g, (map_pow c _ _).symm⟩⟩ with sc | ⟨δ, δm, δ0, so⟩
  · obtain ⟨κ, u, v, w⟩ := b1 p Y st O h x hs ch X A tg cs nb T fT j
    obtain ⟨g, rfl⟩ := (gl κ).1 ⟨u, v⟩
    refine (w ky ?_).elim
    rw [← map_pow]
    refine isContinuousActionFixing_of_scalar_off_wall H (fun a => (ex a).elim fun _ b => ⟨_, b.1⟩) (tv _) fun ψ n => ?_
    obtain ⟨ρ, c, c0, q, -, t⟩ := R ψ n
    obtain ⟨b, f⟩ := actionMatrix_inv_scalar_of_isTrivialOnHoms_inv H en (map_inv k _ ▸ tv _) (sc _ ⟨_, Subgroup.subset_closure ⟨g, rfl⟩, rfl⟩) ψ
    beta_reduce at f
    rw [← map_inv, q, ← eq_inv_smul_iff₀ c0, smul_smul, em, pow_mul, ← inv_pow, map_pow] at f
    obtain ⟨b, f⟩ := scalar_of_pow_scalar_of_coprime_of_tendsto (hp.out.coprime_iff_not_dvd.2 nd) (fun z => nd (z ▸ dvd_zero _)) f (t _)
    have t := tv (g ^ p ^ j)⁻¹
    have f' := q (g ^ p ^ j)⁻¹
    rw [f, smul_smul] at f'
    rw [map_inv] at t f'
    exact ⟨_, fun c z => coboundary_sub_smul_of_actionMatrix_scalar H.U en ch t.1 (dp_sym t.1) (character_comp_eq_of_tv H t ψ) n f' z⟩
  obtain ⟨σ, m, km⟩ := q1_of j_B koszulCocycleRows_holds p Y st O h x hs ch X A r i e en
  obtain ⟨ε, ε0, D⟩ := conjugation_dichotomy (A.kq O x i e σ m) b2 (q3_of j_B koszulCocycleRows_holds kernelValuesFinrank_holds (q2_of j_B koszulCocycleRows_holds j_l1 kl_holds) p Y st O h x hs ch X A tg cs r i e σ m en km ky) ⟨0, by omega⟩ (a := a) (d := d)
    (m := r.factorial * p ^ r) (H.d.elim fun ξ n => pow_ne_zero _ fun z => n (sub_eq_zero.1 (congrFun (congrArg Subtype.val z) ξ))) am a1
    (fun f g => by rw [pow_mul, show f g ^ r.factorial = 1 by simpa [Fintype.card_perm] using pow_card_eq_one (x := f g), one_pow])
    (mem_iInf_of_mem fT.toFinset (mem_principal.2 fun (y : A.E) u g => by
      obtain ⟨c, f⟩ := cj y.1.2 ⟨_, by simpa using u, y.2⟩
      exact ⟨c g, galois_conj_matrix_eq_smul H en km y (tv g) (f g ▸ tv _) (ha g) (f g ▸ ha _)⟩)) (δ := ⟨δ, δm⟩) (fun z => δ0 (congrArg Subtype.val z)) fun ζ n =>
      eq_top_iff.2 ((so ζ.1 ζ.2 n).2.ge.trans (Submodule.span_mono (by rintro _ ⟨_, ⟨g, v, rfl⟩, rfl⟩; exact ⟨⟨g, v⟩, ha g _⟩)))
  change AnalyticFunctionAlgebra₂ p O at ε
  refine ⟨δ * ε.1, mul_mem δm ε.2, fun z => mul_ne_zero (show (⟨δ, δm⟩ : AnalyticFunctionAlgebra₂ p O) ≠ 0 from fun z => δ0 (congrArg Subtype.val z)) ε0 (Subtype.ext z), fun ζ tr n => ?_⟩
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 n
  obtain ⟨n0, so⟩ := so ζ tr n1
  obtain ⟨ρ, c, c0, q, rc, t⟩ := R ζ n0
  replace D : (∀ y, bracketKroneckerMap ℂ_[p] r y ∈ Submodule.span ℂ_[p] (Set.range fun g => beA ((a g).map (ev ζ)))) ∨ ∀ i j, ∃ c : Matrix _ _ ℂ_[p],
    (∀ y, (c * bracketKroneckerMap ℂ_[p] r y).trace = (y - y ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) i j) ∧ ∀ g, (c * beA ((a g).map (ev ζ))).trace = 0 := D (ev ζ) n2
  simp only [show ∀ g, (a g).map (ev ζ) = _ from fun g => ha g ζ] at D
  rcases D with D | D
  · obtain ⟨-, u, v⟩ := span_kroneckerAdjugate_mul_closed ρ c0 q rfl
    refine ⟨n0, (le_finrank_of_bracketKroneckerMap_mem r2 _ u v D).trans (Submodule.finrank_mono (Submodule.span_mono ?_))⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨⟨s, u, v⟩, w⟩ := (gl _).2 ⟨g, rfl⟩
    exact ⟨_, ⟨_, ⟨⟨s, Fx_le_Fx_of_subset ST u, v⟩, w⟩, rfl⟩, rfl⟩
  choose y y1 y2 using D
  have y3 : ∀ i j g, (y i j * beA (ρ g)).trace = 0 := fun i j g => by simpa [q, kroneckerAdjugate_smul, c0] using y2 i j g
  obtain ⟨U, u1, u2, u3⟩ := exists_nhds_one_scalar_of_trace_eq_zero _ y y1 fun i j => by simpa [kroneckerAdjugate_one] using y3 i j 1
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (u1.preimage rc) (by simpa using u2)
  refine (zp p r E ρ r2 rc t W.toOpenSubgroup r (Nat.lt_pow_self hp.out.one_lt).le (fun g v => ⟨_, u3 _ (hW v) (y3 · · g)⟩) (eq_top_iff.2 (so.ge.trans (Submodule.span_le.2 ?_)))).elim
  rintro _ ⟨_, ⟨g, v, rfl⟩, rfl⟩
  simp only [q]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, Subgroup.closure_mono (by rintro _ ⟨g, rfl⟩; exact ⟨_, (pow_mul _ _ _).symm⟩) v, rfl⟩)
end ProPGrothendieck.HyperbolicCurves
