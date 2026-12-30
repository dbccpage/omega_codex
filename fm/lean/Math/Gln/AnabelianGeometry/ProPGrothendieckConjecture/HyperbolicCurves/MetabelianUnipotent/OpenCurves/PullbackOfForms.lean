import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PullbackUpToFactor

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A A₁ : Cu X Q} {θ : X.Ω ≃ₐ[Qb p] X.Ω}
theorem fixes_image_parameter_of_mem (im : A₁.Im A θ) {s} (m : s ∈ A₁.J) : s ∈ X.PointwiseFixingSubgroup {θ A.t} := by
  obtain ⟨s', a, b, -⟩ := im s m
  exact mem_Fx_singleton_iff.2 ((b _).trans (congrArg θ (mem_Fx_singleton_iff.1 (A.mp.ft a))))
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem pullback_form_eq_eval (hp : p ≠ 2) (im : A₁.Im A θ) {l G V} (o : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (g : A.Lw ⊤ G) (e : ∀ W, A.bz 1 l W = X.ev W G) (v : V ∈ X.PP (θ A.t) A.Bᶜ) :
    θ G ∈ V ∧ cr X (θ A.t) 1 (l ∘ A₁.π) V = X.ev V (θ G) := by
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ θ.commutes a
  have h : ∀ s ∈ A₁.J, A.π (τ⁻¹ * s * τ) = A₁.π s := fun s m => by
    obtain ⟨s', -, b, d⟩ := im s m
    rw [show τ⁻¹ * s * τ = s' from AlgEquiv.ext fun z => τ.symm_apply_eq.2 (b z), d]
  obtain ⟨W, rfl⟩ := MulAction.surjective τ V
  have a : IsPlaceTrivialOnConstants ℚ_[p] W := by simpa using Pl_smul_valuationSubring v.1 τ⁻¹
  have b := (apply_mem_smul_valuationSubring_iff (s := τ)).1 v.2.1
  have w : W ∈ X.PP A.t A.Bᶜ := ⟨a, b, ev_smul_apply_of_fixes_c a (s := τ) θ.commutes b ▸ v.2.2⟩
  have := (fieldNaturality_holds p X hp _ _ _ _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ o) _ w).2.1 τ
  simp only [chi_eq_one_of_mem_Fx_Cs c, res_eq_one_iff_fixes_Cs.2 c, one_smul, Units.val_one, map_one, matrix_map_one_smul_galois] at this
  refine ⟨(apply_mem_smul_valuationSubring_iff (s := τ)).2 (g.2.1 ⟨W, w⟩), .trans ?_ ((e ⟨W, w⟩).trans (congrArg _ (ev_smul_apply_of_fixes_c a (s := τ) θ.commutes (g.2.1 ⟨W, w⟩)).symm))⟩
  exact ((congrFun (congrFun this 0) 1).symm.trans (cr_congr_germ (ψ := 1) (c := fun g => l (A.π (τ⁻¹ * g * τ))) (gm_of_rc_of_forall_mem A₁.mp.rc fun g m => ⟨rfl, congrArg l (h g m)⟩))).symm
end
theorem mapDeterminedByHomAction_holds : MapDeterminedByHomAction := by
  rintro p _ X hp Q _ _ _ _ _ _ A ⟨tg, ⟨-, -, nh, -⟩, -⟩ A₁ A₂ θ θ' eJ im im' h z m
  obtain ⟨_, _, -, l, G, li, sp, -, hl, -⟩ := weightsZeroAndOne_holds p X hp Q A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  obtain ⟨-, j, -⟩ := exists_transcendental_logForm_ratio hp nh li sp
  have lw := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have tr : ∀ θ : X.Ω ≃ₐ[Qb p] X.Ω, Transcendental (Qb p) (θ A.t) := fun θ q => A.mp.rc.1 ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 q)
  have ht := A₁.mp.rc.1
  obtain ⟨B, n, -, r⟩ := exists_Rc_change_of_parameter hp ht (tr θ) A₁.mp.rc.2.1
  obtain ⟨B', n', -, r'⟩ := exists_Rc_change_of_parameter hp ht (tr θ') A₁.mp.rc.2.1
  have R := fun i => affine_matrix_cocycle_comp_openSubgroup A₁.mp ⊤ (hl i).1.1
  have k : ∀ i, θ (G i) * θ' (G j) = θ (G j) * θ' (G i) := fun i => sub_eq_zero.1 (by_contra fun o => by
    obtain ⟨a, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ((((eventually_places_over_mem_compl hp (tr θ) ht A.mp.rc.2.1).and (eventually_places_over_mem_compl hp (tr θ') ht A.mp.rc.2.1)).and
      ((eventually_places_over_mem_compl hp (tr θ) ht (r _ _ _ A₁.mp.rc).2.1).and (eventually_places_over_mem_compl hp (tr θ') ht (r' _ _ _ A₁.mp.rc).2.1))).and (((ev_holds₂ p X hp).2 _ ht).2.2 _ o)).exists
    obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ ht).2.1 a).1
    have a := fun i => pullback_form_eq_eval hp im (hl i).1.1 (lw i) (hl i).2 (h1 V v)
    have b := fun i => pullback_form_eq_eval hp im' (hl i).1.1 (lw i) (hl i).2 (h2 V v)
    have c : ∀ i, cr X (θ' A.t) 1 (l i ∘ A₁.π) V = _ := fun i => (cr_congr_germ (gm_of_rc_of_forall_mem A₁.mp.rc fun g m => ⟨rfl, h _ (hl i).1.1 g m⟩)).trans (b i).2
    have e := forms_proportional_two_parameters (l := l i ∘ A₁.π) (l' := l j ∘ A₁.π) hp (r _ _ _ (R i)) (r _ _ _ (R j)) (r' _ _ _ (R i)) (r' _ _ _ (R j)) (fun _ m => fixes_image_parameter_of_mem im m.1) (fun _ m => fixes_image_parameter_of_mem im' (eJ ▸ m.1)) n n' V (h3 V v) (h4 V v)
    rw [(a i).2, (a j).2, c, c] at e
    refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h5 V v)).2 ?_
    rw [place_ev_sub v.1 (mul_mem (a i).1 (b j).1) (mul_mem (a j).1 (b i).1), place_ev_mul v.1 (a i).1 (b j).1, place_ev_mul v.1 (a j).1 (b i).1, sub_eq_zero]
    exact (algebraMap (Qb p) ℂ_[p]).injective (by simpa only [map_mul, coe_Qb_eq_algebraMap] using e))
  refine θ'.symm_apply_eq.1 (m ((θ.trans θ'.symm).restrictScalars ℚ_[p]) ⟨mem_geometric_of_fixes_logForm_ratios hp tg nh (mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ (θ.trans θ'.symm).commutes a) (li.ne_zero j) fun H q => θ'.injective ?_, trivial⟩)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp H).1 q)
  change θ' (θ'.symm (θ _) * _) = θ' (θ'.symm (θ _) * _)
  simp only [map_mul, AlgEquiv.apply_symm_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Algebra.smul_def, AlgEquiv.commutes]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, k, mul_left_comm]
end ProPGrothendieck.HyperbolicCurves
