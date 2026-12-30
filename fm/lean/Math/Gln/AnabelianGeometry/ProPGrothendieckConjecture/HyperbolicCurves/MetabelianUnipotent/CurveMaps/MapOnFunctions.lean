import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.ExtensionOfConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y₀ Y : ClosedProPSurfaceGroup p}
theorem exists_finite_dense_closure (Y : ClosedProPSurfaceGroup p) : ∃ D : Set Y.Q, D.Finite ∧ Dense (Subgroup.closure D : Set Y.Q) :=
  ⟨_, Set.finite_range _, (kz_holds₂ p Y.g Y.Q ℂ_[p] (Sum.elim Y.a Y.b) 0 0 Y.pro Y.sf norm_one.le (norm_natCast_prime_padicComplex.trans_lt (inv_lt_one_of_one_lt₀ p2_p1)) (by simp) (by simp [sy])).1⟩
theorem exists_conjugate_lift_of_Ga {A : Cu X Y.Q} {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Y.Q} (hJ : A.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap A.J A.π .refl k) {s κ} (ga : A.IsCompatibleAutomorphismPair s κ) (u : ProPGrothendieck.Ge M) :
    ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ k v = κ (k u) := by
  obtain ⟨g1, g2⟩ := mk_pi hJ i (s := restrictScalarsAut₂ u) (u := u) fun _ => rfl
  obtain ⟨g3, -, g4⟩ := ga.2 _ g1
  obtain ⟨v, v1, v2⟩ := i _ g3
  exact ⟨v, fun y => (v1 _).symm.trans (congrArg (fun z => s (u.1 z)) (s.symm_apply_apply y)), by rw [v2, g4, g2]⟩
variable (φ : Y₀.Q → MetabelianPolynomialFunctions (Qb p) Y.Q →ₐ[Qb p] Qb p)
def constantExtensionFunctionMap : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] Y₀.Q → ℂ_[p] := .pi fun x => constantExtensionPoint ℂ_[p] (φ x)
theorem constantExtensionFunctionMap_coe (f : MetabelianPolynomialFunctions (Qb p) Y.Q) : constantExtensionFunctionMap φ (fun y => (f.1 y : ℂ_[p])) = fun x => (φ x f : ℂ_[p]) := funext fun x => constantExtensionPoint_algebraMap_comp ℂ_[p] (φ x) f
variable {φ} (mu : ∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) (cφ : ∀ f, Continuous (φ · f))
include mu cφ
theorem Zc_functionMap {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (constantExtensionFunctionMap φ l) := by
  obtain ⟨D, f, d⟩ := exists_finite_dense_closure Y
  exact ⟨continuousOn_const, (continuous_constantExtensionPoint (UniformSpace.Completion.continuous_coe _) cφ (hom_mem_constantExtensionSpan f d z)).continuousOn, rfl, fun x _ y _ =>
    ⟨(mul_one _).symm, (constantExtensionPoint_hom_add f d (mu x y) z).trans (by rw [Pi.one_apply, one_mul]; rfl)⟩⟩
omit mu cφ in
theorem constantExtensionFunctionMap_surjective_on_homs (o : ∀ m : Y₀.Q → Qb p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x)
    (m : Y₀.Q → ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ constantExtensionFunctionMap φ l = m := by
  obtain ⟨n, x, s⟩ := (systemsCocyclesSecondHomology_holds p Y₀ ⊤).1 isOpen_univ
  obtain ⟨e, e1, -, e3⟩ := exists_dual_basis_additive s
  choose l l1 l2 using fun i => o (e i).1 (Po_continuous _) (e1 i)
  refine ⟨∑ i, m (x i) • fun y => ((l i).1 y : ℂ_[p]), Finset.sum_induction _ (NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1) (fun a b u v => by simpa using d1_lin 1 u v) (d1_zero ⊤) fun i _ => by
    simpa using d1_lin (m (x i)) (Zc_of_continuous_additive (Po_continuous _) (l1 i)) (d1_zero ⊤), funext fun y => ?_⟩
  simp only [map_sum, map_smul, constantExtensionFunctionMap_coe, l2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e3 m z y, mul_comm]
variable {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {M M' : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Y₀.Q} {h' : ProPGrothendieck.Ge M' →* Y.Q} (j₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl h)
  (j : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl h')
  (I : ∃ S : Finset X.Ω, ∀ (s : X.Ω ≃ₐ[ℚ_[p]] X.Ω) (κ : MulAut Y₀.Q) (κ' : MulAut Y.Q), (∀ x ∈ S, s x = x) → (∀ u : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
    (∀ u : ProPGrothendieck.Ge M', ∃ v : ProPGrothendieck.Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
include j₀ i₀ j i I
theorem Uq_functionMap_of_injective (inj : ∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) : IsInjectiveLinearOnHoms A₀ A (constantExtensionFunctionMap φ) := by
  obtain ⟨D, f, d⟩ := exists_finite_dense_closure Y
  obtain ⟨S, hS⟩ := I
  obtain ⟨n, x, s⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  obtain ⟨n₀, x₀, s₀⟩ := (systemsCocyclesSecondHomology_holds p Y₀ ⊤).1 isOpen_univ
  obtain ⟨e, -, -, e3⟩ := exists_dual_basis_additive s
  have ue : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ y, constantExtensionFunctionMap φ l y = ∑ k, l (x k) * φ y (e k) := fun l z y => by
    conv_lhs => rw [show l = ∑ k, l (x k) • fun y => ((e k).1 y : ℂ_[p]) from funext fun y => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e3 l z y, mul_comm]]
    simp only [map_sum, map_smul, constantExtensionFunctionMap_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun l z => ⟨Zc_functionMap mu cφ z, fun o => funext fun y => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun τ => ?_, fun a m _ => by rw [map_add, map_smul]⟩,
    S ∪ Set.range fun k : _ × _ => X.c (φ (x₀ k.1) (e k.2)), S.finite_toSet.union (Set.finite_range _), fun σ m μ κ g₀ g l z => ⟨funext fun y => ?_, funext fun y => ?_⟩⟩
  · obtain ⟨w, a, b⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan f d z) τ
    have := inj w (fun u v => by simp [a, (z.2.2.2 u trivial v trivial).2]) fun u => (b _).symm.trans ((congrArg τ (congrFun o u)).trans (map_zero τ))
    exact (congrFun a y).symm.trans (by rw [this]; rfl)
  · obtain ⟨γ, k⟩ := hS σ μ κ (fun y o => mem_Fx_iff_forall_apply_eq.1 m y (.inl o)) (exists_conjugate_lift_of_Ga j₀ i₀ g₀) (exists_conjugate_lift_of_Ga j i g)
    obtain ⟨w, c, k1, k2, k3⟩ := k y
    have := (constantExtensionPoint_hom_add f d k2 z).symm.trans (constantExtensionPoint_hom_add f d k3 z)
    rw [add_comm, add_right_inj, constantExtensionPoint_comp_eq (κ := κ.toMonoidHom) g.1 k1 (hom_mem_constantExtensionSpan f d z)] at this
    exact this.symm
  · have z' := e1_gal (X.res σ) z (ψ' := 1) fun _ _ => (smul_one _).symm
    refine (((systemsCocyclesSecondHomology_holds p Y₀ ⊤).2 _ x₀ s₀).2.2.1 _ _ _ _ (Zc_functionMap mu cφ z') (e1_gal (X.res σ) (Zc_functionMap mu cφ z) (ψ' := 1) fun _ _ => (smul_one _).symm) rfl).2 (funext fun k => ?_) trivial
    simp only [Function.comp, Pi.smul_apply, ue _ z, ue _ z']
    refine .trans (Finset.sum_congr rfl fun r _ => .trans ?_ (map_mul _ _ _).symm) (map_sum (galoisExtendCompletion (X.res σ)) _ _).symm
    exact congrArg _ ((padicAbsGalois_smul_coe _ _).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c σ _).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨(k, r), rfl⟩)))))).symm
theorem Ub2_functionMap : LiftsToCocyclesOverFiniteSet A₀ A (constantExtensionFunctionMap φ) := by
  obtain ⟨D, f, d⟩ := exists_finite_dense_closure Y
  obtain ⟨S, hS⟩ := I
  refine ⟨S, S.finite_toSet, fun l z => ⟨.pi fun x => constantExtensionSeriesPoint (φ x), fun c h => ⟨⟨fun n => ?_, fun a b => constantExtensionSeriesPoint_cocycle f d (mu a b) z h⟩, funext fun a => coeff_constantExtensionSeriesPoint _ _⟩, funext fun a => ?_, fun σ m μ κ g₀ g t => ?_⟩⟩
  · simpa only [LinearMap.pi_apply, coeff_constantExtensionSeriesPoint] using continuous_constantExtensionPoint (UniformSpace.Completion.continuous_coe _) cφ (coeff_formal_cocycle_mem_polynomial_span f d z h n)
  · have o : ex (0 : ℂ_[p]) = 1 := by simp [ex]
    have := constantExtensionSeriesPoint_exp f d (a := φ a) (d1_zero ⊤)
    rw [map_zero, o, show ex ∘ (0 : Y.Q → ℂ_[p]) = 1 from funext fun _ => o] at this
    rw [LinearMap.pi_apply, map_sub, constantExtensionSeriesPoint_exp f d z, this]
    rfl
  obtain ⟨γ, k⟩ := hS σ μ κ (mem_Fx_iff_forall_apply_eq.1 m) (exists_conjugate_lift_of_Ga j₀ i₀ g₀) (exists_conjugate_lift_of_Ga j i g)
  refine ⟨-constantExtensionPoint ℂ_[p] γ l, fun c h => ⟨ex (-constantExtensionPoint ℂ_[p] γ l) * constantExtensionSeriesPoint γ c, funext fun y => ?_⟩⟩
  obtain ⟨w, b, k1, k2, k3⟩ := k y
  have e := (constantExtensionSeriesPoint_cocycle f d k2 z h).symm.trans (constantExtensionSeriesPoint_cocycle f d k3 z h)
  have e1 : constantExtensionSeriesPoint w c = constantExtensionSeriesPoint (φ y) (c ∘ κ) := PowerSeries.ext fun n => by
    rw [coeff_constantExtensionSeriesPoint, coeff_constantExtensionSeriesPoint, constantExtensionPoint_comp_eq (κ := κ.toMonoidHom) g.1 k1 (coeff_formal_cocycle_mem_polynomial_span f d z h n)]
    rfl
  have e2 : constantExtensionPoint ℂ_[p] (φ (μ y)) l = constantExtensionFunctionMap φ l y := t.2 _ (Zc_functionMap mu cφ z) y trivial
  have e3 : ex (-constantExtensionPoint ℂ_[p] γ l) * ex (constantExtensionPoint ℂ_[p] γ l) = 1 := by rw [← expSeries_add₂, neg_add_cancel]; simp [ex]
  rw [e1, e2] at e
  simp only [LinearMap.pi_apply, Pi.add_apply, Pi.smul_apply, Function.comp, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at e ⊢
  linear_combination -ex (-constantExtensionPoint ℂ_[p] γ l) * e - constantExtensionSeriesPoint (φ y) (c ∘ κ) * e3
end ProPGrothendieck.HyperbolicCurves
