import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.DeterminedByHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {D : Finset Q} (d : Dense (Subgroup.closure (D : Set Q) : Set Q))
include d
theorem Zc_hom_eq_of_eq_on_generators {c c' : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c') (h : ∀ x : D, c x = c' x) (u : Q) : c u = c' u := by
  let F : ∀ {c : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → Q →* Multiplicative ℂ_[p] := fun {c} z => .mk' (fun x => .ofAdd (c x)) fun x y => by simp [(z.2.2.2 x trivial y trivial).2]
  exact congrFun ((continuousOn_univ.1 z.2.1).ext_on d (continuousOn_univ.1 z'.2.1) (MonoidHom.eqOn_closure (f := F z) (g := F z') fun x m => h ⟨x, m⟩)) u
variable [IsTopologicalGroup Q]
theorem exists_additive_polynomial_interpolation : ∃ e : D → MetabelianPolynomialFunctions (Qb p) Q, (∀ i, Ad' (e i)) ∧ ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → ∀ u, m u = ∑ i : D, ((e i).1 u : ℂ_[p]) * m i := by
  classical
  let W : Submodule (Qb p) (MetabelianPolynomialFunctions (Qb p) Q) := ⟨⟨⟨{l | Ad' l}, fun {a b} u v x y => by simp [u x y, v x y, add_add_add_comm]⟩, fun x y => by simp⟩, fun c a u x y => by simp [u x y, mul_add]⟩
  let ev : W →ₗ[Qb p] D → Qb p := LinearMap.funLeft _ _ (↑) ∘ₗ (MetabelianPolynomialFunctions (Qb p) Q).val.toLinearMap ∘ₗ W.subtype
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun a b o => Subtype.ext (Subtype.ext (funext fun u => (algebraMap (Qb p) ℂ_[p]).injective
    (Zc_hom_eq_of_eq_on_generators d (Zc_of_continuous_additive (Po_continuous _) a.2) (Zc_of_continuous_additive (Po_continuous _) b.2) (fun x => congrArg _ (congrFun o x)) u))))
  refine ⟨fun i => g (Pi.single i 1), fun i => (g _).2, fun m z u => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun τ => ?_)⟩
  obtain ⟨w, a, -⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan D.finite_toSet d z) τ
  have k := LinearMap.congr_fun hg ⟨w, fun u v => by simp [a, (z.2.2.2 u trivial v trivial).2]⟩
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at k
  have := congrArg (fun l : W => l.1.1 u) k
  rw [map_sub, map_sum, sub_eq_zero]
  refine (congrFun a u).symm.trans (this.symm.trans ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ∀ (s : Qb p) (t : ℂ_[p]), (s : ℂ_[p]) * t = s • t from fun s t => (Algebra.smul_def s t).symm, map_smul, smul_eq_mul, mul_comm,
    show (fun j => if i = j then (1 : Qb p) else 0) = Pi.single i 1 from funext fun j => by simp [Pi.single_apply, eq_comm]]
  exact congrArg (· * _) (congrFun a i)
omit [IsTopologicalGroup Q]
variable {φ : P → MetabelianPolynomialFunctions (Qb p) Q →ₐ[Qb p] Qb p} (mu : ∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) (cφ : ∀ f, Continuous (φ · f))
include mu cφ
theorem Zc_uzU {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (inducedFunctionMap φ l) :=
  ⟨continuousOn_const, (continuous_constantExtensionPoint (UniformSpace.Completion.continuous_coe _) cφ (hom_mem_constantExtensionSpan D.finite_toSet d z)).continuousOn, rfl, fun x _ y _ =>
    ⟨(mul_one _).symm, (constantExtensionPoint_hom_add D.finite_toSet d (mu x y) z).trans (by rw [Pi.one_apply, one_mul]; rfl)⟩⟩
variable {A₀ : Cu X P} {A : Cu X Q} {M M' : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* P} {h' : ProPGrothendieck.Ge M' →* Q} (j₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl h)
  (j : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl h')
  (I : ∃ S : Finset X.Ω, ∀ (s : X.Ω ≃ₐ[ℚ_[p]] X.Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
    (∀ u : ProPGrothendieck.Ge M', ∃ v : ProPGrothendieck.Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
include j₀ i₀ j i I
theorem Ub2_uzU : LiftsToCocyclesOverFiniteSet A₀ A (inducedFunctionMap φ) := by
  have f := D.finite_toSet
  obtain ⟨S, hS⟩ := I
  refine ⟨S, S.finite_toSet, fun l z => ⟨.pi fun x => constantExtensionSeriesPoint (φ x), fun c h => ⟨⟨fun n => ?_, fun a b => constantExtensionSeriesPoint_cocycle f d (mu a b) z h⟩, funext fun a => coeff_constantExtensionSeriesPoint _ _⟩, funext fun a => ?_, fun σ m μ κ g₀ g t => ?_⟩⟩
  · simpa only [LinearMap.pi_apply, coeff_constantExtensionSeriesPoint] using continuous_constantExtensionPoint (UniformSpace.Completion.continuous_coe _) cφ (coeff_formal_cocycle_mem_polynomial_span f d z h n)
  · have o : ex (0 : ℂ_[p]) = 1 := by simp [ex]
    have := constantExtensionSeriesPoint_exp f d (a := φ a) (d1_zero ⊤)
    rw [map_zero, o, show ex ∘ (0 : Q → ℂ_[p]) = 1 from funext fun _ => o] at this
    rw [LinearMap.pi_apply, map_sub, constantExtensionSeriesPoint_exp f d z, this]
    rfl
  obtain ⟨γ, k⟩ := hS σ μ κ (mem_Fx_iff_forall_apply_eq.1 m) (exists_intertwining_of_ga j₀ i₀ g₀) (exists_intertwining_of_ga j i g)
  refine ⟨-constantExtensionPoint ℂ_[p] γ l, fun c h => ⟨ex (-constantExtensionPoint ℂ_[p] γ l) * constantExtensionSeriesPoint γ c, funext fun y => ?_⟩⟩
  obtain ⟨w, b, k1, k2, k3⟩ := k y
  have e := (constantExtensionSeriesPoint_cocycle f d k2 z h).symm.trans (constantExtensionSeriesPoint_cocycle f d k3 z h)
  have e1 : constantExtensionSeriesPoint w c = constantExtensionSeriesPoint (φ y) (c ∘ κ) := PowerSeries.ext fun n => by
    rw [coeff_constantExtensionSeriesPoint, coeff_constantExtensionSeriesPoint, constantExtensionPoint_comp_eq (κ := κ.toMonoidHom) g.1 k1 (coeff_formal_cocycle_mem_polynomial_span f d z h n)]
    rfl
  have e2 : constantExtensionPoint ℂ_[p] (φ (μ y)) l = inducedFunctionMap φ l y := t.2 _ (Zc_uzU d mu cφ z) y trivial
  have e3 : ex (-constantExtensionPoint ℂ_[p] γ l) * ex (constantExtensionPoint ℂ_[p] γ l) = 1 := by rw [← expSeries_add₂, neg_add_cancel]; simp [ex]
  rw [e1, e2] at e
  simp only [LinearMap.pi_apply, Pi.add_apply, Pi.smul_apply, Function.comp, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at e ⊢
  linear_combination -ex (-constantExtensionPoint ℂ_[p] γ l) * e - constantExtensionSeriesPoint (φ y) (c ∘ κ) * e3
variable [IsTopologicalGroup Q]
theorem Uq_uzU_of_dense_of_injective {D₀ : Finset P} (d₀ : Dense (Subgroup.closure (D₀ : Set P) : Set P)) (inj : ∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) : IsInjectiveLinearOnHoms A₀ A (inducedFunctionMap φ) := by
  have f := D.finite_toSet
  obtain ⟨S, hS⟩ := I
  obtain ⟨e, -, e3⟩ := exists_additive_polynomial_interpolation (p := p) d
  have ue : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ y, inducedFunctionMap φ l y = ∑ k : D, l k * φ y (e k) := fun l z y => by
    conv_lhs => rw [show l = ∑ k : D, l k • fun y => ((e k).1 y : ℂ_[p]) from funext fun y => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e3 l z y, mul_comm]]
    simp only [map_sum, map_smul, inducedFunctionMap_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun l z => ⟨Zc_uzU d mu cφ z, fun o => funext fun y => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun τ => ?_, fun a m _ => by rw [map_add, map_smul]⟩,
    S ∪ Set.range fun k : D₀ × D => X.c (φ k.1 (e k.2)), S.finite_toSet.union (Set.finite_range _), fun σ m μ κ g₀ g l z => ⟨funext fun y => ?_, funext fun y => ?_⟩⟩
  · obtain ⟨w, a, b⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan f d z) τ
    have := inj w (fun u v => by simp [a, (z.2.2.2 u trivial v trivial).2]) fun u => (b _).symm.trans ((congrArg τ (congrFun o u)).trans (map_zero τ))
    exact (congrFun a y).symm.trans (by rw [this]; rfl)
  · obtain ⟨γ, k⟩ := hS σ μ κ (fun y o => mem_Fx_iff_forall_apply_eq.1 m y (.inl o)) (exists_intertwining_of_ga j₀ i₀ g₀) (exists_intertwining_of_ga j i g)
    obtain ⟨w, c, k1, k2, k3⟩ := k y
    have := (constantExtensionPoint_hom_add f d k2 z).symm.trans (constantExtensionPoint_hom_add f d k3 z)
    rw [add_comm, add_right_inj, constantExtensionPoint_comp_eq (κ := κ.toMonoidHom) g.1 k1 (hom_mem_constantExtensionSpan f d z)] at this
    exact this.symm
  · have z' := e1_gal (X.res σ) z (ψ' := 1) fun _ _ => (smul_one _).symm
    refine Zc_hom_eq_of_eq_on_generators d₀ (Zc_uzU d mu cφ z') (e1_gal (X.res σ) (Zc_uzU d mu cφ z) (ψ' := 1) fun _ _ => (smul_one _).symm) (fun k => ?_) y
    simp only [Pi.smul_apply, ue _ z, ue _ z']
    refine .trans (Finset.sum_congr rfl fun r _ => .trans ?_ (map_mul _ _ _).symm) (map_sum (galoisExtendCompletion (X.res σ)) _ _).symm
    exact congrArg _ ((padicAbsGalois_smul_coe _ _).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c σ _).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨(k, r), rfl⟩)))))).symm
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] {M M' : IntermediateField (Qb p) X.Ω} {C C'} {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge M' →* Q}
theorem exists_finset_dense_closure_of_Gh [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (G : IsProPCurveGroup p C k) : ∃ D : Finset P, Dense (Subgroup.closure (D : Set P) : Set P) := by
  obtain ⟨-, ⟨D, hD⟩, -⟩ := curveProP_openSubgroups_holds p P _ _ M C k G.1 (qt_of_gh G)
  exact ⟨D, fun x => hD.ge trivial⟩
theorem continuous_induced_group_map (G : IsProPCurveGroup p C k) (G' : IsProPCurveGroup p C' k') {f : M' →ₐ[Qb p] M} {θ : X.Ω ≃ₐ[Qb p] X.Ω} {ψ : P →* Q} (e : ∀ z : M', θ z = f z)
    (r : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v') : Continuous ψ := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨Γ, c, h⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := M) (M' := M') (θ.restrictScalars ℚ_[p]) fun x m => (show θ x = _ from e ⟨x, m⟩) ▸ (f _).2
  obtain ⟨w, a, b⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (k'.comp Γ) (G'.2.1.comp c) fun n o => (r n _ (h n)).symm.trans ((congrArg ψ (G.2.2.2.ge o)).trans (map_one ψ))
  obtain rfl : ψ = w := MonoidHom.ext (G.2.2.1.forall.2 fun v => (r v _ (h v)).trans (b v).symm)
  exact a
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem UX_of_TY5_X5_UQ5 (ty : CurveTypeReduction) (x5 : X5) (uq : MapDeterminedByHomAction) : AnySourceSurjectionGeometric := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' C C' h h' φ R hp G G' T mu cφ ij hR I
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨_, _, t₀, B₀, π₀, m₀, i₀⟩ := existsUnramifiedContinuousMap_holds p X hp M C P h G
  obtain ⟨_, _, t₁, B₁, π₁, m₁, i⟩ := existsUnramifiedContinuousMap_holds p X hp M' C' Q h' G'
  let A₀ : Cu X P := ⟨t₀, B₀, _, π₀, m₀⟩
  let A : Cu X Q := ⟨t₁, B₁, _, π₁, m₁⟩
  have tg₀ : A₀.IsProPGroupOfCurve₂ := ⟨M, C, h, G, rfl, i₀⟩
  obtain ⟨ok, ai⟩ := ty p X hp Q A M' C' h' G' rfl i T
  obtain ⟨D₀, d₀⟩ := exists_finset_dense_closure_of_Gh (X := X) G
  obtain ⟨D, d⟩ := exists_finset_dense_closure_of_Gh (X := X) G'
  obtain ⟨ψ, A₁, θ, j₁, p₁, im, z⟩ := x5 p X hp Q A ok P A₀ tg₀ _ (Uq_uzU_of_dense_of_injective d mu cφ (A₀ := A₀) (A := A) rfl i₀ rfl i I d₀ ij) (Ub2_uzU d mu cφ rfl i₀ rfl i I) (ai P A₀ tg₀)
  obtain ⟨f, c, s⟩ := (th_geo (k' := h') i₀ ψ θ).1 fun σ m => by
    obtain ⟨σ', m', c, d⟩ := im σ (j₁.ge m)
    obtain ⟨v, c', d'⟩ := i σ' m'
    exact ⟨v, fun y => (c y).trans (congrArg θ (c' y)), d'.trans (d.trans (congrFun p₁ σ))⟩
  have w : ∀ l, Ad' l → ∀ x, φ x l = l.1 (ψ x) := fun l a y => (algebraMap (Qb p) ℂ_[p]).injective ((congrFun (inducedFunctionMap_coe φ l) y).symm.trans (congrFun (z _ (Zc_of_continuous_additive (Po_continuous l) a)) y))
  refine (hR _).2 ⟨f, ⟨θ, ψ, c, s, w⟩, fun f' ⟨θ', ψ', c', s', w'⟩ => AlgHom.ext fun y => Subtype.ext ((c' y).symm.trans (.trans ?_ (c y)))⟩
  obtain ⟨J, a, -, mq⟩ := (co_holds p X hp _ _ _ _ _ m₀ ⊤).1
  obtain rfl : J = X.PointwiseFixingSubgroup M := Subgroup.ext fun s => (a s).trans (and_iff_left trivial)
  obtain ⟨e, e1, e3⟩ := exists_additive_polynomial_interpolation (p := p) d
  refine uq p X hp Q A ok ⟨t₀, B₀, _, _, mq _ ψ' (continuous_induced_group_map (X := X) G G' c' s').continuousOn fun a _ b _ => map_mul ψ' a b⟩ A₁ θ' θ j₁.symm (fun σ m => ?_) im (fun l z σ _ => ?_) y fun s o => mem_Fx_iff_forall_apply_eq.1 o.1 _ y.2
  · obtain ⟨v, a, b⟩ := (th_geo (k' := h') i₀ ψ' θ').2 ⟨f', c', s'⟩ σ m
    exact ⟨_, (mem_J_and_proj_eq (A := A) rfl i v).1, a, (mem_J_and_proj_eq (A := A) rfl i v).2.trans b⟩
  · rw [p₁]
    show l (ψ' (π₀ σ)) = l (ψ (π₀ σ))
    rw [e3 l z, e3 l z (ψ _)]
    simp only [← w _ (e1 _), ← w' _ (e1 _)]
end ProPGrothendieck.HyperbolicCurves
