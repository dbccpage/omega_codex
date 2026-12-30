import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.MapOnFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine
theorem sum_corner_eq_zero_of_relation {G k : Type} [Group G] [CommRing k] {L M F : G → k} (a : ∀ x y, L (x * y) = L x + L y) (b : ∀ x y, M (x * y) = M x + M y) (c : ∀ x y, F (x * y) = F x + F y + L x * M y)
    {g : ℕ} {u v : Fin g → G} (h : ProPGrothendieck.rel u v = 1) : ∑ i, (L (u i) * M (v i) - L (v i) * M (u i)) = 0 := by
  let T : G →* njH k := .mk' (fun x => ⟨1, L x, M x, F x⟩) fun x y => by ext <;> simp [pairingGroup_mul_def, a, b, c]
  have h1 := prod_ofFn_mul_pairingCentralElement (fun _ => 1) fun i => L (u i) * M (v i) - L (v i) * M (u i)
  have h2 := map_surface_relator₃ T u v
  rw [h, map_one, ProPGrothendieck.rel, show (List.ofFn _).prod = _ from Eq.trans (by congr 2; ext i <;> simp [T, pairingGroup_mul_def, pairingGroup_inv_def, pairingCentralElement, pairingGroup_one_def]; ring) h1, List.ofFn_const, List.prod_replicate, one_pow, one_mul] at h2
  exact (congrArg njH.e h2).symm
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_surface_generators_index_prime_pow [T2Space Q] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p ∅ k) (m : Fin 6 → Q → Qb p) (li : LinearIndependent (Qb p) m)
    (c : ∀ i, Continuous (m i)) (d : ∀ i x y, m i (x * y) = m i x + m i y) : ∃ (g : ℕ) (a b : Fin g → Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b := by
  have := G.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := ∅) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M ∅ G.1
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS V).1 hV
  obtain ⟨g, a, b, x, h⟩ := exists_presentation_of_curveSurfaceGroup_empty (π := k.comp ψ.toMonoidHom) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← G.2.2.2]; rfl⟩
  have hg : 3 ≤ g := by
    have := (Fintype.linearIndependent_iff (v := fun i => m i ∘ Sum.elim a b).2 fun t e => Fintype.linearIndependent_iff.1 li t (additive_eq_zero_of_surface_generators hP h
      (by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (c i).const_smul (t i)) (fun x y => by simp [d, mul_add, Finset.sum_add_distrib])
      (funext fun j => by simpa using congrFun e j))).fintype_card_le_finrank
    simp at this
    omega
  exact ⟨g, a, b, exists_index_openSubgroup_eq_pow_of_proP Fact.out hP, isProPSurfaceGroup_of_presentation_no_punctures (by omega) h⟩
theorem exists_linear_retraction_padicComplex : ∃ τ : ℂ_[p] →ₗ[Qb p] Qb p, ∀ a : Qb p, τ a = a := by
  obtain ⟨τ, h⟩ := (Algebra.linearMap (Qb p) ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap (Qb p) ℂ_[p]).injective)
  exact ⟨τ, LinearMap.congr_fun h⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q} (fr : Fr p ⊤ x)
include fr
theorem dense_closure_range_generators₂ : Dense (Subgroup.closure (Set.range x) : Set Q) := fun a =>
  closed_induction_on_generators₂ fr (· ∈ (Subgroup.closure (Set.range x)).topologicalClosure) ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val) (one_mem _)
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)) (fun _ _ _ _ => mul_mem) (fun _ _ => inv_mem) a trivial
theorem card_le_of_linearIndependent_homs {r : ℕ} (m : Fin r → Q → Qb p) (li : LinearIndependent (Qb p) m) (c : ∀ i, Continuous (m i)) (d : ∀ i x y, m i (x * y) = m i x + m i y) : r ≤ n := by
  have := (Fintype.linearIndependent_iff (v := fun i => m i ∘ x).2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun u => (algebraMap (Qb p) ℂ_[p]).injective <| by
    have := cocycle_ext_on_generators₂ fr (Zc_of_continuous_additive (m := ∑ i, t i • m i) (by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (c i).const_smul (t i)) fun x y => by simp [d, mul_add, Finset.sum_add_distrib])
      (d1_zero ⊤) (fun j => by rw [show (∑ i, t i • m i) (x j) = 0 by simpa using congrFun e j]; rfl) u trivial
    exact this.trans (map_zero _).symm)).fintype_card_le_finrank
  simpa using this
theorem exists_dual_basis_homs : ∃ l : Fin n → MetabelianPolynomialFunctions (Qb p) Q, (∀ i, Ad' (l i)) ∧ (∀ i j, (l i).1 (x j) = if i = j then 1 else 0) ∧
    ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → ∀ u, m u = ∑ i, ((l i).1 u : ℂ_[p]) * m (x i) := by
  obtain ⟨τ, hτ⟩ := exists_linear_retraction_padicComplex (p := p)
  have : ∀ i, ∃ l : MetabelianPolynomialFunctions (Qb p) Q, Ad' l ∧ ∀ j, l.1 (x j) = if i = j then 1 else 0 := fun i => by
    obtain ⟨ψ, c, z, -, a, b⟩ := exists_character_cocycle_comp_generators_eq fr 1 (fun j => ((if i = j then 1 else 0 : Qb p) : ℂ_[p])) (by simp)
    obtain rfl : ψ = 1 := funext fun u => (cocycle_eq_on_of_eq_on_generators fr (e1_z0 z) (d1_zero ⊤) (fun j => ⟨congrFun a j, rfl⟩) u trivial).1
    obtain ⟨w, e, -⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan (Set.finite_range x) (dense_closure_range_generators₂ fr) z) τ
    exact ⟨w, fun u v => by simp [e, (z.2.2.2 u trivial v trivial).2], fun j => (congrFun e _).trans ((congrArg τ (congrFun b j)).trans (hτ _))⟩
  choose l a b using this
  refine ⟨l, a, b, fun m z u => (cocycle_ext_on_generators₂ fr z (e1_sum (d1_zero ⊤) (fun i => Zc_of_continuous_additive (Po_continuous (l i)) (a i)) (m ∘ x)) (fun j => ?_) u trivial).trans (by simp [mul_comm])⟩
  simp [b, PadicComplex.coe_eq, apply_ite]
theorem exists_polynomial_corner {l m : MetabelianPolynomialFunctions (Qb p) Q} (a : Ad' l) (b : Ad' m) : ∃ f : MetabelianPolynomialFunctions (Qb p) Q, ∀ x y, f.1 (x * y) = f.1 x + f.1 y + l.1 x * m.1 y := by
  obtain ⟨τ, hτ⟩ := exists_linear_retraction_padicComplex (p := p)
  have zl := Zc_of_continuous_additive (Po_continuous l) a
  have zm := Zc_of_continuous_additive (Po_continuous m) b
  obtain ⟨e, -, -, c, h⟩ := exists_he_of_zc_of_zc_inv fr (ψ := 1) (by simp) zm (inv_one (G := Q → ℂ_[p]) ▸ zl)
  replace c := continuousOn_univ.1 c
  have k : ∀ {l}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l ∈ ujF p Q := fun z => mem_of_coboundary_mem_of_continuous (Set.finite_range x) (dense_closure_range_generators₂ fr) (continuousOn_univ.1 z.2.1) ⟨⊥, Submodule.fg_bot, fun _ => by simp [(z.2.2.2 _ trivial _ trivial).2]⟩
  obtain ⟨V, v1, v2⟩ := mem_of_coboundary_mem_of_continuous (Set.finite_range x) (dense_closure_range_generators₂ fr) c (by
    convert (ujF p (Q × Q)).mul_mem (x := (fun u => (l.1 u : ℂ_[p])) ∘ Prod.fst) (y := (fun u => (m.1 u : ℂ_[p])) ∘ Prod.snd) ((k zl).imp fun _ o => ⟨o.1, fun _ => o.2 _⟩) ((k zm).imp fun _ o => ⟨o.1, fun _ => o.2 _⟩) using 1
    exact funext fun z => by simp [h _ trivial _ trivial, add_assoc])
  have := Module.Finite.iff_fg.2 v1
  have q : ∀ x y, τ (e (x * y)) = τ (e x) + τ (e y) + l.1 x * m.1 y := fun x y => by
    rw [h x trivial y trivial, map_add, map_add, ← hτ (_ * _)]
    simp [PadicComplex.coe_eq]
  have z : ∀ {l : MetabelianPolynomialFunctions (Qb p) Q}, Ad' l → ∀ u ∈ commutator Q, l.1 u = 0 := fun {l} a u o => Abelianization.commutator_subset_ker (MonoidHom.mk' (fun x => Multiplicative.ofAdd (l.1 x)) a) o
  refine ⟨⟨τ ∘ e, Algebra.subset_adjoin ⟨((τ.restrictScalars ℚ_[p]) ∘ₗ V.subtype).continuous_of_finiteDimensional.comp (c.subtype_mk v2), ⟨3, fun L o => ?_⟩, fun u o y => ?_⟩⟩, q⟩
  · obtain ⟨r, s, t, rfl⟩ := List.length_eq_three.1 o
    funext y
    simp only [List.foldr, Function.comp, q, b _ _, Pi.zero_apply]
    ring
  · rw [← Subgroup.map_subtype_commutator] at o
    obtain ⟨v, o, rfl⟩ := o
    have : τ (e v) = 0 := Abelianization.commutator_subset_ker (MonoidHom.mk' (fun x : commutator Q => Multiplicative.ofAdd (τ (e x))) fun x y => by simp [q, z b _ y.2]) o
    simp [q, this, z b _ v.2]
theorem not_closed_surface_group {Y : ClosedProPSurfaceGroup p} {φ : Y.Q → MetabelianPolynomialFunctions (Qb p) Q →ₐ[Qb p] Qb p} (mu : ∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y)))
    (o : ∀ m : Y.Q → Qb p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x) : False := by
  obtain ⟨y, s⟩ := exists_Sy_top Y
  obtain ⟨e, e1, e2, -⟩ := exists_dual_basis_additive s
  obtain ⟨-, z, hz, s1, s2, -⟩ := s
  let i : Fin Y.g := ⟨0, by omega⟩
  obtain ⟨l, l1, l2⟩ := o _ (Po_continuous _) (e1 (.inl i))
  obtain ⟨m, m1, m2⟩ := o _ (Po_continuous _) (e1 (.inr i))
  obtain ⟨f, h⟩ := exists_polynomial_corner fr l1 m1
  have := sum_corner_eq_zero_of_relation (L := fun u : (⊤ : Subgroup Y.Q) => (e (.inl i)).1 u) (M := fun u => (e (.inr i)).1 u) (F := fun u => φ u f) (fun _ _ => e1 _ _ _) (fun _ _ => e1 _ _ _) (fun u v => by
    simpa [Fin.sum_univ_three, l2, m2] using mu u v f 3 ![f, 1, l] ![1, f, m] fun a b => by simp [Fin.sum_univ_three, h]) s2
  simp [← hz, e2] at this
end
open PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
theorem exists_intertwining_of_ga {A : Cu X Q} {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Q} (hJ : A.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap A.J A.π .refl k) {s κ} (ga : A.IsCompatibleAutomorphismPair s κ) (u : ProPGrothendieck.Ge M) :
    ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ k v = κ (k u) := by
  obtain ⟨g1, g2⟩ := mk_pi hJ i (s := restrictScalarsAut₂ u) (u := u) fun _ => rfl
  obtain ⟨g3, -, g4⟩ := ga.2 _ g1
  obtain ⟨v, v1, v2⟩ := i _ g3
  exact ⟨v, fun y => (v1 _).symm.trans (congrArg (fun z => s (u.1 z)) (s.symm_apply_apply y)), by rw [v2, g4, g2]⟩
variable (φ : P → MetabelianPolynomialFunctions (Qb p) Q →ₐ[Qb p] Qb p)
def inducedFunctionMap : (Q → ℂ_[p]) →ₗ[ℂ_[p]] P → ℂ_[p] := .pi fun x => constantExtensionPoint ℂ_[p] (φ x)
omit [Group P] [TopologicalSpace P] in
theorem inducedFunctionMap_coe (f : MetabelianPolynomialFunctions (Qb p) Q) : inducedFunctionMap φ (fun y => (f.1 y : ℂ_[p])) = fun x => (φ x f : ℂ_[p]) := funext fun x => constantExtensionPoint_algebraMap_comp ℂ_[p] (φ x) f
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q} (fr : Fr p ⊤ x) {φ} (mu : ∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) (cφ : ∀ f, Continuous (φ · f))
include fr mu cφ
theorem cocycle_inducedFunctionMap {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (inducedFunctionMap φ l) := by
  have f := Set.finite_range x
  have d := dense_closure_range_generators₂ fr
  exact ⟨continuousOn_const, (continuous_constantExtensionPoint (UniformSpace.Completion.continuous_coe _) cφ (hom_mem_constantExtensionSpan f d z)).continuousOn, rfl, fun x _ y _ =>
    ⟨(mul_one _).symm, (constantExtensionPoint_hom_add f d (mu x y) z).trans (by rw [Pi.one_apply, one_mul]; rfl)⟩⟩
variable {A₀ : Cu X P} {A : Cu X Q} {M M' : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* P} {h' : ProPGrothendieck.Ge M' →* Q} (j₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl h)
  (j : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl h')
  (I : ∃ S : Finset X.Ω, ∀ (s : X.Ω ≃ₐ[ℚ_[p]] X.Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
    (∀ u : ProPGrothendieck.Ge M', ∃ v : ProPGrothendieck.Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
include j₀ i₀ j i I
theorem uq_inducedFunctionMap [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {n₀ : ℕ} {x₀ : Fin n₀ → P} (s₀ : Fr p ⊤ x₀) (inj : ∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) : IsInjectiveLinearOnHoms A₀ A (inducedFunctionMap φ) := by
  have f := Set.finite_range x
  have d := dense_closure_range_generators₂ fr
  obtain ⟨S, hS⟩ := I
  obtain ⟨e, -, -, e3⟩ := exists_dual_basis_homs fr
  have ue : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ y, inducedFunctionMap φ l y = ∑ k, l (x k) * φ y (e k) := fun l z y => by
    conv_lhs => rw [show l = ∑ k, l (x k) • fun y => ((e k).1 y : ℂ_[p]) from funext fun y => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e3 l z y, mul_comm]]
    simp only [map_sum, map_smul, inducedFunctionMap_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun l z => ⟨cocycle_inducedFunctionMap fr mu cφ z, fun o => funext fun y => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun τ => ?_, fun a m _ => by rw [map_add, map_smul]⟩,
    S ∪ Set.range fun k : _ × _ => X.c (φ (x₀ k.1) (e k.2)), S.finite_toSet.union (Set.finite_range _), fun σ m μ κ g₀ g l z => ⟨funext fun y => ?_, funext fun y => ?_⟩⟩
  · obtain ⟨w, a, b⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan f d z) τ
    have := inj w (fun u v => by simp [a, (z.2.2.2 u trivial v trivial).2]) fun u => (b _).symm.trans ((congrArg τ (congrFun o u)).trans (map_zero τ))
    exact (congrFun a y).symm.trans (by rw [this]; rfl)
  · obtain ⟨γ, k⟩ := hS σ μ κ (fun y o => mem_Fx_iff_forall_apply_eq.1 m y (.inl o)) (exists_intertwining_of_ga j₀ i₀ g₀) (exists_intertwining_of_ga j i g)
    obtain ⟨w, c, k1, k2, k3⟩ := k y
    have := (constantExtensionPoint_hom_add f d k2 z).symm.trans (constantExtensionPoint_hom_add f d k3 z)
    rw [add_comm, add_right_inj, constantExtensionPoint_comp_eq (κ := κ.toMonoidHom) g.1 k1 (hom_mem_constantExtensionSpan f d z)] at this
    exact this.symm
  · have z' := e1_gal (X.res σ) z (ψ' := 1) fun _ _ => (smul_one _).symm
    refine cocycle_ext_on_generators₂ s₀ (cocycle_inducedFunctionMap fr mu cφ z') (e1_gal (X.res σ) (cocycle_inducedFunctionMap fr mu cφ z) (ψ' := 1) fun _ _ => (smul_one _).symm) (fun k => ?_) y trivial
    simp only [Pi.smul_apply, ue _ z, ue _ z']
    refine .trans (Finset.sum_congr rfl fun r _ => .trans ?_ (map_mul _ _ _).symm) (map_sum (galoisExtendCompletion (X.res σ)) _ _).symm
    exact congrArg _ ((padicAbsGalois_smul_coe _ _).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c σ _).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨(k, r), rfl⟩)))))).symm
theorem ub2_inducedFunctionMap : LiftsToCocyclesOverFiniteSet A₀ A (inducedFunctionMap φ) := by
  have f := Set.finite_range x
  have d := dense_closure_range_generators₂ fr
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
  have e2 : constantExtensionPoint ℂ_[p] (φ (μ y)) l = inducedFunctionMap φ l y := t.2 _ (cocycle_inducedFunctionMap fr mu cφ z) y trivial
  have e3 : ex (-constantExtensionPoint ℂ_[p] γ l) * ex (constantExtensionPoint ℂ_[p] γ l) = 1 := by rw [← expSeries_add₂, neg_add_cancel]; simp [ex]
  rw [e1, e2] at e
  simp only [LinearMap.pi_apply, Pi.add_apply, Pi.smul_apply, Function.comp, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at e ⊢
  linear_combination -ex (-constantExtensionPoint ℂ_[p] γ l) * e - constantExtensionSeriesPoint (φ y) (c ∘ κ) * e3
end ProPGrothendieck.HyperbolicCurves
