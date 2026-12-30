import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O : OpenSubgroup X.F} {S : Submodule ℚ_[p] (X.F → ℚ_[p])}
theorem exists_basis_isOpenSubgroupRepresentation (s : IsStableFunctionSpace₂ O S) : ∃ (m : ℕ) (B : Basis (Fin m) ℚ_[p] S) (ρ : X.E → Matrix (Fin m) (Fin m) ℚ_[p]), IsOpenSubgroupRepresentation ρ ∧ ∀ᶠ e in 𝓝 1, ∀ i y, (B i).1 (KernelConj X.M e y) = ∑ k, ρ e i k * (B k).1 y := by
  obtain ⟨_, s1, s2⟩ := s
  obtain ⟨T, t1, t2, t3⟩ := mem_nhds_iff.1 s2
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one t2 t3
  have m : ∀ e ∈ U.toOpenSubgroup, ∀ f : S, f.1 ∘ KernelConj X.M e ∈ S := fun e o f => t1 (hU o) _ f.2
  obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  replace hr : ∀ f : S, r f = f := LinearMap.congr_fun hr
  let B := finBasis ℚ_[p] S
  let ρ : X.E → Matrix _ _ ℚ_[p] := fun e => of fun i k => B.repr (r ((B i).1 ∘ KernelConj X.M e)) k
  have a : ∀ e ∈ U.toOpenSubgroup, ∀ i y, (B i).1 (KernelConj X.M e y) = ∑ k, ρ e i k * (B k).1 y := fun e o i y => by
    have := congrFun (congrArg Subtype.val ((B.sum_repr _).trans (hr ⟨_, m e o (B i)⟩))) y
    simpa [ρ, -Basis.sum_repr] using this.symm
  have u : ∀ e (A : Matrix _ _ ℚ_[p]), (∀ i y, (B i).1 (KernelConj X.M e y) = ∑ k, A i k * (B k).1 y) → ρ e = A := fun e A h => Matrix.ext fun i k => by
    change B.repr (r _) k = _
    rw [show (B i).1 ∘ KernelConj X.M e = (∑ k, A i k • B k : S) from funext fun y => by simpa using h i y, hr, B.repr_sum_self]
  refine ⟨_, B, ρ, ⟨U.toOpenSubgroup, continuousOn_iff_continuous_domRestrict.2 (continuous_matrix fun i k => ?_), u _ _ fun i y => by simp [one_apply], fun x o z q => u _ _ fun i y => ?_⟩,
    mem_of_superset (U.isOpen.mem_nhds U.one_mem') a⟩
  · refine ((B.coord k).continuous_of_finiteDimensional.comp (Continuous.subtype_mk (f := fun e : U.toOpenSubgroup => (B i).1 ∘ KernelConj X.M e) (continuous_pi fun y =>
      (s1 _ (B i).2).1.comp (continuous_kernelConj_apply X.M continuous_subtype_val continuous_const)) fun e => m e e.2 _)).congr fun e => ?_
    exact congrArg (B.repr · k) (hr _).symm
  · simp only [map_mul, MulAut.mul_apply, a x o, a z q, Finset.mul_sum, mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
theorem eventually_action_mem_of_mem {y} (o : y ∈ O) : ∀ᶠ e in 𝓝 1, KernelConj X.M e y ∈ O := (O.isOpen.preimage (continuous_kernelConj_apply X.M continuous_id continuous_const)).mem_nhds (by simpa using o)
theorem point_congr_of_eventuallyEq (z : IsSemisimplePoint ζ) {f h} (e : f =ᶠ[𝓝 1] h) : ζ f = ζ h := sub_eq_zero.1 ((map_sub ζ f h).symm.trans (z.2.1 _ (e.mono fun _ => sub_eq_zero.2)))
theorem functionalOperator_congr_on (z : IsSemisimplePoint ζ) {f h : X.F → ℂ_[p]} (e : ∀ y ∈ O, f y = h y) : ∀ y ∈ O, FunctionalOperator ζ f y = FunctionalOperator ζ h y := fun _ o => point_congr_of_eventuallyEq z ((eventually_action_mem_of_mem o).mono fun _ => e _)
theorem exists_polynomial_kills_functionalOperator (k1 : K1) (k2 : K2) (z : IsSemisimplePoint ζ) (s : IsStableFunctionSpace₂ O S) : ∃ P : Polynomial ℂ_[p], P.Separable ∧ P.eval 0 ≠ 0 ∧ ∀ h ∈ Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' (S : Set (X.F → ℚ_[p]))),
    (∀ y, (fun e => h (KernelConj X.M e y)) ∈ MatrixCoefficientGerms p X.E) ∧ FunctionalOperator ζ h ∈ Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' (S : Set (X.F → ℚ_[p]))) ∧ (∀ y ∉ O, h y = 0) ∧ Polynomial.aeval (FunctionalOperator ζ) P h = 0 := by
  obtain ⟨m, B, ρ, gm, a⟩ := exists_basis_isOpenSubgroupRepresentation s
  obtain ⟨c1, c2, c3⟩ := k2 p X.E ζ _ ρ z gm
  let Φ := Fintype.linearCombination ℂ_[p] fun i => algebraMap ℚ_[p] ℂ_[p] ∘ (B i).1
  have φ : ∀ v y, Φ v y = ∑ i, v i * algebraMap ℚ_[p] ℂ_[p] ((B i).1 y) := fun v y => by simp [Φ, Fintype.linearCombination_apply]
  have b : ∀ v y, (fun e => Φ v (KernelConj X.M e y)) =ᶠ[𝓝 1] ∑ i, ∑ k, (v i * algebraMap ℚ_[p] ℂ_[p] ((B k).1 y)) • fun e => algebraMap ℚ_[p] ℂ_[p] (ρ e i k) := fun v y => a.mono fun e o => by
    simp only [φ, o, map_sum, map_mul, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm]
  have t : ∀ v, FunctionalOperator ζ (Φ v) = Φ (v ᵥ* mz ζ ρ) := fun v => funext fun y => (point_congr_of_eventuallyEq z (b v y)).trans (by
    simp only [map_sum, map_smul, φ, vecMul, dotProduct, Finset.sum_mul, mz, of_apply, smul_eq_mul, mul_right_comm]
    exact Finset.sum_comm)
  have ae : ∀ (P : Polynomial ℂ_[p]) v, Polynomial.aeval (FunctionalOperator ζ) P (Φ v) = Φ (v ᵥ* Polynomial.aeval (mz ζ ρ) P) := fun P => by
    induction P using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one, vecMul_smul]
    | add P Q a b => simp [a, b, vecMul_add]
    | monomial k a h => intro v; rw [pow_succ', mul_left_comm, map_mul, End.mul_apply, h, Polynomial.aeval_X, t, vecMul_vecMul, mul_comm Polynomial.X, map_mul _ _ Polynomial.X, Polynomial.aeval_X]
  refine ⟨minpoly ℂ_[p] (toLin' (mz ζ ρ) : End _ _), PerfectField.separable_iff_squarefree.2 c3.minpoly_squarefree, fun e => ?_, fun h o => ?_⟩
  · obtain ⟨v, e⟩ := (End.hasEigenvalue_iff_isRoot.2 e).exists_hasEigenvector
    refine e.2 ?_
    rw [← one_mulVec v, ← mul_eq_one_comm.1 c2, ← mulVec_mulVec, ← toLin'_apply (mz ζ ρ), e.apply_eq_smul, zero_smul, mulVec_zero]
  obtain ⟨v, rfl⟩ : h ∈ Φ.range := Submodule.span_le.2 (by
    rintro _ ⟨f, o, rfl⟩
    refine ⟨fun i => algebraMap _ _ (B.repr ⟨f, o⟩ i), funext fun y => ?_⟩
    simpa [φ, -Basis.sum_repr] using congrArg (fun f : S => algebraMap ℚ_[p] ℂ_[p] (f.1 y)) (B.sum_repr ⟨f, o⟩)) o
  refine ⟨fun y => ((k1 p X.E).1.2 _ (sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem _ _ (c1 i k))).2.1 _ (b v y), by rw [t, Fintype.linearCombination_apply]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (B i).2, rfl⟩),
    fun y o => by simp [φ, fun i => (s.2.1 _ (B i).2).2.1 y o], by rw [ae, minpoly_toLin', minpoly.aeval, vecMul_zero, map_zero]⟩
theorem dual_orbit_mem_matrixCoefficients_of_admissible (k1 : K1) (k2 : K2) (z : IsSemisimplePoint ζ) {W : Type} [AddCommGroup W] [Module ℂ_[p] W] {c : X.F → W} (h : IsAdmissibleFunction O c) (l : Dual ℂ_[p] W) {y} (o : y ∈ O) : (fun e => l (c (KernelConj X.M e y))) ∈ MatrixCoefficientGerms p X.E := by
  obtain ⟨-, S, s, i⟩ := h
  obtain ⟨P, -, -, a⟩ := exists_polynomial_kills_functionalOperator k1 k2 z s
  exact ((k1 p X.E).1.2 _ ((a _ (i l)).1 y)).2.1 _ ((eventually_action_mem_of_mem o).mono fun e q => (Set.indicator_of_mem q (l ∘ c)).symm)
theorem k4_of (k1 : K1) (k2 : K2) : K4 := by
  intro p _ g n X O _ ζ W _ _ z c am
  have := am.1
  refine ⟨fun l y => dual_orbit_mem_matrixCoefficients_of_admissible k1 k2 z am l, ⟨fun y => (evalEquiv ℂ_[p] W).symm (LinearMap.proj y ∘ₗ FunctionalOperator ζ ∘ₗ LinearMap.pi fun x => Dual.eval ℂ_[p] W (c x)), fun l y _ => apply_evalEquiv_symm_apply ..⟩,
    fun c' S t s i l => ?_, ?_, fun W' W'' _ _ _ _ b d c' d' l ad t t' x ox y oy => ?_⟩
  · obtain ⟨P, -, -, a⟩ := exists_polynomial_kills_functionalOperator k1 k2 z s
    refine Set.mem_of_eq_of_mem (funext fun y => ?_) (a _ (i l)).2.1
    by_cases o : y ∈ O
    · exact (Set.indicator_of_mem o _).trans ((t l y o).trans (functionalOperator_congr_on z (fun y q => (Set.indicator_of_mem q _).symm) y o))
    · exact (Set.indicator_of_notMem o _).trans ((a _ (a _ (i l)).2.1).2.2.1 y o).symm
  · obtain ⟨-, S, s, i⟩ := am
    obtain ⟨P, p1, p2, a⟩ := exists_polynomial_kills_functionalOperator k1 k2 z s
    refine ⟨P, p1, p2, fun l y o => Eq.trans ?_ (congrFun (a _ (i l)).2.2.2 y)⟩
    clear a p1 p2
    induction P using Polynomial.induction_on generalizing y with
    | C a => simp [Set.indicator_of_mem (show y ∈ (O : Set X.F) from o)]
    | add P Q a b => simp only [map_add, LinearMap.add_apply, Pi.add_apply, a y o, b y o]
    | monomial k a h => rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X]; exact functionalOperator_congr_on z h y o
  let B := finBasis ℂ_[p] W
  have e : ∀ v w, l (b v w) = ∑ i, B.coord i v * (l ∘ₗ b (B i)) w := fun v w => by
    conv_lhs => rw [← B.sum_repr v]
    simp [-Basis.sum_repr]
  rw [e, show (fun e => l (b (c (KernelConj X.M e x)) (d (KernelConj X.M e y)))) = ∑ i, (fun e => B.coord i (c (KernelConj X.M e x))) * fun e => (l ∘ₗ b (B i)) (d (KernelConj X.M e y)) from
    funext fun u => by rw [e, Finset.sum_apply]; rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [z.2.2.1 _ (dual_orbit_mem_matrixCoefficients_of_admissible k1 k2 z am _ ox) _ (dual_orbit_mem_matrixCoefficients_of_admissible k1 k2 z ad _ oy), t _ x ox, t' _ y oy]; rfl
end ProPGrothendieck.IR.J2
