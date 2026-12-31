import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootProjectorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.IntegralCombinations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
theorem liftingSolutions_key {k V : Type} [Field k] [AddCommGroup V] [Module k V] {r : ℕ} (v : Module.Basis (Fin r) k V) (A : Module.End k V) (l : Fin r → k) (h : ∀ i, ∃ n : ℕ, ((A - l i • 1) ^ n) (v i) = 0)
    (i m : Fin r) (ne : l m ≠ l i) : v.repr (A (v i)) m = 0 := by
  classical
  have g : ∀ i, v i ∈ A.maxGenEigenspace (l i) := fun i => (Module.End.mem_maxGenEigenspace A (l i) (v i)).2 (h i)
  have gA : A (v i) ∈ A.maxGenEigenspace (l i) := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) (l i) (g i)
  have u1 : ∑ a ∈ Finset.univ.filter (fun a => l a ≠ l i), v.repr (A (v i)) a • v a ∈ ⨆ x ∈ {x | x ≠ l i}, A.maxGenEigenspace x :=
    Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (l a) (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ha).2 (g a)))
  have u2 : ∑ a ∈ Finset.univ.filter (fun a => l a ≠ l i), v.repr (A (v i)) a • v a ∈ A.maxGenEigenspace (l i) := by
    have e : ∑ a ∈ Finset.univ.filter (fun a => l a ≠ l i), v.repr (A (v i)) a • v a = A (v i) - ∑ a ∈ Finset.univ.filter (fun a => ¬ l a ≠ l i), v.repr (A (v i)) a • v a := by
      rw [eq_sub_iff_add_eq, Finset.sum_filter_add_sum_filter_not, v.sum_repr]
    rw [e]
    exact Submodule.sub_mem _ gA (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (not_not.1 (Finset.mem_filter.1 ha).2 ▸ g a))
  have u0 := Submodule.disjoint_def.1 ((Module.End.independent_maxGenEigenspace A).disjoint_biSup (x := l i) (y := {x | x ≠ l i}) (fun h => h rfl)) _ u2 u1
  have := Fintype.linearIndependent_iff.1 v.linearIndependent (fun a => if l a ≠ l i then v.repr (A (v i)) a else 0) (by rw [← u0, Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp) m
  simpa [ne] using this
theorem trace_pow_eq_sum_of_genEigenbasis {k V : Type} [Field k] [AddCommGroup V] [Module k V] {r : ℕ} (v : Module.Basis (Fin r) k V) (A : Module.End k V) (l : Fin r → k) (h : ∀ i, ∃ n : ℕ, ((A - l i • 1) ^ n) (v i) = 0) (j : ℕ) :
    LinearMap.trace k V (A ^ j) = ∑ i, l i ^ j := by
  classical
  have := Module.Finite.of_basis v
  have := Module.Free.of_basis v
  let D : Module.End k V := v.constr k fun i => l i • v i
  have Dv : ∀ i, D (v i) = l i • v i := fun i => v.constr_basis k _ i
  have DA : ∀ i, D (A (v i)) = l i • A (v i) := fun i => by
    conv_lhs => rw [← v.sum_repr (A (v i))]
    conv_rhs => rw [← v.sum_repr (A (v i))]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Dv]
    by_cases e : l m = l i
    · rw [e, smul_comm]
    · rw [liftingSolutions_key v A l h i m e, zero_smul, zero_smul, smul_zero]
  have cm : Commute A D := v.ext fun i => by rw [Module.End.mul_apply, Module.End.mul_apply, Dv, DA, map_smul]
  have st : ∀ i n, ((A - D) ^ n) (v i) = ((A - l i • 1) ^ n) (v i) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have cP : Commute D ((A - l i • 1) ^ n) := (cm.symm.sub_right ((Commute.one_right D).smul_right (l i))).pow_right n
      have e : D (((A - l i • 1) ^ n) (v i)) = l i • ((A - l i • 1) ^ n) (v i) := by
        have := LinearMap.congr_fun cP.eq (v i)
        rwa [Module.End.mul_apply, Module.End.mul_apply, Dv, map_smul] at this
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, LinearMap.sub_apply, LinearMap.sub_apply, e, LinearMap.smul_apply, Module.End.one_apply]
  choose n hn using h
  have nil : IsNilpotent (A - D) := ⟨Finset.univ.sup n, v.ext fun i => by
    rw [st, Module.End.pow_map_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hn i), LinearMap.zero_apply]⟩
  have c1 : Commute (A - D) A := (Commute.refl A).sub_left cm.symm
  have c2 : Commute (A - D) D := cm.sub_left (Commute.refl D)
  have z : LinearMap.trace k V (A ^ j - D ^ j) = 0 := by
    rw [← cm.mul_geom_sum₂ j]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right (Commute.sum_right _ _ _ fun i _ => (c1.pow_right _).mul_right (c2.pow_right _)) nil)).eq_zero
  have Dj : ∀ (s : ℕ) i, (D ^ s) (v i) = l i ^ s • v i := fun s i => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, Module.End.mul_apply, Dv, map_smul, ih, smul_smul, pow_succ']
  rw [← sub_eq_zero, ← z, map_sub, sub_right_inj, LinearMap.trace_eq_matrix_trace k v, Matrix.trace]
  exact (Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Dj]; simp).symm
theorem cocycle_determined_by_generators {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
    (p2 : p ≠ 2) (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (u : IsUniversalSurfaceCharacter z χ) {t : U →* ℂ_[p]} (ht : Continuous t) :
    (∀ c ∈ ContinuousTwistedCocycles t, c ∘ z = 0 → c = 0) ∧ ∀ w, SurfaceGroupOuterActions.mu (fun i => t (z i) - 1) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles t, c ∘ z = w := by
  obtain ⟨F, f⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  obtain ⟨ε, cε, hε⟩ : ∃ ε : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ε ∧ ∀ y, ε (χ y) = t y := ⟨F t, f t ht⟩
  obtain rfl : t = ε.toMonoidHom.comp χ := MonoidHom.ext fun y => (hε y).symm
  obtain ⟨f1, f2⟩ := cocycle_determined_by_values_on_generators p2 hQ u
  refine ⟨fun c m o => funext fun y => ?_, fun w => ?_⟩
  · obtain ⟨α, -, k⟩ := f1 y
    rw [k ε cε c m]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun o i)
  · rw [show (fun i => (ε.toMonoidHom.comp χ) (z i) - 1) = ε ∘ MvPowerSeries.X from funext fun i => by simp [u.2.2.2]]
    exact f2 ε cε w
theorem exists_lift_dotProduct_eq_zero_of_isUnit {R k I : Type} [CommRing R] [CommRing k] [Fintype I] [DecidableEq I] (s : R →+* k) (c : k →+* R) (hc : ∀ a, s (c a) = a) (ρ : I → R) {a : I} (hu : IsUnit (ρ a)) (w : I → k) (h : (s ∘ ρ) ⬝ᵥ w = 0) :
    ∃ W : I → R, ρ ⬝ᵥ W = 0 ∧ s ∘ W = w := by
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  have d0 : s (ρ ⬝ᵥ (c ∘ w)) = 0 := by rw [← h]; simp [dotProduct, hc]
  refine ⟨c ∘ w - (q * (ρ ⬝ᵥ (c ∘ w))) • Pi.single a 1, ?_, funext fun b => ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    linear_combination (-(ρ ⬝ᵥ (c ∘ w))) * hq
  · simp [hc, d0]
theorem main_statement_holds : MM := by
  have hl := nodalCurveReduction_holds₇
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn t ht t1 r bb μ B hb e j
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  obtain ⟨⟨ev, e1, e2, -⟩, e3, e4, e5⟩ := ev_of hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  obtain ⟨-, -, -, -, ⟨N, dN⟩, -⟩ := pn
  obtain ⟨lb, sb, ab⟩ := hb
  have dn := mem_closed_subgroup_of_generators_mem₄ (ub_of_uv pp u)
  have sθ := fun k o => su k (Finset.mem_union_left _ o)
  have bm : ∀ i, bb i ∈ PlaneCocycles (PlaneCharacter x A t) := fun i => sb ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨inj, sur⟩ := cocycle_determined_by_generators p2 pp u (IsLocallyConstant.continuous ht)
  let s0 : PolynomialPowerSeries ℂ_[p]⟦X⟧ →+* ℂ_[p] := constantCoeff.comp (Polynomial.constantCoeff.comp constantCoeff)
  have hs : ∀ f, s0 f = cf 0 0 0 f := fun f => by simp [s0, cf]
  have hE : ∀ y f n, cf 0 n 0 (PlaneCharacter x A t y * f) = t y * cf 0 n 0 f := fun y f n => by
    have c0 : constantCoeff (PlaneCharacter x A t y) = Polynomial.C (t y • rescale (x y) (exp ℂ_[p])) := by simp [PlaneCharacter, Polynomial.smul_C]
    simp only [cf, coeff_zero_eq_constantCoeff_apply, map_mul, c0, Polynomial.coeff_C_mul]
    rw [← coeff_zero_eq_constantCoeff_apply, map_smul, coeff_rescale]
    simp
  have vz : ∀ c ∈ PlaneCocycles (PlaneCharacter x A t), ∀ n, cf 0 n 0 ∘ c ∈ ContinuousTwistedCocycles t := fun c m n =>
    Submodule.subset_span ⟨continuous_iff_continuous_cf.1 (mem_planeCocycles_iff.1 m).1 0 n 0, fun y w => by simp only [Function.comp, (mem_planeCocycles_iff.1 m).2, polynomialPowerSeries_coeff_add, hE]⟩
  have eig : ∀ i n (y : U), lw θ (Function.extend (↑) (cf 0 n 0 ∘ bb i) 0) y = (n + 1) * cf 0 (n + 1) 0 (bb i y) - μ i * cf 0 n 0 (bb i y) := fun i n y => by
    rw [← (ab i).1 0 n 0 y]; simp
  choose! R R1 R2 R3 using e5
  have F : ∀ c ∈ ContinuousTwistedCocycles t, ∀ y : U, lw θ (Function.extend (↑) c 0) y = ∑ e, (∑ k ∈ θ.support, θ k * cf 0 0 0 (R k y e)) * c (z e) := fun c m y => by
    simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k o => by rw [R2 k (sθ k o) _ c m, Finset.mul_sum]; simp only [mul_assoc]
  have ml : ∀ c ∈ ContinuousTwistedCocycles t, (fun y : U => lw θ (Function.extend (↑) c 0) y.1) ∈ ContinuousTwistedCocycles t := fun c m => by
    have := logCombination_mem_of_finiteOrderCharacter H op ht sθ (ad_ex op m)
    exact Submodule.subset_span ⟨this.1.comp continuous_subtype_val, this.2.2⟩
  let T : Module.End ℂ_[p] (ContinuousTwistedCocycles t) :=
    { toFun := fun c => ⟨_, ml c.1 c.2⟩
      map_add' := fun c c' => Subtype.ext (funext fun y => by
        show lw θ (Function.extend (↑) (c + c').1 0) y.1 = lw θ (Function.extend (↑) c.1 0) y.1 + lw θ (Function.extend (↑) c'.1 0) y.1
        rw [F _ (c + c').2, F _ c.2, F _ c'.2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by simp [mul_add])
      map_smul' := fun s c => Subtype.ext (funext fun y => by
        show lw θ (Function.extend (↑) (s • c).1 0) y.1 = s * lw θ (Function.extend (↑) c.1 0) y.1
        rw [F _ (s • c).2, F _ c.2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by simp [mul_left_comm]) }
  have sp : ∀ c y, (T c).1 y = lw θ (Function.extend (↑) c.1 0) y.1 := fun _ _ => rfl
  have es := Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles t) => ∀ c y, (A c).1 y = lw θ (Function.extend (↑) c.1 0) y.1) ⟨_, sp⟩
  rw [tj, show Classical.epsilon _ = T from LinearMap.ext fun c => Subtype.ext (funext fun y => (es c y).trans (sp c y).symm), if_neg t1, sub_zero]
  let vv : ℕ → Fin r → ContinuousTwistedCocycles t := fun n i => ⟨cf 0 n 0 ∘ bb i, vz _ (bm i) n⟩
  have step : ∀ n i, (T - (-μ i) • 1) (vv n i) = (n + 1 : ℂ_[p]) • vv (n + 1) i := fun n i => Subtype.ext (funext fun y => by
    show lw θ (Function.extend (↑) (cf 0 n 0 ∘ bb i) 0) y.1 - (-μ i) * cf 0 n 0 (bb i y) = (n + 1) * cf 0 (n + 1) 0 (bb i y)
    rw [eig]; ring)
  have gen : ∀ i, ∃ n : ℕ, ((T - (-μ i) • 1) ^ n) (vv 0 i) = 0 := fun i => by
    obtain ⟨D, hD⟩ := exists_degree_bound_cf_cocycle dn dN (bm i) (by rw [← e1, map_one, map_one]) 1
    have zD : vv D i = 0 := Subtype.ext (funext fun y => hD y 0 Nat.one_pos D le_rfl 0)
    have it : ∀ n m, vv (m + n) i = 0 → ((T - (-μ i) • 1) ^ n) (vv m i) = 0 := by
      intro n
      induction n with
      | zero => intro m o; simpa using o
      | succ n ih =>
        intro m o
        rw [pow_succ, Module.End.mul_apply, step, map_smul, ih (m + 1) (by rw [show m + 1 + n = m + (n + 1) by omega]; exact o), smul_zero]
    exact ⟨D, it D 0 (by rwa [zero_add])⟩
  obtain ⟨i0, w0⟩ := not_forall.1 fun q => t1 (MonoidHom.ext (dn t.ker (IsLocallyConstant.isClosed_fiber ht 1) q))
  have d0 : t (z i0) - 1 ≠ 0 := sub_ne_zero.2 w0
  have sE : ∀ y, s0 (PlaneCharacter x A t y) = t y := fun y => by rw [hs, cf_planeCharacter]; simp
  have li : LinearIndependent ℂ_[p] (vv 0) := Fintype.linearIndependent_iff.2 fun c o a => by
    obtain ⟨cc, -, c2⟩ := l2_u p2 pp u i0
    obtain ⟨k1, k2⟩ := c2 ev _ (continuous_iff_continuous_cf.2 e2) e1
    obtain ⟨M, -, hM⟩ := l2_b lb sb k1 k2
    have oe : (of fun e a => s0 (bb a (z e))) *ᵥ c = 0 := funext fun e => by
      have := congrFun (congrArg Subtype.val o) (z e)
      simpa [mulVec, dotProduct, hs, mul_comm, vv] using this
    have hM0 : M.map s0 * (of fun e a => s0 (bb a (z e))) = (t (z i0) - 1) • (1 : Matrix (Fin r) (Fin r) ℂ_[p]) := by
      have := congrArg (fun Y : Matrix (Fin r) (Fin r) (PolynomialPowerSeries ℂ_[p]⟦X⟧) => Y.map s0) hM
      simp only [Matrix.map_mul] at this
      rw [show (of fun e a => s0 (bb a (z e))) = (of fun e a => bb a (z e)).map s0 from rfl, this]
      ext a b
      simp [Matrix.one_apply, sE, apply_ite s0]
    have := congrFun (congrArg (· *ᵥ c) hM0) a
    simp only [← mulVec_mulVec, oe, mulVec_zero, smul_mulVec, one_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left d0
  have tp : ⊤ ≤ Submodule.span ℂ_[p] (Set.range (vv 0)) := fun c _ => by
    obtain ⟨a', s, q⟩ := exists_eq_units_smul_bd (R := PolynomialPowerSeries ℂ_[p]⟦X⟧) i0
    have ua : IsUnit (bd (PlaneCharacter x A t ∘ z - 1) a') := isUnit_of_mul_isUnit_right (show IsUnit (((s : ℤ) : PolynomialPowerSeries ℂ_[p]⟦X⟧) * bd (PlaneCharacter x A t ∘ z - 1) a') by
      rw [← zsmul_eq_mul, ← Units.smul_def, ← q, isUnit_iff_constantCoeff, show constantCoeff ((PlaneCharacter x A t ∘ z - 1) i0) = Polynomial.C (t (z i0) • rescale (x (z i0)) (exp _) - 1) by simp [PlaneCharacter, Polynomial.smul_C], Polynomial.isUnit_C,
        isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, map_sub, map_smul, coeff_rescale]
      simpa [sub_eq_zero] using w0)
    have c0 : s0 ∘ bd (PlaneCharacter x A t ∘ z - 1) = bd fun s => t (z s) - 1 := (comp_bd_of_odd _ (map_neg s0) _).trans (congrArg bd (funext fun s => by simp [sE]))
    obtain ⟨W, W1, W2⟩ := exists_lift_dotProduct_eq_zero_of_isUnit s0 (C.comp (Polynomial.C.comp C)) (fun a => by simp [s0]) _ ua (c.1 ∘ z ∘ finSumFinEquiv.symm) (by rw [c0, ← Function.comp_assoc, ← mu_eq_bd_dotProduct]; exact (sur _).2 ⟨c.1, c.2, rfl⟩)
    obtain ⟨c', m', o'⟩ := (e3 (W ∘ finSumFinEquiv)).1 (by rw [mu_eq_bd_dotProduct, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]; exact W1)
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sb.symm ▸ m' : c' ∈ Submodule.span _ (Set.range bb))
    have ec : c.1 = cf 0 0 0 ∘ c' := sub_eq_zero.1 (inj _ (sub_mem c.2 (vz c' m' 0)) (funext fun i => by
      have := congrFun W2 (finSumFinEquiv i)
      simp only [Function.comp, Equiv.symm_apply_apply] at this
      simp only [Function.comp, Pi.sub_apply, Pi.zero_apply, ← hs, ← this, sub_eq_zero]
      exact congrArg s0 (congrFun o' i).symm))
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => s0 (f i), Subtype.ext (funext fun y => ?_)⟩
    rw [ec, ← hf]
    simp [← hs, vv]
  have hb' : ∀ i, Module.Basis.mk li tp i = vv 0 i := fun i => Module.Basis.mk_apply li tp i
  exact trace_pow_eq_sum_of_genEigenbasis (Module.Basis.mk li tp) T (fun i => -μ i) (fun i => (hb' i).symm ▸ gen i) j
end ProPGrothendieck.SO.A.U
