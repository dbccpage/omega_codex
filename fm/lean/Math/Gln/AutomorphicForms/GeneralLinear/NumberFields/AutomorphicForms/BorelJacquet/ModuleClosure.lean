import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothVectorModule
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

theorem borelJacquet_module_closure (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) (h12 : SmoothVectorSpaceProperties η U J) (h13 : St_rel η e) (h14 : St_hc η e) (h15 : St_den η U J) (h16 : St_spl η J) :
    St_core η U J := by
  intro N hN
  obtain ⟨s⟩ := nonempty_smoothVectorModule h3 h12
  set W := (N.map J).topologicalClosure with hW
  have : CompleteSpace W := (N.map J).isClosed_topologicalClosure.completeSpace_coe
  let P := W.starProjection
  have NS : ∀ φ, IsAutomorphicCusp η φ → φ ∈ s.S := fun φ a => let ⟨_, _, _, v⟩ := (h14.1 φ).1 a; (s.mem φ).2 v.1
  have NW : ∀ φ ∈ N, J φ ∈ W := fun φ m => (N.map J).le_topologicalClosure ⟨φ, m, rfl⟩
  have c1 : ∀ X (f : s.S), IsAutomorphicCusp η f.1 → (⟪P (s.j J f), s.j J (s.d X f)⟫_ℂ).re = 0 := fun X f a => by
    obtain ⟨ψ, m, o⟩ := h16 N f.1 hN a
    lift ψ to s.S using NS ψ (hN ψ m).1
    have e1 : P (s.j J f) = s.j J ψ := Submodule.eq_starProjection_of_mem_orthogonal (NW _ m) (by
      rw [hW, Submodule.orthogonal_closure, ← map_sub]; exact o)
    have e2 : ⟪s.j J (s.d X ψ), s.j J (f - ψ)⟫_ℂ = 0 := o _ ⟨_, (hN _ m).2.1 X, congrArg J (s.hd X ψ).symm⟩
    rw [s.skew h12, neg_eq_zero, map_sub, map_sub, inner_sub_right, sub_eq_zero] at e2
    have e3 := congrArg Complex.re (s.skew h12 X ψ ψ)
    rw [← inner_conj_symm, Complex.conj_re, Complex.neg_re] at e3
    rw [e1, e2]; linarith
  have app : ∀ (f : s.S) (ε : ℝ), 0 < ε → ∃ f' : s.S, IsAutomorphicCusp η f'.1 ∧ ‖s.j J f' - s.j J f‖ ≤ ε ∧
      ∀ i, ‖s.j J (s.d (e i) f') - s.j J (s.d (e i) f)‖ ≤ √(‖s.j J (s.L e f)‖ * ε) := fun f ε hε => by
    obtain ⟨_, ⟨a, ⟨ha, -⟩, rfl⟩, l⟩ := Metric.mem_closure_iff.1 (h15 ⊤ ⟨isClosed_univ, fun _ _ _ => trivial⟩ (s.j J f) trivial) ε hε
    obtain ⟨M, p, hp, v⟩ := (h14.1 a).1 ha
    lift a to s.S using NS a ha
    have := s.fin h13 M hp
    obtain ⟨f', h⟩ := SmoothVectorModule.ex (s.j J) (s.V e M p) f
    have l' : ‖s.j J (f - f')‖ ≤ ε := (h.le ((s.mem_V a).2 v)).trans (by rw [map_sub, ← dist_eq_norm]; exact l.le)
    refine ⟨f', (h14.1 _).2 ⟨M, p, hp, (s.mem_V _).1 h.1⟩, by rwa [norm_sub_rev, ← map_sub], fun i => Real.le_sqrt_of_sq_le ?_⟩
    rw [norm_sub_rev, ← map_sub, ← map_sub]
    have e1 : ⟪s.j J (s.L e (f - f')), s.j J (f - f')⟫_ℂ = -((∑ i, ‖s.j J (s.d (e i) (f - f'))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Sp.L, LinearMap.sum_apply, map_sum, sum_inner, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.End.mul_apply, s.skew h12, inner_self_eq_norm_sq_to_K]; simp
    rw [map_sub (s.L e), map_sub _ _ (s.L e f'), inner_sub_left, h.2 _ (s.V_of (Commute.refl _) (s.two (s.lev_d h3 M) e e) _ h.1), sub_zero] at e1
    have e2 := norm_inner_le_norm (𝕜 := ℂ) (s.j J (s.L e f)) (s.j J (f - f'))
    rw [e1, norm_neg, Complex.norm_real] at e2
    exact (Finset.single_le_sum (f := fun i => ‖s.j J (s.d (e i) (f - f'))‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      ((le_abs_self _).trans (e2.trans (mul_le_mul_of_nonneg_left l' (norm_nonneg _))))
  have c2 : ∀ X (f : s.S), (⟪P (s.j J f), s.j J (s.d X f)⟫_ℂ).re = 0 := fun X f => by
    have hX : X ∈ Submodule.span ℝ (Set.range e) := he.1 ▸ trivial
    induction hX using Submodule.span_induction with
    | zero => simp
    | add X Y _ _ a b => rw [map_add, LinearMap.add_apply, map_add, inner_add_right, Complex.add_re, a, b, add_zero]
    | smul c X _ a =>
      rw [map_smul, LinearMap.smul_apply, ← Complex.coe_smul, map_smul, inner_smul_right, Complex.re_ofReal_mul, a, mul_zero]
    | mem X m =>
      obtain ⟨i, rfl⟩ := m
      choose u a l l' using fun m : ℕ => app f (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
      have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have t1 : Tendsto (fun m => s.j J (u m)) atTop (𝓝 (s.j J f)) :=
        tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) l t0)
      have t2 : Tendsto (fun m => s.j J (s.d (e i) (u m))) atTop (𝓝 (s.j J (s.d (e i) f))) :=
        tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => l' m i)
          (by simpa using (t0.const_mul ‖s.j J (s.L e f)‖).sqrt))
      have t3 := (Complex.continuous_re.tendsto _).comp (((P.continuous.tendsto _).comp t1).inner (𝕜 := ℂ) t2)
      exact tendsto_nhds_unique t3 (tendsto_const_nhds.congr fun m => (c1 _ _ (a m)).symm)
  have flow : ∀ X, ∀ φ ∈ N, U (ex X) (J φ) ∈ W := fun X φ m => by
    lift φ to s.S using NS φ (hN φ m).1
    obtain ⟨-, z, ad, -⟩ := h2.2.1 X
    let g : ℝ → H := fun t => U (ex (t • X)) (s.j J φ)
    have dg : ∀ t, HasDerivAt g (s.j J (s.d X (s.t (ex (t • X)) φ))) t := fun t => by
      have a := ((h12.2 _ (s.ss (s.t (ex (t • X)) φ))).2.2.2.2 X).2.1
      rw [← s.hd, ← sub_self t] at a
      refine (a.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun x => ?_)
      change _ = U _ (s.j J _)
      rw [s.jt h12]
      change _ = (U _ * U _) _
      rw [← map_mul, ← ad, sub_add_cancel]
    have dc : ∀ t, HasDerivAt (fun t => ⟪P (g t), g t⟫_ℂ) 0 t := fun t => by
      have a := ((P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (dg t)).inner ℂ (dg t)
      have c := c2 X (s.t (ex (t • X)) φ)
      rw [s.jt h12] at c
      convert a using 1
      · rfl
      change 0 = ⟪P (g t), _⟫_ℂ + ⟪P _, g t⟫_ℂ
      rw [W.inner_starProjection_left_eq_right _ (g t), ← inner_conj_symm _ (W.starProjection (g t)), Complex.add_conj, c]
      simp
    have a := is_const_of_deriv_eq_zero (fun t => (dc t).differentiableAt) (fun t => (dc t).deriv) 1 0
    have g0 : g 0 = s.j J φ := by simp only [g, z, map_one]; rfl
    have g1 : g 1 = U (ex X) (J φ.1) := by simp only [g, one_smul]; rfl
    rw [g0, show P (s.j J φ) = s.j J φ from Submodule.starProjection_eq_self_iff.2 (NW _ m), ← (U (ex ((1 : ℝ) • X))).inner_map_map (s.j J φ)] at a
    rw [← g1, ← Submodule.starProjection_eq_self_iff, eq_comm, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right,
      Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem _) (W.sub_starProjection_mem_orthogonal _), sub_zero, inner_sub_left, sub_eq_zero]
    exact a.symm
  have ext : ∀ y, (∀ φ ∈ N, U y (J φ) ∈ W) → ∀ ξ ∈ W, U y ξ ∈ W := fun y h ξ m =>
    (N.map J).isClosed_topologicalClosure.closure_subset (map_mem_closure (U y).continuous m (by rintro _ ⟨φ, m, rfl⟩; exact h φ m))
  refine ⟨(N.map J).isClosed_topologicalClosure, fun y => ?_⟩
  have hy : y ∈ Submonoid.closure _ := h2.1 ▸ Submonoid.mem_top y
  induction hy using Submonoid.closure_induction with
  | one => intro ξ m; rw [map_one]; exact m
  | mul x y _ _ a b => intro ξ m; rw [map_mul]; exact a _ (b _ m)
  | mem y m =>
    rcases m with m | ⟨X, rfl⟩
    · refine ext y fun φ h => ?_
      rw [← ((h12.2 φ ((s.mem φ).1 (NS φ (hN φ h).1))).2.2.2.1 y).2]
      exact NW _ ((hN φ h).2.2 y m)
    · exact ext _ (flow X)
end GeneralLinearForms.BorelJacquet
