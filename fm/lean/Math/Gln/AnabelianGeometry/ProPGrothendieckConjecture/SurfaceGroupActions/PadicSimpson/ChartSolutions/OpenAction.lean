import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.RestrictionMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}
theorem smul_eq_self_of_fixes_chartField (M : CompletedChartRing c) (s : c.G) (h : ∀ x ∈ c.UnramifiedElements, s.1 x = x) (a : M.A) : s • a = a := M.inj fun W => by
  have m := smul_mem_Y_of_mem_G s⁻¹.2 W.2
  have q : W.1 = s.1 • s⁻¹.1 • W.1 := (smul_inv_smul s.1 W.1).symm
  have g : ∀ a, s.1 (X.c a) = X.c a := fun a => h _ (const_mem_unramified c a)
  rw [M.eq s ⟨_, m⟩ W _ q, res_eq_one_iff_fixes_Cs.2 (mem_Fx_Cs_iff.2 g)]
  refine (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _).trans ?_
  refine M.de.induction (P := fun a => M.e ⟨_, m⟩ a = M.e W a) ?_ (isClosed_eq (re_e_cont M _) (re_e_cont M _)) a
  rintro _ ⟨f, hf, rfl⟩
  rw [M.ej f hf, M.ej f hf, ← ev_smul_apply_of_fixes_c m.1 g (hf.2.choose_spec _ m).1, ← q, h f hf.1]
theorem smul_eq_smul_of_eqOn_chartField (M : CompletedChartRing c) (s u : c.G) (h : ∀ x ∈ c.UnramifiedElements, s.1 x = u.1 x) (a : M.A) : s • a = u • a :=
  inv_smul_eq_iff.1 ((mul_smul _ _ _).symm.trans (smul_eq_self_of_fixes_chartField M (u⁻¹ * s) (fun x hx => u.1.symm_apply_eq.2 (h x hx)) a))
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2)
include ev hp
theorem kappa_eq_of_eqOn_Om {s u : X.Au} (h : ∀ x ∈ c.UnramifiedElements, s x = u x) : c.κ s = c.κ u := by
  unfold AnnulusChart.κ ClosedCurveField.Km
  simp only [h _ (tau_mem_unramified ev hp _)]
theorem exists_finite_fixer_eqOn_chartField {S : Set X.Ω} (hS : S.Finite) : ∃ T ⊆ c.UnramifiedElements, T.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → ∃ u : c.G, u.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ∧ ∀ x ∈ c.UnramifiedElements, s.1 x = u.1 x := by
  let U : Subgroup X.Au := ⟨⟨⟨{s | s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) ∧ ∃ u : c.G, u.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ∧ ∀ x ∈ c.UnramifiedElements, s x = u.1 x},
    fun {a b} ⟨ha, u, hu, e⟩ ⟨hb, v, hv, f⟩ => ⟨mul_mem ha hb, u * v, mul_mem hu hv, fun x hx => (congrArg a (f x hx)).trans (e _ (map_mem_unramified ev hp v.2 hx))⟩⟩,
    one_mem _, 1, one_mem _, fun _ _ => rfl⟩, fun {a} ⟨ha, u, hu, e⟩ => ⟨inv_mem ha, u⁻¹, inv_mem hu, fun x hx =>
      a.symm_apply_eq.2 ((e _ (map_mem_unramified ev hp u⁻¹.2 hx)).trans (u.1.apply_symm_apply x)).symm⟩⟩
  obtain ⟨T, hT, e, hf⟩ := exists_finite_eq_Fx_union ev hp c.tr (Set.mem_insert (c.τ 0) X.ConstantField₃) hS (U := U)
    (fun s hs => ⟨pointwiseFixer_antitone Set.subset_union_left hs, ⟨s, mem_chartGroup_iff_fixes_coord.2 (mem_pointwiseFixer_iff.1 hs _ (.inl (.inl rfl)))⟩,
      pointwiseFixer_antitone (Set.union_subset Set.subset_union_right ((Set.subset_insert _ _).trans Set.subset_union_left)) hs, fun _ _ => rfl⟩) fun s hs => hs.1
  refine ⟨T, fun x hx V hV s hs sV => hf s ⟨hs, 1, one_mem _, fun y hy => hy V hV s hs sV⟩ x hx, hT, fun s hs => ?_⟩
  have : s.1 ∈ U := by rw [e, Set.insert_union, Fx_insert_eq_inf, Set.union_comm]; exact ⟨s.2, hs⟩
  exact this.2
end
theorem operatorCanonicalOnCircle_of_hypothesis : W0 → OperatorCanonicalOnCircle := by
  intro ⟨_, _, cp, _, uq, _, ev, ku, _, _, _, _, _, ti, _⟩ p _ X hp c M n m η η' b S g hS h
  obtain ⟨T0, o0, f0, h0⟩ := exists_finite_fixer_eqOn_chartField (c := c) ev hp hS
  obtain ⟨T1, s1, st, o1⟩ := ((ku p X hp c).2.1 _ f0).1
  have o1 := o1 o0
  have ab : c.IsUnramifiedOverTower T1 := fun V hV s hs sV => mem_pointwiseFixer_iff.2 fun x hx => o1 hx V ⟨hV.1, hV.2.1, hV.2.2, fun z => by
    have := hV.2.2.2.2
    rw [g, Polynomial.aeval_X, show X.ev V (c.τ 0) = 0 from z, norm_zero] at this
    exact zero_ne_one this⟩ s (mem_Fx_insert_iff.2 ⟨((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).1 hs).1 0, ((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).1 hs).2⟩) sV
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have tp := tendsto_pow_atTop_atTop_of_one_lt p1
  have e1 : ∀ᶠ k : ℕ in atTop, ∀ i j, ‖η i j‖ * p ^ 5 ≤ (p : ℝ) ^ k := eventually_all.2 fun _ => eventually_all.2 fun _ => tp.eventually_ge_atTop _
  have e2 : ∀ᶠ k : ℕ in atTop, ∀ i j, ‖η' i j‖ * p ^ 5 ≤ (p : ℝ) ^ k := eventually_all.2 fun _ => eventually_all.2 fun _ => tp.eventually_ge_atTop _
  obtain ⟨k, ⟨T, s2, fT, oT, -, -, ok⟩, b1, b2⟩ := (((ti p X hp c M).2 T1 o1 st ab).and (e1.and e2)).exists
  have H : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → η.map (s • ·) = η ∧ η'.map (s • ·) = η' ∧
      exp ((c.κ s : ℚ_[p]) • η) * b.map (s • ·) = b * exp ((c.κ s : ℚ_[p]) • η') := fun s hs => by
    obtain ⟨u, hu, e⟩ := h0 s (pointwiseFixer_antitone (Set.union_subset_union_left _ (s1.trans s2)) hs)
    rw [show (fun a : M.A => s • a) = fun a => u • a from funext (smul_eq_smul_of_eqOn_chartField M s u e), kappa_eq_of_eqOn_Om ev hp e]
    exact h u hu
  have z : ‖(0 : M.A)‖ * p ^ 5 ≤ (p : ℝ) ^ k := by rw [norm_zero, zero_mul]; positivity
  obtain ⟨a1, a2, -⟩ := uq p _ M.A _ _ k 0 _ _ n m η 0 η' 0 b hp (ok.top M cp (c.G.subtype.comp (Subgroup.subtype _)) fun _ => rfl) (by
      rintro x (⟨i, j, rfl | rfl⟩ | ⟨i, j, rfl | rfl⟩)
      exacts [⟨b1 i j, fun s => congrFun (congrFun (H s.1 s.2).1 i) j⟩, ⟨z, fun s => smul_zero s⟩, ⟨b2 i j, fun s => congrFun (congrFun (H s.1 s.2).2.1 i) j⟩, ⟨z, fun s => smul_zero s⟩])
    fun s l _ _ => by
      rw [smul_zero, smul_zero, exp_zero, exp_zero, mul_one, mul_one]
      exact (H s.1 s.2).2.2
  exact ⟨a2, T, oT, fT, fun s hs => a1 ⟨s, hs⟩⟩
end ProPGrothendieck.PadicSimpsonCocycles
