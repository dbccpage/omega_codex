import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CompactAutomorphismGroup

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {D D' : CurveWithCusps X} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p}
theorem go_geo (D : CurveWithCusps X) : D.J ≤ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ PadicSimpsonCocycles.AutomorphismCondition X (· ∈ D.J) := D.lv.elim fun S h => ⟨h.2.1.le.trans (Fx_le_Fx_of_subset Set.subset_union_right), S, h.1, fun _ m => h.2.1.ge m⟩
theorem go_sh (sw : SheetWeierstrassFactorization) (p2 : p ≠ 2) (s : D.IsDiscSheet₂ t V ρ b) (l : D.IsCoveringWithSameCusps D') (i : ∀ s ∈ D.J, s • V = V → s ∈ D'.J) : ∃ ρ b, D'.IsDiscSheet₂ t V ρ b := by
  obtain ⟨s1, s2, s3, s4, -⟩ := s
  obtain ⟨r, c, r0, r1, r2, r3, r4⟩ := (sw p X p2 D.J ⟨t, b, 1, V, ρ⟩ s1 (fun s m => mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (mem_Fx_iff_forall_apply_eq.1 (s2 m) x) (mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 m) x)) (go_geo D).2 s4 fun s _ => map_one s).2.2 D'.J l.1.1 l.1.2.1 i
  obtain ⟨T, f, h⟩ := D.fin
  have e : ∀ a : Qb p, ∀ᶠ z : Qb p in 𝓝 0, a ≠ 0 → ‖z‖ < ‖a‖ := fun a => eventually_imp_distrib_left.2 fun o => (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using o)
  obtain ⟨z, ⟨z1, z2⟩, z0⟩ := ((((e r).and ((eventually_all_finite f).2 fun W _ => e (X.ev W t))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have k := Metric.closedBall_subset_closedBall (x := X.ev V t) (z1 r0).le
  have m : PadicSimpsonCocycles.SheetPlacesOverDisc X t V z c ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r c := fun W w => ⟨⟨w.1.1, w.1.2.1, k w.1.2.2⟩, w.2⟩
  refine ⟨z, c, s1, l.1.1.trans s2, s3, ⟨z0, ⟨⟨r1.1.1, r1.1.2.1, Metric.mem_closedBall_self (norm_nonneg _)⟩, r1.2⟩, r2, fun y o => ⟨id, ?_, (r3 y (k o)).2.2⟩, fun s a W w u => r4 s a W (m w) (m u)⟩, fun W w o => by_contra fun n => ?_⟩
  · obtain ⟨W, w, rfl⟩ := (r3 y (k o)).2.1
    exact ⟨W, ⟨⟨w.1.1, w.1.2.1, o⟩, w.2⟩, rfl⟩
  obtain ⟨s, a, d⟩ := h W (l.2 ▸ o)
  have q := ev_smul_apply_of_fixes_c w.1.1 (fun y => mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 a) _ ⟨y, rfl⟩) w.1.2.1
  rw [mem_Fx_iff_forall_apply_eq.1 (s2 a) t rfl] at q
  exact (z2 _ d (q ▸ n)).not_ge (by simpa [s3, q] using w.1.2.2)
theorem go_lin (l1 : L1) (l2 : L2) (p2 : p ≠ 2) (s : D.IsDiscSheet₂ t V ρ b) {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} {a w : I → ℂ_[p]} (h : ∀ i, D.HasValueAtPlace₅ t V (e i) (a i)) (z : ∀ s ∈ D.J, ∑ i, w i * zC p (e i s) = 0) : ∑ i, w i * a i = 0 := by
  classical
  have al := (l1 p X p2 D t V ρ b s).1.2
  have L := l2 p X p2 D t V
  obtain ⟨c₀, φ₀, h₀⟩ := al 0 ⟨by simp, by simp, fun W o => ⟨D.J, ⟨le_rfl, (go_geo D).2, fun _ _ _ _ m _ => m⟩, fun _ _ => mem_of_mem_nhds o⟩⟩
  have : ∀ i, ∃ c φ, D.Lo t V (p ^ 2 * ρ) b (e i) c φ ∧ φ 1 = a i := fun i => by
    obtain ⟨r, d, φ, u, v⟩ := h i
    obtain ⟨c, ψ, o⟩ := al _ u.2.2.1
    exact ⟨c, ψ, o, ((L _ _ _ _ _ u).1 _ _ _ _ o).2 ▸ v⟩
  choose c φ u v using this
  have k : ∀ q : I → ℚ_[p], (∀ s ∈ D.J, ∑ i, q i * e i s = 0) → ∑ i, q i • a i = 0 := fun q o => by
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) q
    choose y hy using hm
    replace hy : ∀ i, (y i : ℚ_[p]) = m.1 * q i := hy
    have : ∀ F : Finset I, ∃ c', D.Lo t V (p ^ 2 * ρ) b (∑ i ∈ F, y i • e i) c' (φ₀ + ∑ i ∈ F, zC p (y i) • φ i) := fun F => by
      induction F using Finset.induction_on with
      | empty => exact ⟨c₀, by simpa using h₀⟩
      | insert i F n ih => exact ih.elim fun c' g => ⟨_, by rw [Finset.sum_insert n, Finset.sum_insert n, add_comm (y i • _), add_comm (zC p _ • _), ← add_assoc]; exact (L _ _ _ _ _ g).2.1 _ _ _ _ (u i)⟩
    obtain ⟨c', g⟩ := this Finset.univ
    rw [show ∑ i, y i • e i = 0 from funext fun s => (em (s ∈ D.J)).elim (fun n => Subtype.ext (by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, hy, mul_assoc, ← Finset.mul_sum, o s n, mul_zero]; rfl))
      fun n => by simp [fun i => (u i).2.2.1.2.1 s n]] at g
    have := congrFun ((L _ _ _ _ _ g).1 _ _ _ _ h₀).2 1
    simp only [Pi.add_apply, add_eq_left, Finset.sum_apply, Pi.smul_apply, v, smul_eq_mul, show ∀ i, zC p (y i) = zC p m.1 * algebraMap _ _ (q i) from fun i => (congrArg (algebraMap ℚ_[p] ℂ_[p]) (hy i)).trans (map_mul _ _ _),
      mul_assoc, ← Finset.mul_sum] at this
    simpa only [Algebra.smul_def] using (mul_eq_zero.1 this).resolve_left (by rw [← norm_eq_zero, norm_zC₂, norm_eq_zero]; exact nonZeroDivisors.coe_ne_zero m)
  let W := Submodule.span ℚ_[p] (Set.range w)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (Set.finite_range w)
  let β := Module.finBasis ℚ_[p] W
  let x : I → W := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  have r : ∀ i, w i = ∑ j, β.repr (x i) j • (β j).1 := fun i => (congrArg W.subtype (β.sum_repr (x i)).symm).trans (by rw [map_sum]; rfl)
  simp only [r, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum]
  rw [k _ fun s n => ?_, mul_zero]
  have : ∑ i, (e i s : ℚ_[p]) • x i = 0 := Subtype.ext (by simpa [x, Algebra.smul_def, mul_comm] using (show ∑ i, w i * algebraMap ℚ_[p] ℂ_[p] (e i s) = 0 from z s n))
  simpa [mul_comm] using congrArg (β.repr · j) this
variable {Q : Type} [Group Q] [TopologicalSpace Q] {A : HyperbolicCurves.Cu X Q}
theorem go_op (c : IsProPGroupOfCompletion A D) (K : OpenSubgroup Q) : ∃ H, D.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup := by
  have o : A.π 1 = 1 := by simpa using A.mp.mul 1 (one_mem _) 1 (one_mem _)
  obtain ⟨S, a, d⟩ := A.mp.con K
  obtain ⟨T, e, f⟩ := (go_geo D).2
  refine ⟨⟨⟨⟨A.LayerAutomorphismSet K.toSubgroup, fun a b => ⟨mul_mem a.1 b.1, A.mp.mul _ a.1 _ b.1 ▸ mul_mem a.2 b.2⟩⟩, one_mem _, o ▸ one_mem _⟩, fun {s} a => ⟨inv_mem a.1, ?_⟩⟩,
    ⟨fun s m => c.2.2.le m.1, ⟨S ∪ T, a.union e, fun s m => ⟨c.2.2.ge (f s (Fx_le_Fx_of_subset (by grind) m)), d s (Fx_le_Fx_of_subset (by grind) m)⟩⟩, fun W w _ s m r =>
      ⟨c.2.2.ge m, (show A.π s = 1 from by_contra fun n => c.2.1 W ⟨w, s, c.2.2.ge m, r, n⟩) ▸ one_mem _⟩⟩, fun _ => .rfl⟩
  rw [eq_inv_of_mul_eq_one_left ((A.mp.mul _ (inv_mem a.1) _ a.1).symm.trans (by rw [inv_mul_cancel, o]))]
  exact inv_mem a.2
theorem go_ker [IsTopologicalGroup Q] {O : Subgroup Q} (o : IsOpen (O : Set Q)) {ζ : CharacterSpace₂ p O} (tr : HyperbolicCurves.Tr ζ) : ∃ K : OpenSubgroup Q, ∀ u, u ∈ K ↔ u ∈ O ∧ ζ.1 u = 1 := by
  have z0 := ζ.2.1
  let K : Subgroup Q := ⟨⟨⟨{u ∈ O | ζ.1 u = 1}, fun a b => ⟨mul_mem a.1 b.1, by rw [(z0.2.2.2 _ a.1 _ b.1).1, a.2, b.2, mul_one]⟩⟩, one_mem _, z0.2.2.1⟩,
    fun {a} b => ⟨inv_mem b.1, by simpa [b.2, z0.2.2.1] using (z0.2.2.2 _ b.1 _ (inv_mem b.1)).1.symm⟩⟩
  obtain ⟨k, t⟩ := tr
  have f : {w : ℂ_[p] | w ^ p ^ k = 1 ∧ w ≠ 1}.Finite := (Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).finite_toSet.subset fun w a => (Polynomial.mem_nthRoots (NeZero.pos _)).2 a.1
  have oK : IsOpen (K : Set Q) := by
    convert z0.1.isOpen_inter_preimage o f.isClosed.isOpen_compl using 1
    exact Set.ext fun u => and_congr_right fun a => by simp [t u a]
  exact ⟨⟨K, oK⟩, fun _ => .rfl⟩
end ProPGrothendieck.CurvesOverTowers
