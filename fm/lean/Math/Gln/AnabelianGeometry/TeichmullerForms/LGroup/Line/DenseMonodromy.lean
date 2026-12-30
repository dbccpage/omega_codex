import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Lifting

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω]

namespace Liouville

theorem exists_near_avoiding {Z : Set ℂ} (hZ : Z.Countable) (ℓ : C(I, ℂ)) (h₀ : ℓ 0 ∉ Z) (h₁ : ℓ 1 ∉ Z)
    {V : Set C(I, ℂ)} (hV : IsOpen V) (hℓ : ℓ ∈ V) : ∃ ℓ' ∈ V, ℓ' 0 = ℓ 0 ∧ ℓ' 1 = ℓ 1 ∧ ∀ u, ℓ' u ∉ Z := by
  obtain ⟨n, hnV, hn⟩ := (((bernsteinApproximation_uniform ℓ).eventually_mem (hV.mem_nhds hℓ)).and
    (eventually_ne_atTop 0)).exists
  obtain ⟨g, hg, e⟩ : ∃ g : ℝ → ℂ, Differentiable ℝ g ∧ ∀ u, bernsteinApproximation n ℓ u = g u :=
    ⟨fun u => ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval u • ℓ (bernstein.z i), by fun_prop,
      bernsteinApproximation.apply n ℓ⟩
  have ne (u : ℝ) (hu : u ∈ Set.Ioo 0 1) : u * (1 - u) ≠ 0 := (mul_pos hu.1 (sub_pos.2 hu.2)).ne'
  have good : Dense (⋃ z ∈ Z, (fun u : ℝ => (u * (1 - u))⁻¹ • (z - g u)) '' Set.Ioo 0 1)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt (b := 1) ?_ (by simp))
    rw [dimH_bUnion hZ, ← Real.dimH_univ]
    exact iSup₂_le fun z _ => (DifferentiableOn.dimH_image_le (𝕜 := ℝ) (by fun_prop (disch := assumption))).trans
      (dimH_mono (Set.subset_univ _))
  let bump : C(I, ℂ) := ⟨fun u => (u.1 * (1 - u.1)) • 1, by fun_prop⟩
  obtain ⟨w, hw, hwV⟩ := good.exists_mem_open
    (hV.preimage (f := fun w : ℂ => bernsteinApproximation n ℓ + w • bump) (by fun_prop)) ⟨0, by simpa⟩
  refine ⟨_, hwV, by simp [bump], by simp [bump, hn], fun u hu => ?_⟩
  have inside : u.1 ∈ Set.Ioo 0 1 := ⟨unitInterval.pos_iff_ne_zero.2 (by rintro rfl; simp [bump, h₀] at hu),
    unitInterval.lt_one_iff_ne_one.2 (by rintro rfl; simp [bump, hn, h₁] at hu)⟩
  exact hw (Set.mem_biUnion hu ⟨u, inside, (inv_smul_eq_iff₀ (ne _ inside)).2 (by simp [bump, e, mul_comm])⟩)

theorem differentiableAt_of_isRoot (j : k →+* ℂ) (m : k[X][X]) {φ : ℂ → ℂ} {w : ℂ} (hφ : ContinuousAt φ w)
    (h : ∀ z, m.eval₂ (eval₂RingHom j z) (φ z) = 0) (hm : m.derivative.eval₂ (eval₂RingHom j w) (φ w) ≠ 0) :
    DifferentiableAt ℂ φ w := by
  obtain ⟨A, B, hA, hB, hw, e⟩ : ∃ A B : ℂ → ℂ, ContinuousAt A w ∧ ContinuousAt B w ∧
      B w = m.derivative.eval₂ (eval₂RingHom j w) (φ w) ∧ ∀ z, m.eval₂ (eval₂RingHom j z) (φ z) =
        m.eval₂ (eval₂RingHom j w) (φ w) + (z - w) * A z + (φ z - φ w) * B z := by
    clear h hm
    induction m using Polynomial.induction_on with
    | C p =>
      refine ⟨dslope (p.map j).eval w, 0, continuousAt_dslope_same.2 (p.map j).differentiableAt,
        continuousAt_const, by simp, fun z => ?_⟩
      rw [← smul_eq_mul (z - w), sub_smul_dslope]
      simp [eval_map]
    | add p q hp hq =>
      obtain ⟨A, B, hA, hB, hw, e⟩ := hp
      obtain ⟨A', B', hA', hB', hw', e'⟩ := hq
      exact ⟨A + A', B + B', hA.add hA', hB.add hB', by simp [hw, hw'], fun z => by simp [e z, e' z]; ring⟩
    | monomial n p hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C p * X ^ n = m at hp
      obtain ⟨A, B, hA, hB, hw, e⟩ := hp
      exact ⟨A * φ, fun z => B z * φ z + m.eval₂ (eval₂RingHom j w) (φ w), hA.mul hφ, by fun_prop,
        by simp [hw], fun z => by simp [e z]; ring⟩
  rw [← hw] at hm
  refine (hasDerivAt_iff_tendsto_slope.2 (((hA.neg.div hB hm).mono_left nhdsWithin_le_nhds).congr' ?_)).differentiableAt
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hB.eventually_ne hm)] with z hz hBz
  rw [slope_def_field]
  exact (div_eq_div_iff (a := -A z) hBz (sub_ne_zero.2 hz)).2 (by linear_combination e z - h z + h w)

theorem exists_entire {φ : ℂ → ℂ} {B : ℂ → ℝ} (hb : ∀ z, ‖φ z‖ ≤ B z) (hB : Continuous B)
    (hφ : ∀ᶠ z in cofinite, DifferentiableAt ℂ φ z) : ∃ ψ, Differentiable ℂ ψ ∧ φ =ᶠ[cofinite] ψ := by
  have e : φ =ᶠ[cofinite] fun z => limUnder (𝓝[≠] z) φ :=
    hφ.mono fun z h => (h.continuousAt.mono_left nhdsWithin_le_nhds).limUnder_eq.symm
  refine ⟨_, fun w => ?_, e⟩
  replace hφ := hφ.filter_mono (nhdsNE_le_cofinite w)
  replace e := e.filter_mono (nhdsNE_le_cofinite w)
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [hφ, eventually_nhdsNE_eventually_nhds_iff.2 e] with z hz h
    exact hz.congr_of_eventuallyEq (.symm h)
  · exact continuousAt_iff_punctured_nhds.2 <| .congr' e <|
      Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hφ <|
        (((hB.tendsto w).add_const ‖φ w‖).mono_left nhdsWithin_le_nhds).isBoundedUnder_le.mono_le
          (.of_forall fun z => norm_sub_le_of_le (hb z) le_rfl)

theorem exists_polynomial [Infinite k] (j : k →+* ℂ) (N : ℕ) {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ)
    (h : Tendsto (fun z => ψ z * z⁻¹ ^ N) (Bornology.cobounded ℂ) (𝓝 0))
    (hk : ∀ᶠ z in cofinite, ∃ w, j w = ψ (j z)) : ∃ P : k[X], ∀ z, ψ z = P.eval₂ j z := by
  induction N generalizing ψ with
  | zero => exact ⟨0, fun z => hψ.apply_eq_of_tendsto_cocompact z (by simpa [Metric.cobounded_eq_cocompact] using h)⟩
  | succ N ih =>
    obtain ⟨u, v, huv⟩ := hk.exists
    refine (ih (ψ := dslope ψ (j u)) ?_ ?_ ?_).imp' (fun P => C v + (X - C u) * P) fun P hP z => ?_
    · exact differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hψ.differentiableOn)
    · have := (h.sub ((tendsto_inv₀_cobounded.pow (N + 1)).const_mul (ψ (j u)))).div
        ((tendsto_inv₀_cobounded.const_mul (j u)).const_sub 1) (by simp)
      refine (this.congr' ?_).mono_right (by simp)
      filter_upwards [Bornology.eventually_ne_cobounded 0, Bornology.eventually_ne_cobounded (j u)] with z h₀ hu
      rw [dslope_of_ne _ hu, slope_def_field, Pi.div_apply, pow_succ]
      field_simp
    · filter_upwards [hk, eventually_cofinite_ne u] with z ⟨w, hw⟩ hz
      exact ⟨(w - v) / (z - u), by simp [dslope_of_ne _ (j.injective.ne hz), slope_def_field, hw, huv]⟩
    · simpa [← hP, huv, sub_eq_iff_eq_add'] using (sub_smul_dslope ψ (j u) z).symm

end Liouville

variable [Algebra k[X] Ω]

theorem Point.hom_aeval (p : Point k Ω) (m : k[X][X]) (f : integralClosure k[X] Ω) :
    p.hom (aeval f m) = m.eval₂ (eval₂RingHom p.const p.coord) (p.hom f) :=
  (hom_eval₂ ..).trans (congrArg (m.eval₂ · _) (RingHom.ext p.hom_algebraMap))

theorem eventually_hom_ne_zero [IsAlgClosed k] {f : integralClosure k[X] Ω} (hf : f ≠ 0) :
    ∀ᶠ T : Finset k in atTop, ∀ p : Point k Ω, p.coord ∉ p.const '' T → p.hom f ≠ 0 := by
  classical
  obtain ⟨P, hP, g, e⟩ := (integralClosure.isIntegral f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hf)
  filter_upwards [eventually_ge_atTop P.roots.toFinset] with T hT p hp h
  have : p.coord ∈ (P.map p.const).roots := by rw [mem_roots_map hP, ← p.hom_algebraMap, e, map_mul, h, zero_mul]
  rw [(IsAlgClosed.splits P).roots_map, Multiset.mem_map] at this
  exact hp (this.imp fun z hz => ⟨hT (Multiset.mem_toFinset.2 hz.1), hz.2⟩)

theorem exists_eq_of_continuous_branch [IsAlgClosed k] [CharZero k] [FaithfulSMul k[X] Ω] (j : k →+* ℂ)
    (x : ℂ → Point k Ω) (hx : ∀ z, (x z).const = j ∧ (x z).coord = z) (f : integralClosure k[X] Ω)
    (hf : ∀ᶠ w in cofinite, ContinuousAt (fun z => (x z).hom f) w) : ∃ P : k[X], f = algebraMap _ _ P := by
  have ne {g} (hg : g ≠ 0) : ∀ᶠ z in cofinite, (x z).hom g ≠ 0 := by
    obtain ⟨T, hT⟩ := (eventually_hom_ne_zero hg).exists
    exact (T.finite_toSet.image j).eventually_cofinite_notMem.mono fun z hz => hT _ (by simpa only [hx] using hz)
  let m := minpoly k[X] f.1
  have hm : m.Monic := minpoly.monic f.2
  have root (z : ℂ) : m.eval₂ (eval₂RingHom j z) ((x z).hom f) = 0 := by
    have : aeval f m = 0 := Subtype.ext ((aeval_algebraMap_apply Ω f m).symm.trans (minpoly.aeval _ f.1))
    simpa only [hx, this, map_zero] using ((x z).hom_aeval m f).symm
  have simple : aeval f m.derivative ≠ 0 := fun h =>
    (minpoly.natDegree_pos f.2).ne' <| derivative_eq_zero.1 <| dvd_derivative_iff.1 <|
      minpoly.isIntegrallyClosed_dvd f.2 (by simpa using congrArg Subtype.val h)
  obtain ⟨s, A, hA⟩ := Point.exists_bound f
  replace hA (z : ℂ) := hA (x z)
  simp only [hx, ← eval_map] at hA
  obtain ⟨ψ, hψ, e⟩ := Liouville.exists_entire hA (by fun_prop) <| (hf.and (ne simple)).mono fun w h =>
    Liouville.differentiableAt_of_isRoot j m h.1 root (by simpa only [Point.hom_aeval, hx] using h.2)
  have growth (P : ℂ[X]) : ∀ᶠ N : ℕ in atTop, (‖P.eval ·‖) =o[Bornology.cobounded ℂ] (· ^ N) := by
    filter_upwards [eventually_gt_atTop P.natDegree] with N hN
    simpa using isLittleO_cobounded_of_degree_lt (P := P) (Q := X ^ N) (degree_lt_degree (by simpa))
  obtain ⟨N, hN, h₁⟩ := ((s.eventually_all.2 fun i _ => growth ((A i).map j)).and (growth 1)).exists
  have small : ψ =o[Bornology.cobounded ℂ] (· ^ N) :=
    (Asymptotics.IsBigO.of_norm_eventuallyLE ((e.filter_mono (Bornology.le_cofinite ℂ)).mono
      fun z h => by simpa [← h] using hA z)).trans_isLittleO ((Asymptotics.IsLittleO.sum hN).add h₁)
  refine (Liouville.exists_polynomial j N hψ (by simpa [div_eq_mul_inv] using small.tendsto_div_nhds_zero) ?_).imp
    fun P hP => by_contra fun h => ?_
  · filter_upwards [j.injective.tendsto_cofinite.eventually e] with z hz
    refine (IsAlgClosed.splits _).mem_range_of_isRoot (i := j) (hm.map (evalRingHom z)).ne_zero ?_
    rw [IsRoot, Polynomial.map_map, eval_map, ← hz, ← root (j z)]
    congr 1
    ext <;> simp
  · obtain ⟨z, hz, h⟩ := (e.and (ne (sub_ne_zero.2 h))).exists
    exact h (by simpa [Point.hom_algebraMap, hx, hP, sub_eq_zero] using hz)

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [CharZero k]

theorem Point.exists_joins {Z : Set ℂ} (hZ : Z.Countable) (p : Point k Ω) (hp : p.coord ∉ Z) {z : ℂ} (hz : z ∉ Z) :
    ∃ q, q.coord = z ∧ Joins p.const Z p q := by
  obtain ⟨ℓ, hℓ⟩ := (hZ.isPathConnected_compl_of_one_lt_rank (by simp)).joinedIn _ hp z hz
  obtain ⟨q, hq⟩ := exists_follows (js := fun _ => p.const) (by fun_prop) ℓ.continuous p (by simp)
  exact ⟨q, hq.target.2.trans ℓ.target, joins_iff.2 ⟨ℓ, hℓ, hq⟩⟩

theorem UnramifiedOff.exists_joins {r : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] {S : Fin r → k} {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G}
    (hμ : UnramifiedOff S μ) {j : k →+* ℂ} {Z : Set ℂ} (hZ : Z.Countable) {p q : Point k Ω} (hp : p.coord ∉ Z)
    (hq : q.coord ∉ Z) (h : Joins j (Set.range (j ∘ S)) p q) :
    ∃ γ : Ω ≃ₐ[RatFunc k] Ω, μ γ = 1 ∧ Joins j Z (γ • p) q := by
  obtain ⟨ℓ, hℓ, h⟩ := joins_iff.1 h
  lift ℓ to C(I, ℂ) using h.continuous
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff_ball.1 (ContinuousMap.eventually_mapsTo (f := ℓ) isCompact_univ
    (Set.finite_range (j ∘ S)).isClosed.isOpen_compl fun u _ => hℓ u)
  obtain ⟨ℓ', hball, h₀, h₁, hℓ'⟩ := Liouville.exists_near_avoiding hZ ℓ (h.source.2 ▸ hp) (h.target.2 ▸ hq)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨q', h'⟩ := exists_follows (js := fun _ => j) (by fun_prop) ℓ'.continuous p (h₀ ▸ h.source)
  obtain ⟨γ, rfl⟩ := Point.exists_smul_eq (p := q) (q := q') (by simp [h.target, h'.target])
    (by simp [h.target, h'.target, h₁])
  have := hμ.square (js := fun _ => j) (γ := γ) (fun s u => ℓ u + s.1 • (ℓ' u - ℓ u)) (by fun_prop)
    (fun s u => near _ ((convex_ball ℓ ε).add_smul_sub_mem (Metric.mem_ball_self hε) hball s.2) (Set.mem_univ u))
    ⟨.refl p, by simp [h.source, h₀]⟩ ⟨.refl q, by simp [h.target, h₁]⟩ (by simpa using h) (by simpa using h')
  exact ⟨γ⁻¹, by simpa, joins_iff.2 ⟨ℓ', hℓ', by simpa using h'.smul γ⁻¹⟩⟩

variable [IsAlgClosed k]

theorem exists_eq_of_fixed {Z : Set ℂ} (hZ : Z.Finite) (p : Point k Ω) (hp : p.coord ∉ Z) (f : integralClosure k[X] Ω)
    (hf : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, Joins p.const Z (γ • p) p → γ • f = f) : ∃ P : k[X], f = algebraMap _ _ P := by
  have : FaithfulSMul k[X] Ω := .of_field_isFractionRing k[X] Ω (RatFunc k) Ω
  have (z : ℂ) : ∃ x : Point k Ω, (x.const = p.const ∧ x.coord = z) ∧ (z ∉ Z → Joins p.const Z p x) := by
    by_cases hz : z ∈ Z
    · simpa [hz] using exists_point Ω p.const z
    · exact (p.exists_joins hZ.countable hp hz).imp fun x h => ⟨⟨h.2.target_mem.1, h.1⟩, fun _ => h.2⟩
  choose x hx joins using this
  have value {y} (h : Joins p.const Z p y) : y.hom f = (x y.coord).hom f := by
    obtain ⟨γ, hγ⟩ := Point.exists_smul_eq (h.target_mem.1.trans (hx _).1.symm) (hx y.coord).2.symm
    rw [← hγ, Point.smul_hom, inv_smul_eq_iff.2 (hf γ ((h.smul γ).trans (hγ ▸ (joins _ h.target_mem.2).symm))).symm]
  refine exists_eq_of_continuous_branch _ x hx f (hZ.eventually_cofinite_notMem.mono fun w hw =>
    continuousAt_iff_ultrafilter.2 fun U hU => ?_)
  let H (z : ℂ) (u : I) := w + u.1 • (z - w)
  have near : ∀ᶠ z in 𝓝 w, ∀ y, Follows (fun _ => (x w).const) (H z) (x w) y → y.hom f = (x z).hom f := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hZ.isClosed.compl_mem_nhds hw)
    filter_upwards [Metric.ball_mem_nhds w hε] with z hz y hy
    rw [← show y.coord = z by simp [hy.target.2, H]]
    exact value ((joins w hw).trans (joins_iff.2
      ⟨H z, fun u => h ((convex_ball w ε).add_smul_sub_mem (Metric.mem_ball_self hε) hz u.2), (hx w).1 ▸ hy⟩))
  choose y hy using fun z => exists_follows (js := fun _ => (x w).const) (ℓ := H z) (by fun_prop) (by fun_prop)
    (x w) (by simp [H, hx])
  obtain ⟨q, hq, h⟩ := exists_follows_limit hU H (by fun_prop) (fun _ => x w) y continuous_const (.of_forall hy)
  rw [← near.self_of_nhds q h]
  exact (((Point.continuous_hom f).tendsto q).comp hq).congr' (hU (near.mono fun z h => h _ (hy z)))

theorem exists_unramifiedOff (f : integralClosure k[X] Ω) :
    ∃ (G : ProfiniteGrp.{0}) (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G) (r : ℕ) (S : Fin r → k),
      UnramifiedOff S μ ∧ ∀ γ, μ γ = 1 → γ • f = f := by
  have : IsGalois (RatFunc k) Ω := {}
  let A := MulAction.stabilizer (Ω ≃ₐ[RatFunc k] Ω) f
  have hA : IsOpen (A : Set (Ω ≃ₐ[RatFunc k] Ω)) := (isLocallyConstant_smul f).isOpen_fiber f
  have := A.quotient_finite_of_isOpen hA
  have := A.finiteIndex_of_finite_quotient
  have := QuotientGroup.discreteTopology (A.normalCore.isOpen_of_isClosed_of_finiteIndex
    (A.normalCore_isClosed (A.isClosed_of_isOpen hA)))
  have orbit := (isLocallyConstant_smul f).range_finite
  obtain ⟨T, hT⟩ := (orbit.eventually_all.2 fun g _ => eventually_imp_distrib_left.2 fun h : g ≠ f =>
    eventually_hom_ne_zero (sub_ne_zero.2 h)).exists
  obtain ⟨r, S, -, hS⟩ := T.finite_toSet.fin_param
  refine ⟨.of (_ ⧸ A.normalCore), ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩, r, S,
    fun p hp γ hγ => (QuotientGroup.eq_one_iff γ).2 fun δ => by_contra fun h => ?_,
    fun γ h => A.normalCore_le ((QuotientGroup.eq_one_iff γ).1 h)⟩
  refine hT _ ⟨δ * γ * δ⁻¹, rfl⟩ h (δ • p) (by simpa [← hS] using hp) ?_
  rw [map_sub, sub_eq_zero]
  simpa [mul_smul] using congr(Point.hom $hγ.symm (γ • δ⁻¹ • f))

theorem dense_monodromy {Z : Set ℂ} (hZ : Z.Countable) (p : Point k Ω) (hp : p.coord ∉ Z) :
    Dense {γ : Ω ≃ₐ[RatFunc k] Ω | Joins p.const Z (γ • p) p} := by
  have : IsGalois (RatFunc k) Ω := {}
  have : FaithfulSMul k[X] Ω := .of_field_isFractionRing k[X] Ω (RatFunc k) Ω
  let M : Subgroup (Ω ≃ₐ[RatFunc k] Ω) :=
    { carrier := {γ | Joins p.const Z (γ • p) p}
      one_mem' := JoinedIn.refl (x := p) ⟨rfl, hp⟩
      mul_mem' {γ _} hγ hδ := (Joins.smul γ hδ).trans hγ
      inv_mem' {γ} hγ := by simpa using (Joins.smul γ⁻¹ hγ).symm }
  have key (f : integralClosure k[X] Ω) (hf : ∀ γ ∈ M, γ • f = f) : ∃ P : k[X], f = algebraMap _ _ P := by
    obtain ⟨G, μ, r, S, hμ, fixed⟩ := exists_unramifiedOff f
    have hS := Set.finite_range (p.const ∘ S)
    obtain ⟨z, hz⟩ := ((hZ.union hS.countable).dense_compl ℂ).nonempty
    obtain ⟨q, rfl, hq⟩ := p.exists_joins hZ hp (not_or.1 hz).1
    refine exists_eq_of_fixed hS q (not_or.1 hz).2 f fun γ hγ => ?_
    rw [hq.target_mem.1] at hγ
    obtain ⟨δ, hδ, h⟩ := hμ.exists_joins hZ (by simpa using hq.target_mem.2) hq.target_mem.2 hγ
    exact MulAction.injective δ ((hf (δ * γ) (((hq.smul _).trans h).trans hq.symm)).trans (fixed δ hδ).symm)
  refine fun γ => (InfiniteGalois.fixingSubgroup_fixedField ⟨M.topologicalClosure, isClosed_closure⟩).le
    fun ⟨x, hx⟩ => ?_
  obtain ⟨d, hd, hint⟩ := ((IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) Ω).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨P, hP⟩ := key ⟨_, hint⟩ fun δ hδ =>
    Subtype.ext ((smul_comm δ d x).trans (congrArg _ (hx ⟨δ, subset_closure hδ⟩)))
  replace hP : d • x = algebraMap _ _ P := congrArg Subtype.val hP
  exact (smul_right_inj hd).1 (show d • γ • x = d • x by rw [← smul_comm γ d x, hP, smul_algebraMap])

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
