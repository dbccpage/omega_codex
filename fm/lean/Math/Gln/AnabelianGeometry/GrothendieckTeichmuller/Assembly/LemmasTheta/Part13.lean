import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part03
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
theorem exists_finite_eventually_eval_add_eval_mul_ne_zero (A B : ℂ[X]) (h : A ≠ 0 ∨ B ≠ 0) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ t ∉ Z,
    ∀ᶠ w : ℂ × ℂ in 𝓝 (t, 0), w.2 ≠ 0 → A.eval w.1 + B.eval w.1 * w.2 ≠ 0 := by
  have cA := A.continuous
  have cB := B.continuous
  by_cases hA : A = 0
  · refine ⟨_, finite_setOfPred_isRoot (h.resolve_left (not_not.2 hA)), fun t ht => ?_⟩
    have c : Continuous fun w : ℂ × ℂ => B.eval w.1 := by fun_prop
    filter_upwards [(c.continuousAt (x := (t, 0))).eventually_ne (y := 0) ht] with w h1 h2
    simpa [hA] using ⟨h1, h2⟩
  · refine ⟨_, finite_setOfPred_isRoot hA, fun t ht => ?_⟩
    have c : Continuous fun w : ℂ × ℂ => A.eval w.1 + B.eval w.1 * w.2 := by fun_prop
    filter_upwards [(c.continuousAt (x := (t, 0))).eventually_ne (y := 0) (by simpa using ht)] with w h1 _
    exact h1
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ}
theorem exists_finite_eventually_fv_tb_ne_zero (g : Option K[X]) (h : SurfaceForm₂ K) (z : ℂ × ℂ) (hz : fv ι h z ≠ 0) :
    ∃ Z : Set ℂ, Z.Finite ∧ ∀ t ∉ Z,
    ∀ᶠ w : ℂ × ℂ in 𝓝 (t, 0), w.2 ≠ 0 → fv ι h (tb ι g w.1 w.2) ≠ 0 := by
  set B : ℂ[X] := C (ι h.1) * X + C (ι h.2.1) with hB
  have e : ∀ z, fv ι h z = B.eval z.1 * z.2 + (h.2.2.map ι).eval z.1 := fun z => by
    simp [fv, hB, eval_map]
  clear_value B
  cases g with
  | none =>
    obtain ⟨Z, hZ, H⟩ := exists_finite_eventually_eval_add_eval_mul_ne_zero B (h.2.2.map ι) (by
      by_contra! c
      exact hz (by rw [e, c.1, c.2]; simp))
    refine ⟨Z, hZ, fun t ht => (H t ht).mono fun w h1 h2 h3 => h1 h2 ?_⟩
    rw [e] at h3
    simp only [tb, Option.elim] at h3
    field_simp at h3
    linear_combination h3
  | some g =>
    obtain ⟨Z, hZ, H⟩ := exists_finite_eventually_eval_add_eval_mul_ne_zero (B * g.map ι + h.2.2.map ι) B (by
      by_contra! c
      have := c.1
      rw [c.2, zero_mul, zero_add] at this
      exact hz (by rw [e, c.2, this]; simp))
    refine ⟨Z, hZ, fun t ht => (H t ht).mono fun w h1 h2 h3 => h1 h2 ?_⟩
    rw [e] at h3
    simp only [tb, Option.elim] at h3
    rw [eval_add, eval_mul, eval_map ι (p := g)]
    linear_combination h3
def puncturedDiscsInSurface (D : ClosedPlaneData K d f) (ι : K →+* ℂ) (g : Option K[X]) (w : ℂ × ℝ) : Prop := 0 < w.2 ∧
  ∀ᶠ t' in 𝓝 w.1, ∀ η, η ≠ 0 → ‖η‖ ≤ w.2 → ∀ h ∈ D.SurfaceFormSet, fv ι h (tb ι g t' η) ≠ 0
theorem exists_finite_puncturedDiscsInSurface (g : Option K[X]) (z : FormSurface ι D.SurfaceFormSet) :
    ∃ Z : Set ℂ, Z.Finite ∧ ∀ t ∉ Z, ∃ ε, puncturedDiscsInSurface D ι g (t, ε) := by
  have fin : D.SurfaceFormSet.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  choose! Z hZ H using fun h (hh : h ∈ D.SurfaceFormSet) => exists_finite_eventually_fv_tb_ne_zero g h z.1 (z.2 h hh)
  refine ⟨⋃ h ∈ D.SurfaceFormSet, Z h, fin.biUnion hZ, fun t ht => ?_⟩
  have := fin.eventually_all.2 fun h hh => H h hh t fun c => ht (Set.mem_biUnion hh c)
  rw [nhds_prod_eq, eventually_prod_iff] at this
  obtain ⟨p, hp, q, hq, H⟩ := this
  obtain ⟨ε, h1, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hq
  exact ⟨ε, h1, hp.mono fun t' h3 η h4 h5 h hh => H h3 (h2 (by simpa using h5)) h hh h4⟩
theorem convex_puncturedDiscsInSurface_radii (g : Option K[X]) (t : ℂ) : Convex ℝ {ε | puncturedDiscsInSurface D ι g (t, ε)} :=
  Set.OrdConnected.convex ⟨fun _ h1 _ h2 _ h3 => ⟨lt_of_lt_of_le h1.1 h3.1,
    h2.2.mono fun _ h η h4 h5 => h η h4 (le_trans h5 h3.2)⟩⟩
theorem eventually_puncturedDiscsInSurface {g : Option K[X]} {t : ℂ} {ε : ℝ} (h : puncturedDiscsInSurface D ι g (t, ε)) :
    ∀ᶠ t' in 𝓝 t, puncturedDiscsInSurface D ι g (t', ε) := h.2.eventually_nhds.mono fun _ h' => ⟨h.1, h'⟩
theorem exists_section_puncturedDiscsInSurface (g : Option K[X]) {I : Type} [Finite I] (c : PlaneConfiguration I)
    (h : ∀ t : PuncturedLine c, ∃ ε, puncturedDiscsInSurface D ι g (t.1, ε)) :
    ∃ s : C(PuncturedLine c, {w // puncturedDiscsInSurface D ι g w}), (∀ t, (s t).1.1 = t.1) ∧ ∀ w, ∃ t, Joined w (s t) := by
  obtain ⟨e, he⟩ := exists_continuous_forall_mem_convex_of_local_const (X := PuncturedLine c)
    (t := fun x => {ε | puncturedDiscsInSurface D ι g (x.1, ε)}) (fun x => convex_puncturedDiscsInSurface_radii g x.1) fun x =>
      (h x).imp fun ε hε => continuous_subtype_val.continuousAt.eventually (eventually_puncturedDiscsInSurface hε)
  refine ⟨⟨fun t => ⟨(t.1, e t), he t⟩, by fun_prop⟩, fun _ => rfl, ?_⟩
  rintro ⟨⟨t, ε⟩, hw⟩
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_puncturedDiscsInSurface hw)
  obtain ⟨t', h1, h2⟩ := (infinite_of_mem_nhds t (Metric.ball_mem_nhds t hr)).exists_notMem_finite
    (Set.finite_range c.1)
  refine ⟨⟨t', h2⟩, ?_⟩
  have j1 : JoinedIn {w | puncturedDiscsInSurface D ι g w} (t, ε) (t', ε) :=
    ((((convex_ball t r).isPathConnected ⟨_, h1⟩).joinedIn t (Metric.mem_ball_self hr) t' h1).map
      (f := fun x => (x, ε)) (by fun_prop)).mono (by rintro _ ⟨x, hx, rfl⟩; exact H x hx)
  have j2 : JoinedIn {w | puncturedDiscsInSurface D ι g w} (t', ε) (t', e ⟨t', h2⟩) :=
    ((((convex_puncturedDiscsInSurface_radii g t').isPathConnected ⟨_, H _ h1⟩).joinedIn ε (H _ h1) _ (he ⟨t', h2⟩)).map
      (f := fun x => (t', x)) (by fun_prop)).mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  exact (j1.trans j2).joined_subtype
theorem exists_circle_family_puncturedDiscsInSurface (g : Option K[X]) : ∃ F : C(unitInterval × {w // puncturedDiscsInSurface D ι g w}, FormSurface ι D.SurfaceFormSet),
    ∀ s w, (F (s, w)).1 = tb ι g w.1.1 (w.1.2 * unitCirclePoint₂ s) := by
  have ne : ∀ x : unitInterval × {w // puncturedDiscsInSurface D ι g w}, (x.2.1.2 : ℂ) * unitCirclePoint₂ x.1 ≠ 0 := fun x =>
    mul_ne_zero (by exact_mod_cast x.2.2.1.ne') (unitCirclePoint_ne_zero₂ _)
  refine ⟨⟨fun x => ⟨tb ι g x.2.1.1 (x.2.1.2 * unitCirclePoint₂ x.1), x.2.2.2.self_of_nhds _ (ne x) (by
    simp [norm_unitCirclePoint_eq_one₂, abs_of_pos x.2.2.1])⟩, Continuous.subtype_mk ?_ _⟩, fun _ _ => rfl⟩
  cases g with
  | none => exact Continuous.prodMk (by fun_prop) (Continuous.inv₀ (by fun_prop) ne)
  | some g =>
    have := g.continuous_eval₂ ι
    simp only [tb, Option.elim]; fun_prop
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
