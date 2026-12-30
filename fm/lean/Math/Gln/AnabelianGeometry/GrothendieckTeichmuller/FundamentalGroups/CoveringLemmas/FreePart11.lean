import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

theorem discretePathClass_ext {X : Type} [TopologicalSpace X] {x y x' y' : X} (p : Path x y) (q : Path x' y')
    (h : ∀ s, p s = q s) : discretePathClass p = discretePathClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  exact congrArg discretePathClass (Path.ext (funext h))

theorem isConj_of_free_homotopy (homotopy_holds : HomotopyStatement) {Y : Type} [TopologicalSpace Y]
    (F : C(unitInterval × unitInterval, Y)) (hF : ∀ s, F (s, 0) = F (s, 1)) {u v : Y}
    (γ : Path u u) (δ : Path v v) (h0 : ∀ t, F (0, t) = γ t) (h1 : ∀ t, F (1, t) = δ t) :
    IsConj (discretePathClass γ) (discretePathClass δ) := by
  let H : γ.toContinuousMap.Homotopy δ.toContinuousMap := ⟨F, h0, h1⟩
  let p : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h := (homotopy_holds _ _ _ _ H 0 1).1 (discretePathClass p) ⟨p, rfl⟩
  rw [umap, umap, PathGroupoidUniversalGroup.lift_apply_ucls, PathGroupoidUniversalGroup.lift_apply_ucls, discretePathClass_ext (p.map _) δ (fun _ => rfl),
    discretePathClass_ext (p.map γ.toContinuousMap.continuous) γ (fun _ => rfl),
    discretePathClass_ext (H.evalAt 0) (H.evalAt 1) hF] at h
  exact isConj_iff.2 ⟨_, by rw [← h, mul_inv_cancel_right]⟩

theorem exists_circle_loop_isConj (homotopy_holds : HomotopyStatement) {I : Type} (a : PlaneConfiguration I) (z z' : ℂ) (ε : ℝ) (hε : 0 ≤ ε) (u : PuncturedLine a)
    (γ : Path u u) (hγ : Circ z γ)
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k, ‖a.1 k - (z + s * (z' - z))‖ ≠ (1 - s) * ‖u.1 - z‖ + s * ε) :
    ∃ (v : PuncturedLine a) (δ : Path v v), v.1 = z' + ε ∧ Circ z' δ ∧ IsConj (discretePathClass γ) (discretePathClass δ) := by
  let f : unitInterval × unitInterval → ℂ := fun w => z + (w.1 : ℝ) * (z' - z) +
    Complex.exp (2 * Real.pi * Complex.I * (w.2 : ℝ)) *
      ((((1 - w.1) * ‖u.1 - z‖ + w.1 * ε : ℝ) : ℂ) *
        Complex.exp ((((1 - w.1) * Complex.arg (u.1 - z) : ℝ) : ℂ) * Complex.I))
  have fc : Continuous f := by fun_prop
  have f0 : ∀ t, f (0, t) = (γ t).1 := fun t => by
    rw [hγ t]; simp [f]
  have fm : ∀ w, f w ∉ range a.1 := by
    rintro ⟨s, t⟩ ⟨k, hk⟩
    rcases eq_or_lt_of_le s.2.1 with e | e
    · obtain rfl : s = 0 := Subtype.ext e.symm
      exact (γ t).2 ⟨k, hk.trans (f0 t)⟩
    · refine h s e s.2.2 k ?_
      have e1 : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))‖ = 1 := by
        rw [← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)]; congr 2; push_cast; ring
      have e2 : 0 ≤ (1 - (s : ℝ)) * ‖u.1 - z‖ + s * ε := by
        have := sub_nonneg.2 s.2.2
        positivity
      rw [hk]
      simp only [f, add_sub_cancel_left, norm_mul, e1, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_of_nonneg e2, one_mul, mul_one]
  let F : C(unitInterval × unitInterval, PuncturedLine a) := ⟨fun w => ⟨f w, fm w⟩, fc.subtype_mk _⟩
  have hF : ∀ s, F (s, 0) = F (s, 1) := fun s => Subtype.ext (by
    change f _ = f _
    simp [f, Complex.exp_two_pi_mul_I])
  let δ : Path (F (1, 0)) (F (1, 0)) := ⟨⟨fun t => F (1, t), by fun_prop⟩, rfl, (hF 1).symm⟩
  refine ⟨F (1, 0), δ, ?_, fun t => ?_,
    isConj_of_free_homotopy homotopy_holds F hF γ δ (fun t => Subtype.ext (f0 t)) fun _ => rfl⟩
  · change f _ = _
    simp [f]
  · change f (1, t) = _ + _ * (f (1, 0) - _)
    simp [f]

theorem exists_upper_lower_semicircle_paths {I : Type} (a : PlaneConfiguration I) (z : ℂ) (ρ : ℝ) (u : PuncturedLine a) (hu : u.1 = z + ρ)
    (γ : Path u u) (hγ : Circ z γ) :
    ∃ (v : PuncturedLine a) (p : Path u v) (q : Path v u), v.1 = z - ρ ∧ discretePathClass γ = discretePathClass q * discretePathClass p ∧
      (∀ s, ‖(p s).1 - z‖ = |ρ| ∧ ∃ σ : ℝ, 0 ≤ σ ∧ (p s).1.im = z.im + σ * ρ) ∧
      (∀ s, ‖(q s).1 - z‖ = |ρ| ∧ ∃ σ : ℝ, 0 ≤ σ ∧ (q s).1.im = z.im - σ * ρ) := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (γ.extend t).1 = z + Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * ρ := fun t h0 h1 => by
    rw [γ.extend_apply ⟨h0, h1⟩, hγ, hu, add_sub_cancel_left]
    congr 3; push_cast; ring
  have k2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(γ.extend t).1 - z‖ = |ρ| ∧
      (γ.extend t).1.im = z.im + Real.sin (2 * Real.pi * t) * ρ := fun t h0 h1 => by
    rw [key t h0 h1, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.add_im,
      Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
    simp
  let p : Path u (γ.extend (1 / 2)) :=
    ⟨⟨fun s => γ.extend (s / 2), by fun_prop⟩, by simp, by simp⟩
  let q : Path (γ.extend (1 / 2)) u :=
    ⟨⟨fun s => γ.extend ((1 + s) / 2), by fun_prop⟩, by simp, by simp⟩
  have sn : ∀ s : unitInterval, 0 ≤ Real.sin (Real.pi * s) := fun s =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
  refine ⟨_, p, q, ?_, ?_, fun s => ?_, fun s => ?_⟩
  · rw [key _ (by norm_num) (by norm_num), show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      Complex.exp_pi_mul_I]; ring
  · rw [← ucls_path_trans]
    refine discretePathClass_ext _ _ fun s => ?_
    rw [Path.trans_apply, ← γ.extend_extends']
    split_ifs
    · change _ = γ.extend (2 * s / 2)
      congr 1; ring
    · change _ = γ.extend ((1 + (2 * s - 1)) / 2)
      congr 1; ring
  · have := k2 (s / 2) (by linarith [s.2.1]) (by linarith [s.2.2])
    refine ⟨this.1, _, sn s, this.2.trans ?_⟩
    congr 3; ring
  · have := k2 ((1 + s) / 2) (by linarith [s.2.1]) (by linarith [s.2.2])
    refine ⟨this.1, _, sn s, this.2.trans ?_⟩
    rw [show 2 * Real.pi * ((1 + s) / 2) = Real.pi * s + Real.pi by ring, Real.sin_add_pi]; ring

theorem lex_lt_lex_iff (z w : ℂ) : lx z < lx w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im) :=
  Prod.Lex.toLex_lt_toLex

theorem prefixWord_congr {I : Type} [Finite I] (a : PlaneConfiguration I) (z w : ℂ)
    (h : ∀ k, lx (a.1 k) < lx z ↔ lx (a.1 k) < lx w) : xp a z = xp a w := by
  simp only [xp, h]

theorem prefixWord_eq_one {I : Type} [Finite I] (a : PlaneConfiguration I) (z : ℂ)
    (h : ∀ k, ¬ lx (a.1 k) < lx z) : xp a z = 1 := by
  simp [xp, h]

theorem isConj_prefixWord_inv_mul {I : Type} [Finite I] (a : PlaneConfiguration I) (z w : ℂ) (i : I)
    (h : ∀ k, k ≠ i → (lx (a.1 k) < lx z ↔ lx (a.1 k) < lx w)) (h1 : ¬ lx (a.1 i) < lx z)
    (h2 : lx (a.1 i) < lx w) : IsConj (FreeGroup.of i) ((xp a z)⁻¹ * xp a w) := by
  have nd : (List.ofFn (rk (Finite.equivFin I) a).symm).Nodup :=
    List.nodup_ofFn.2 (Equiv.injective _)
  have me : i ∈ List.ofFn (rk (Finite.equivFin I) a).symm :=
    List.mem_ofFn.2 ((Equiv.surjective _) i)
  obtain ⟨A, B, e⟩ := List.append_of_mem me
  unfold xp
  rw [e] at nd ⊢
  have nd' := (List.nodup_cons.1 (List.nodup_middle.1 nd)).1
  rw [List.mem_append, not_or] at nd'
  have c : ∀ L : List I, i ∉ L → L.filter (fun k => decide (lx (a.1 k) < lx z)) =
      L.filter (fun k => decide (lx (a.1 k) < lx w)) := fun L hL =>
    List.filter_congr fun k hk => by simp only [h k (fun e => hL (e ▸ hk))]
  rw [List.filter_append, List.filter_append, List.filter_cons_of_neg (by simpa using h1),
    List.filter_cons_of_pos (by simpa using h2), c A nd'.1, c B nd'.2]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  exact isConj_iff.2 ⟨(((B.filter fun k => decide (lx (a.1 k) < lx w)).map FreeGroup.of).prod)⁻¹,
    by group⟩

theorem eventually_lex_lt_iff {I : Type} [Finite I] (a : PlaneConfiguration I) (p : PuncturedLine a) : ∀ᶠ q in 𝓝 p, ∀ k,
    ((a.1 k).re ≠ p.1.re ∨ q.1.re = p.1.re) → (lx (a.1 k) < lx q.1 ↔ lx (a.1 k) < lx p.1) := by
  have cr : Continuous fun q : PuncturedLine a => q.1.re := by fun_prop
  have ci : Continuous fun q : PuncturedLine a => q.1.im := by fun_prop
  refine eventually_all.2 fun k => ?_
  simp only [lex_lt_lex_iff]
  rcases lt_trichotomy (a.1 k).re p.1.re with h | h | h
  · filter_upwards [(cr.tendsto p).eventually (lt_mem_nhds h)] with q hq _
    simp [h, hq]
  · rcases lt_trichotomy (a.1 k).im p.1.im with g | g | g
    · filter_upwards [(ci.tendsto p).eventually (lt_mem_nhds g)] with q hq e
      simp [e.resolve_left (not_not.2 h), g, hq]
    · exact (p.2 ⟨k, Complex.ext h g⟩).elim
    · filter_upwards [(ci.tendsto p).eventually (gt_mem_nhds g)] with q hq e
      simp [e.resolve_left (not_not.2 h), g.not_gt, hq.not_gt]
  · filter_upwards [(cr.tendsto p).eventually (gt_mem_nhds h)] with q hq _
    simp [h.not_gt, hq.not_gt, h.ne', hq.ne']

theorem freeWord_path_eq_of_halfPlane (hFrC : FrC) (hHol : Hol) {I : Type} [Finite I] (a : PlaneConfiguration I) {u v : PuncturedLine a}
    (γ : Path u v) (x : ℝ) (X : FreeGroup I) (h1 : ∀ s, (γ s).1.re = x → xp a (γ s).1 = X)
    (h2 : ∀ s, (γ s).1.re ≠ x → ∀ k, (a.1 k).re ≠ (γ s).1.re) :
    fw a (discretePathClass γ) = (if v.1.re < x then (xp a v.1)⁻¹ * X else 1) *
      (if u.1.re < x then (xp a u.1)⁻¹ * X else 1)⁻¹ := by
  have H := (hHol _ _ _ (hFrC I a) u v γ).2
    (fun s => if (γ s).1.re < x then (xp a (γ s).1)⁻¹ * X else 1) (fun t => ?_)
  · simpa only [Path.source, Path.target, fw] using H
  have cr : Continuous fun s => (γ s).1.re := by fun_prop
  have L := (γ.continuous.tendsto t).eventually (eventually_lex_lt_iff a (γ t))
  rcases lt_trichotomy (γ t).1.re x with h | h | h
  · filter_upwards [L, (cr.tendsto t).eventually (gt_mem_nhds h)] with s l hs
    have := prefixWord_congr a _ _ fun k => l k (Or.inl (h2 t h.ne k))
    simp [auxCountIdentity, this, h, hs]
  · filter_upwards [L] with s l
    rcases lt_trichotomy (γ s).1.re x with g | g | g
    · simp [auxCountIdentity, lex_lt_lex_iff, h, g, h1 t h]
    · simp [auxCountIdentity, h, g, h1 t h, h1 s g]
    · simp [auxCountIdentity, lex_lt_lex_iff, h, g.not_gt, g.ne']
  · filter_upwards [L, (cr.tendsto t).eventually (lt_mem_nhds h)] with s l hs
    have := prefixWord_congr a _ _ fun k => l k (Or.inl (h2 t h.ne' k))
    simp [auxCountIdentity, this, h.not_gt, hs.not_gt]

end PadicSections.GrothendieckTeichmullerTheory.T
