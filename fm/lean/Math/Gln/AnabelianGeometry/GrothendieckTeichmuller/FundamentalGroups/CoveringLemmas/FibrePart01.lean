import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FibrePart02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem homeomorph_mem_range_iff {J : Type} (φ : ℂ ≃ₜ ℂ) (A B : J → ℂ) (h : ∀ j, φ (A j) = B j) (w : ℂ) :
    φ w ∈ Set.range B ↔ w ∈ Set.range A :=
  ⟨fun ⟨j, e⟩ => ⟨j, φ.injective ((h j).trans e)⟩, fun ⟨j, e⟩ => ⟨j, e ▸ (h j).symm⟩⟩

theorem exists_fibre_path_class (completionFactA : Cnn) {Z J : Type} [TopologicalSpace Z] [Finite J] (a : C(Z, PlaneConfiguration J))
    (v w : PuncturedLineFamily a) (h : v.1.1 = w.1.1) : ∃ k ∈ DiscretePathClasses v w, umap (PuncturedLineFamily.pr a) k = 1 := by
  obtain ⟨⟨z, v⟩, hv⟩ := v
  obtain ⟨⟨z', w⟩, hw⟩ := w
  obtain rfl : z = z' := h
  have := ((completionFactA J).2.2.2.2 (a z)).1
  let p : Path (⟨v, hv⟩ : PuncturedLine (a z)) ⟨w, hw⟩ := PathConnectedSpace.somePath _ _
  refine ⟨discretePathClass (p.map (PuncturedLineFamily.fib a z).continuous), ⟨_, rfl⟩, ?_⟩
  rw [discretePathMap_pathClass]
  exact discretePathClass_eq_one_of_const _ z fun _ => rfl

theorem exists_puncturedLine_le_norm {J : Type} [Finite J] (c : PlaneConfiguration J) (R : ℝ) : ∃ w : PuncturedLine c, R ≤ ‖w.1‖ := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun j => ‖c.1 j‖).bddAbove
  have n : ‖((|R| + |M| + 1 : ℝ) : ℂ)‖ = |R| + |M| + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨⟨((|R| + |M| + 1 : ℝ) : ℂ), fun ⟨j, e⟩ => ?_⟩, ?_⟩
  · have : ‖c.1 j‖ ≤ M := hM ⟨j, rfl⟩
    rw [e, n] at this
    linarith [abs_nonneg R, le_abs_self M]
  · rw [n]; linarith [abs_nonneg M, le_abs_self R]

theorem exists_path_in_fibre {Z J : Type} [TopologicalSpace Z] (a : C(Z, PlaneConfiguration J)) (z : Z)
    (f : unitInterval → PuncturedLineFamily a) (hf : Continuous f) (h : ∀ t, (f t).1.1 = z) :
    ∃ (x y : PuncturedLine (a z)) (p : Path x y), ∀ t, PuncturedLineFamily.fib a z (p t) = f t := by
  let g : C(unitInterval, PuncturedLine (a z)) := ⟨fun t => ⟨(f t).1.2, h t ▸ (f t).2⟩, by fun_prop⟩
  exact ⟨g 0, g 1, ⟨g, rfl, rfl⟩, fun t => Subtype.ext (Prod.ext (h t).symm rfl)⟩

theorem fibration_discrete_of (hTriv : Triv) (hFar : Far) (completionFactA : Cnn) (hUBas : UBas) (homotopy_holds : HomotopyStatement) (convex_holds : Cvx) :
    FibD := by
  intro Z J _ _ a
  refine ⟨?_, fun z u v => ⟨?_, ?_, ?_⟩⟩
  · rintro v w _ ⟨γ, rfl⟩
    obtain ⟨s, hs⟩ := hFar Z J a
    obtain ⟨k, hk, ek⟩ := exists_fibre_path_class completionFactA a v (s (PuncturedLineFamily.pr a v)) (hs _).1.symm
    obtain ⟨l, hl, el⟩ := exists_fibre_path_class completionFactA a (s (PuncturedLineFamily.pr a w)) w (hs _).1
    refine ⟨_, discretePathClasses_mul_mem hl (discretePathClasses_mul_mem ⟨γ.map s.continuous, rfl⟩ hk), ?_⟩
    rw [map_mul, map_mul, ek, el, one_mul, mul_one, discretePathMap_pathClass]
    exact discretePathClass_congr _ _ fun t => (hs _).1
  · rintro _ ⟨p, rfl⟩
    rw [discretePathMap_pathClass]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [discretePathMap_pathClass]
    exact discretePathClass_eq_one_of_const _ z fun _ => rfl
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [discretePathMap_pathClass, discretePathMap_pathClass] at h
    obtain ⟨H'⟩ := (hUBas _).2.1 _ _ _ _ h
    obtain ⟨H, h0, h1, h2, h3⟩ : ∃ H : C(unitInterval × unitInterval, PuncturedLineFamily a),
        (∀ t, H (0, t) = PuncturedLineFamily.fib a z (p t)) ∧ (∀ t, H (1, t) = PuncturedLineFamily.fib a z (q t)) ∧
        (∀ t, H (t, 0) = PuncturedLineFamily.fib a z u) ∧ ∀ t, H (t, 1) = PuncturedLineFamily.fib a z v :=
      ⟨H'.toHomotopy.toContinuousMap, H'.apply_zero, H'.apply_one, H'.source, H'.target⟩
    obtain ⟨Φ, R, hΦ, e0, e1, e2⟩ := hTriv J (a.comp ((PuncturedLineFamily.pr a).comp H))
    have e3 : ∀ b j, Φ b ((a z).1 j) = (a (H b).1.1).1 j := fun b j => by
      have : (H (0, 0)).1.1 = z := by rw [h0]; rfl
      rw [← this]; exact e1 b j
    have m : ∀ b w, w ∉ Set.range (a (H b).1.1).1 → (Φ b).symm w ∉ Set.range (a z).1 :=
      fun b w hw => by rw [← homeomorph_mem_range_iff (Φ b) _ _ (e3 b)]; simpa using hw
    obtain ⟨r, hr⟩ := exists_puncturedLine_le_norm (a z) R
    have := ((completionFactA J).2.2.2.2 (a z)).1
    let Θ : C({b // (H b).1.1 = z} × PuncturedLine (a z), PuncturedLine (a z)) :=
      ⟨fun w => ⟨(Φ w.1.1).symm w.2.1, m _ _ (by rw [w.1.2]; exact w.2.2)⟩,
        (hΦ.2.comp (f := fun w : {b // (H b).1.1 = z} × PuncturedLine (a z) => (w.1.1, w.2.1))
          (by fun_prop)).subtype_mk _⟩
    refine discretePathClass_eq_of_trivialization homotopy_holds Θ r (fun b => Subtype.ext ?_) (b0 := ⟨(0, 0), by rw [h0]; rfl⟩)
      (b1 := ⟨(0, 1), by rw [h0]; rfl⟩) (b2 := ⟨(1, 0), by rw [h1]; rfl⟩)
      (b3 := ⟨(1, 1), by rw [h1]; rfl⟩) (fun x => Subtype.ext ?_)
      ⟨⟨fun t => ⟨(0, t), by rw [h0]; rfl⟩, by fun_prop⟩, rfl, rfl⟩
      ⟨⟨fun t => ⟨(1, t), by rw [h1]; rfl⟩, by fun_prop⟩, rfl, rfl⟩
      ⟨⟨fun t => ⟨(t, 0), by rw [h2]; rfl⟩, by fun_prop⟩, rfl, rfl⟩
      ⟨⟨fun t => ⟨(t, 1), by rw [h3]; rfl⟩, by fun_prop⟩, rfl, rfl⟩ p q
      (PathConnectedSpace.somePath _ _) (fun b => ⟨(Φ b).symm (H b).1.2, m _ _ (H b).2⟩)
      ((hΦ.2.comp (f := fun b => (b, (H b).1.2)) (by fun_prop)).subtype_mk _)
      (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_)
      (fun t => Subtype.ext ?_)
    · exact (Φ b.1).symm_apply_eq.2 (e2 _ _ hr).symm
    · exact (Φ 0).symm_apply_eq.2 (e0 _).symm
    · exact congrArg (fun w : PuncturedLineFamily a => (Φ (1, t)).symm w.1.2) (h1 t).symm
    · exact congrArg (fun w : PuncturedLineFamily a => (Φ (t, 0)).symm w.1.2) (h2 t).symm
    · exact congrArg (fun w : PuncturedLineFamily a => (Φ (t, 1)).symm w.1.2) (h3 t).symm
    · exact congrArg (fun w : PuncturedLineFamily a => (Φ (0, t)).symm w.1.2) (h0 t).symm
  · rintro _ ⟨⟨γ, rfl⟩, h⟩
    rw [discretePathMap_pathClass, ← discretePathClass_refl_eq_one z] at h
    obtain ⟨H'⟩ := (hUBas _).2.1 z z _ _ h
    obtain ⟨H, h0, h1, h2, h3⟩ : ∃ H : C(unitInterval × unitInterval, Z),
        (∀ t, H (0, t) = (γ t).1.1) ∧ (∀ t, H (1, t) = z) ∧
        (∀ t, H (t, 0) = z) ∧ ∀ t, H (t, 1) = z :=
      ⟨H'.toHomotopy.toContinuousMap, H'.apply_zero, H'.apply_one, H'.source, H'.target⟩
    obtain ⟨Φ, R, hΦ, e0, e1, e2⟩ := hTriv J (a.comp H)
    have m : ∀ b : unitInterval × unitInterval,
        Φ b ((Φ (0, b.2)).symm (γ b.2).1.2) ∉ Set.range (a (H b)).1 := fun b hb => by
      have := (homeomorph_mem_range_iff (Φ (0, b.2)) _ _ (e1 _) _).2 ((homeomorph_mem_range_iff (Φ b) _ _ (e1 b) _).1 hb)
      rw [Homeomorph.apply_symm_apply, ContinuousMap.comp_apply, h0] at this
      exact (γ b.2).2 this
    obtain ⟨F, hF, f0, f1⟩ : ∃ F : unitInterval × unitInterval → PuncturedLineFamily a, Continuous F ∧
        (∀ b, (F b).1.1 = H b) ∧ ∀ t, γ t = F (0, t) := by
      refine ⟨fun b => ⟨(H b, _), m b⟩, (H.continuous.prodMk ?_).subtype_mk _, fun _ => rfl,
        fun t => Subtype.ext (Prod.ext (h0 t).symm (by simp))⟩
      exact hΦ.1.comp (f := fun b => (b, (Φ (0, b.2)).symm (γ b.2).1.2)) (continuous_id.prodMk
        (hΦ.2.comp (f := fun b : unitInterval × unitInterval => ((0, b.2), (γ b.2).1.2))
          (by fun_prop)))
    obtain ⟨x1, y1, p, hp⟩ := exists_path_in_fibre a z (fun t => F (1, t)) (by fun_prop)
      fun t => (f0 _).trans (h1 t)
    obtain ⟨x2, y2, q, hq⟩ := exists_path_in_fibre a z (fun t => F (t, 0)) (by fun_prop)
      fun t => (f0 _).trans (h2 t)
    obtain ⟨x3, y3, r, hr⟩ := exists_path_in_fibre a z (fun t => F (t, 1)) (by fun_prop)
      fun t => (f0 _).trans (h3 t)
    have i : Function.Injective (PuncturedLineFamily.fib a z) := fun _ _ e =>
      Subtype.ext (congrArg (fun w : PuncturedLineFamily a => w.1.2) e)
    obtain rfl : x2 = u := i (by rw [← q.source, hq, ← f1, γ.source])
    obtain rfl : x3 = v := i (by rw [← r.source, hr, ← f1, γ.target])
    obtain rfl : x1 = y2 := i (by rw [← p.source, hp, ← q.target, hq])
    obtain rfl : y1 = y3 := i (by rw [← p.target, hp, ← r.target, hr])
    refine ⟨_, discretePathClasses_mul_mem (discretePathClasses_inv_mem ⟨r, rfl⟩) (discretePathClasses_mul_mem ⟨p, rfl⟩ ⟨q, rfl⟩), ?_⟩
    rw [map_mul, map_mul, map_inv, discretePathMap_pathClass, discretePathMap_pathClass, discretePathMap_pathClass,
      discretePathClass_square_comm homotopy_holds F hF (p.map (PuncturedLineFamily.fib a z).continuous) (q.map (PuncturedLineFamily.fib a z).continuous)
        (r.map (PuncturedLineFamily.fib a z).continuous) γ hp hq hr f1, inv_mul_cancel_left]

end PadicSections.GrothendieckTeichmullerTheory.T
