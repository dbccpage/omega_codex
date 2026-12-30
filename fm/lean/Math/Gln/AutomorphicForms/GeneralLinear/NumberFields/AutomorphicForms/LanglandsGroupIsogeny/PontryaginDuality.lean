import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.OrbitProducts

open Filter Function MeasureTheory Set

noncomputable section
namespace GeneralLinearForms.Unique.DualP

theorem all (A : Cpt) (Y : Subgroup (A →* Circle)) (c : ∀ y ∈ Y, Continuous y) (s : ∀ a, (∀ y ∈ Y, y a = 1) → a = 1) (χ : A →* Circle) (k : Continuous χ) : χ ∈ Y := by
  by_contra n
  borelize A.G
  let μ : Measure A := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let F (y : Y) : C(A, ℂ) := ⟨fun a => y.1 a, continuous_subtype_val.comp (c _ y.2)⟩
  let B : StarSubalgebra ℂ C(A, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range F)
      star_mem' := by
        change Algebra.adjoin ℂ (range F) ≤ star (Algebra.adjoin ℂ (range F))
        refine Algebra.adjoin_le ?_
        rintro - ⟨y, rfl⟩
        exact Algebra.subset_adjoin ⟨y⁻¹, ContinuousMap.ext fun a => Circle.coe_inv_eq_conj _⟩ }
  have sp : Subalgebra.toSubmodule B.toSubalgebra = Submodule.span ℂ (range F) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans (fun x hx => Submonoid.closure_induction (fun _ => id) ⟨1, rfl⟩ ?_ hx) Submodule.subset_span
    rintro - - - - ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m * n, rfl⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B fun a b ne => by
    by_contra! h
    refine ne (mul_inv_eq_one.1 (s _ fun y m => ?_))
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact Subtype.ext (h _ ⟨F ⟨y, m⟩, Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩)
  let X : C(A, ℂ) := ⟨fun a => χ a, continuous_subtype_val.comp k⟩
  let X' : C(A, ℂ) := ⟨fun a => χ a⁻¹, continuous_subtype_val.comp (k.comp continuous_inv)⟩
  have int (f : C(A, ℂ)) : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have z (f) (h : f ∈ Submodule.span ℂ (range F)) : ∫ a, (X' * f) a ∂μ = 0 := by
    induction h using Submodule.span_induction with
    | zero => simp
    | add f g _ _ p q => rw [mul_add]; exact (integral_add (int _) (int _)).trans (by rw [p, q, add_zero])
    | smul t f _ p => rw [mul_smul_comm]; exact (integral_smul t (X' * f)).trans (by rw [p, smul_zero])
    | mem f m =>
      obtain ⟨y, rfl⟩ := m
      obtain ⟨b, h⟩ : ∃ b, (X' * F y) b ≠ 1 := by
        by_contra! h
        refine n ((MonoidHom.ext fun b => ?_ : y.1 = χ) ▸ y.2)
        have : χ b⁻¹ * y.1 b = 1 := Subtype.ext (h b)
        rwa [map_inv, inv_mul_eq_one, eq_comm] at this
      have := integral_mul_left_eq_self (μ := μ) (X' * F y) b
      rw [show (fun x => (X' * F y) (b * x)) = fun x => (X' * F y) b * (X' * F y) x from funext fun x => by simp [X', F]; ring, integral_const_mul] at this
      exact by_contra fun q => h ((mul_eq_right₀ q).1 this)
  have : X ∈ closure (B : Set C(A, ℂ)) := (top ▸ StarSubalgebra.mem_top : X ∈ B.topologicalClosure)
  obtain ⟨f, m, d⟩ := Metric.mem_closure_iff.1 this 1 one_pos
  have e : ∫ a, (X' * (X - f)) a ∂μ = 1 := by
    rw [mul_sub]
    refine (integral_sub (int _) (int _)).trans ?_
    rw [z f (sp ▸ m)]; simp [X, X']
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := X' * (X - f)) (C := dist X f) (.of_forall fun a => by
    rw [dist_eq_norm]; simpa [X'] using (X - f).norm_coe_le_norm a)
  erw [e] at this
  simp at this
  linarith

theorem eval (h1 : St_char) (A : Cpt) (Y : Subgroup (A →* Circle)) (c : ∀ y ∈ Y, Continuous y) (t : Y →* Circle) : ∃ a, ∀ y : Y, t y = y.1 a := by
  obtain ⟨a, h⟩ := CompactSpace.iInter_nonempty (t := fun y : Y => {a | t y = y.1 a}) (fun y => isClosed_eq continuous_const (c _ y.2)) fun s => by
    let T : Cpt := ⟨s → Circle⟩
    let φ : A →* (s → Circle) := MonoidHom.pi fun y => y.1.1
    have cl : IsClosed (φ.range : Set (s → Circle)) := (isCompact_range (continuous_pi fun y : s => c _ y.1.2)).isClosed
    let τ : s → Circle := fun y => t y
    let W : Subgroup (T →* Circle) :=
      { carrier := {χ | Continuous χ ∧ ∃ y : Y, (∀ a, χ (φ a) = y.1 a) ∧ χ τ = t y}
        one_mem' := ⟨continuous_const, 1, fun _ => rfl, (map_one t).symm⟩
        mul_mem' := fun ⟨p, y, e, f⟩ ⟨q, y', e', f'⟩ => ⟨p.mul q, y * y', fun a => congrArg₂ (· * ·) (e a) (e' a), (congrArg₂ (· * ·) f f').trans (map_mul t ..).symm⟩
        inv_mem' := fun ⟨p, y, e, f⟩ => ⟨p.inv, y⁻¹, fun a => congrArg (·⁻¹) (e a), (congrArg (·⁻¹) f).trans (map_inv t _).symm⟩ }
    obtain ⟨a, e⟩ := (QuotientGroup.eq_one_iff τ).1 <| IdeleClassHilbertNinety.sep h1 (T.quot φ.range cl) (fun a b => mul_comm (G := (s → Circle) ⧸ φ.range) a b) (QuotientGroup.mk τ) fun ψ => by
      obtain ⟨-, y, e, f⟩ := all T W (fun _ m => m.1) (fun x h => funext fun y => h (Pi.evalMonoidHom _ y) ⟨continuous_apply y, y, fun _ => rfl, rfl⟩)
        (ψ.comp (proj _)).toMonoidHom (ψ.comp (proj _)).continuous
      obtain rfl : y = 1 := Subtype.ext (MonoidHom.ext fun a => (e a).symm.trans
        ((congrArg ψ ((QuotientGroup.eq_one_iff (φ a)).2 ⟨a, rfl⟩)).trans (map_one ψ)))
      exact f.trans (map_one t)
    exact ⟨a, mem_iInter₂.2 fun y m => (congrFun e ⟨y, m⟩).symm⟩
  exact ⟨a, mem_iInter.1 h⟩

end GeneralLinearForms.Unique.DualP

open GeneralLinearForms.Unique DualP in
theorem GeneralLinearForms.Unique.s_dual (h1 : St_char) : St_dual := fun A Y c => ⟨eval h1 A Y c, all A Y c⟩
