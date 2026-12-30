import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.LeastOrder

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k]

theorem eventually_cofinite_add_mul_ne_zero₂ {a b : k} (h : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ t in cofinite, a + t * b ≠ 0 := by
  by_cases hb : b = 0
  · simp [hb, h.resolve_right (not_not.mpr hb)]
  · filter_upwards [eventually_cofinite_ne (-a / b)] with t ht h0
    exact ht (by rw [eq_div_iff hb]; linear_combination h0)

variable [CharZero k] [IsAlgClosed k]

theorem ordw_add_smul_eq_zero_or_one {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {a b : M.F} {t : k} (hb : b ≠ 0) (hf : a + t • b ≠ 0) (h1 : formOrder₂ P b = 0)
    (h2 : formOrder₂ P (dx k M.F (a / b)) = 0) : formOrder₂ P (a + t • b) = 0 ∨ formOrder₂ P (a + t • b) = 1 := by
  have h3 := ord_div_eq_ordw_sub_ordw P hf hb
  have e : (a + t • b) / b = a / b + M.κ t := by rw [Algebra.smul_def]; field_simp
  by_cases h0 : ord P ((a + t • b) / b) = 0
  · omega
  · have h4 := (ordw_dx_eq_ord_sub_one P h0).2
    rw [show dx k M.F ((a + t • b) / b) = dx k M.F (a / b) by rw [e, map_add, dx_const_eq_zero, add_zero]] at h4
    omega

theorem exists_gf_forall_not_mem {X : NodalCurve k} {f : X.Fn} {T : Set X.Pt} (h0 : ∀ v, X.G.GraphVertexCondition v → f v ≠ 0) (hn : Set.range X.nd ⊆ T)
    (hr : ∀ w ∉ T, formOrder₂ w.2 (1 : (X.C w.1).F) = 0) (h1 : ∀ w ∈ T, X.G.GraphVertexCondition w.1 → formOrder₂ w.2 (f w.1) = leastSectionOrderAt X w)
    (h2 : ∀ w ∉ T, X.G.GraphVertexCondition w.1 → formOrder₂ w.2 (f w.1) = 0 ∨ formOrder₂ w.2 (f w.1) = 1) :
    ∃ (n : ℕ) (z : Fin n → X.Pt), NodalCurve.HasSimpleOrdinaryZeros f z ∧ ∀ j, z j ∉ T := by
  have hZ : {w : X.Pt | X.G.GraphVertexCondition w.1 ∧ w ∉ T ∧ formOrder₂ w.2 (f w.1) = 1}.Finite :=
    (finite_ordw_ne_zero f).subset fun w hw => by have := hw.2.2; simp only [Set.mem_setOf_eq]; omega
  obtain ⟨n, z, hz⟩ := hZ.fin_embedding
  have hj : ∀ j, X.G.GraphVertexCondition (z j).1 ∧ z j ∉ T ∧ formOrder₂ (z j).2 (f (z j).1) = 1 := fun j => by
    have : z j ∈ Set.range z := ⟨j, rfl⟩
    rwa [hz] at this
  refine ⟨n, z, ⟨z.injective, fun j => ⟨(hj j).1, fun h => (hj j).2.1 (hn h), ?_⟩, fun w hw => ⟨h0 _ hw, ?_⟩⟩,
    fun j => (hj j).2.1⟩
  · unfold NodalCurve.lo
    rw [if_neg fun h => (hj j).2.1 (hn h), add_zero]
    exact hr _ (hj j).2.1
  · by_cases hwz : w ∈ Set.range z
    · rw [if_pos hwz]
      obtain ⟨j, rfl⟩ := hwz
      exact (hj j).2.2
    · rw [if_neg hwz]
      by_cases hT : w ∈ T
      · exact h1 w hT hw
      · rw [if_neg fun ⟨η, h, _⟩ => hT (hn ⟨η, h⟩)]
        refine (h2 w hT hw).resolve_right fun h => hwz ?_
        rw [hz]; exact ⟨hw, hT, h⟩

theorem pencilStatement_of_noBasePoint : FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → PencilStatement := by
  intro _ hF _ hG hB k _ _ _ X h ω _ _ _ hω γ S hγ hS
  choose! n hn0 hn using exists_ne_zero_iff_ordw_eq_leastSectionOrderAt hF hG hB hω hγ
  let F : (Ix h → k) → X.Fn := fun α => ∑ j, sy (γ j) α • ω j
  have hFa : ∀ a b (t : k), F (a + t • b) = F a + t • F b := fun a b t => by
    simp only [F, sy_add_smul_right₂, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  let p : X.V → X.Pt := fun v => ⟨v, (exists_place (k := k) (F := (X.C v).F)).some⟩
  have hN : ∀ T : Set X.Pt, T.Finite → ∃ N : Finset (Ix h → k), 0 ∉ N ∧ ∀ w ∈ T, X.G.GraphVertexCondition w.1 → n w ∈ N := fun T hT => by
    refine ⟨(hT.toFinset.filter fun w => X.G.GraphVertexCondition w.1).image n, fun h0 => ?_, fun w hw hl => ?_⟩
    · obtain ⟨w, hw, h1⟩ := Finset.mem_image.mp h0
      exact hn0 w (Finset.mem_filter.mp hw).2 h1
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT.mem_toFinset.mpr hw, hl⟩)
  obtain ⟨N, hN0, hN1⟩ := hN _ (Set.finite_range p)
  refine ⟨N, hN0, fun b hb => ?_⟩
  have hb0 : ∀ v, X.G.GraphVertexCondition v → F b v ≠ 0 := fun v hv => ((hn (p v) hv b).mp (hb _ (hN1 _ ⟨v, rfl⟩ hv))).1
  have hZ := (Set.finite_range X.nd).union (finite_ordw_ne_zero (F b))
  obtain ⟨N', hN0', hN1'⟩ := hN _ hZ
  refine ⟨N', hN0', fun a ha => ?_⟩
  have hall : ∀ w : X.Pt, ∀ᶠ t : k in cofinite, X.G.GraphVertexCondition w.1 → sy (n w) (a + t • b) ≠ 0 := fun w => by
    by_cases hw : X.G.GraphVertexCondition w.1
    · simp only [hw, forall_true_left, sy_add_smul_right₂]
      refine eventually_cofinite_add_mul_ne_zero₂ (or_iff_not_imp_left.mpr fun h1 => ?_)
      have h2 := mt (fun h2 => ha _ (hN1' w h2 hw)) h1
      refine (hn w hw b).mpr ⟨hb0 _ hw, ?_⟩
      unfold leastSectionOrderAt
      rw [if_neg fun ⟨η, h, _⟩ => h2 (Or.inl ⟨η, h⟩)]
      exact not_not.mp fun h3 => h2 (Or.inr h3)
    · simp [hw]
  have hT := (((hZ.union hS).union (finite_ordw_ne_zero (X := X) 1)).union (Set.finite_range p)).union
    (finite_ordw_ne_zero (X := X) fun v => dx k _ (F a v / F b v))
  filter_upwards [(eventually_all_finite hT).mpr fun w _ => hall w] with t ht
  have hf0 : ∀ v, X.G.GraphVertexCondition v → F (a + t • b) v ≠ 0 := fun v hv =>
    ((hn (p v) hv _).mp (ht _ (Or.inl (Or.inr ⟨v, rfl⟩)) hv)).1
  obtain ⟨m, z, h1, h2⟩ := exists_gf_forall_not_mem hf0 (fun w hw => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hw)))))
    (fun w hw => not_not.mp fun h3 => hw (Or.inl (Or.inl (Or.inr h3))))
    (fun w hw hl => ((hn w hl _).mp (ht w hw hl)).2) (fun w hw hl => by
      have h4 := hf0 _ hl
      rw [hFa] at h4 ⊢
      exact ordw_add_smul_eq_zero_or_one w.2 (hb0 _ hl) h4 (not_not.mp fun h3 => hw (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))))
        (not_not.mp fun h3 => hw (Or.inr h3)))
  exact ⟨m, z, h1, fun j hj => h2 j (Or.inl (Or.inl (Or.inl (Or.inr hj))))⟩

end ProPGrothendieck.NodalCurveReduction
