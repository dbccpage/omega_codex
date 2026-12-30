import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Transcendence.GenericPoint

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
theorem jt_eq_and_on_sm_wr_iff_of_heq {E : Type} [Field E] {h : ℕ} {c c' : AffineCurveWithVectorField E h} (H : c = c') (z : Fin (c.m + 1) → E) (z' : Fin (c'.m + 1) → E) (hz : z ≍ z') :
    (∀ n, c.jt z n = c'.jt z' n) ∧ (c.LiesOnAffineCurve z ↔ c'.LiesOnAffineCurve z') ∧ (c.IsSmoothCurvePoint z ↔ c'.IsSmoothCurvePoint z') ∧ (c.JetsLinearIndependent z ↔ c'.JetsLinearIndependent z') := by
  subst H
  cases hz
  simp
theorem exists_descent_jt_on_sm_wr (hM : ParametrisedCurveBaseChange) {C E k : Type} [Field C] [Field E] [Field k] [Algebra k E] {h : ℕ} (e : C →+* E) (c : AffineCurveWithVectorField C h) (c₁ : AffineCurveWithVectorField k h)
    (H : c₁.mp (algebraMap k E) = c.mp e) (z : Fin (c.m + 1) → C) :
    ∃ x : Fin (c₁.m + 1) → IntermediateField.adjoin k (Set.range (e ∘ z)), IntermediateField.adjoin k (Set.range x) = ⊤ ∧ (x 0 : E) = e (z 0) ∧
      (∀ n, e ∘ c.jt z n = algebraMap _ E ∘ c₁.jt x n) ∧ (c₁.LiesOnAffineCurve x ↔ c.LiesOnAffineCurve z) ∧ (c₁.IsSmoothCurvePoint x ↔ c.IsSmoothCurvePoint z) ∧ (c₁.JetsLinearIndependent x ↔ c.JetsLinearIndependent z) := by
  obtain ⟨m, P, V, y⟩ := c
  obtain ⟨m₁, P₁, V₁, y₁⟩ := c₁
  obtain rfl : m₁ = m := congrArg AffineCurveWithVectorField.m H
  let x : Fin (m₁ + 1) → IntermediateField.adjoin k (Set.range (e ∘ z)) := fun i => ⟨e (z i), IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hM C E C E h ⟨m₁, P, V, y⟩ e e z fun _ => rfl
  obtain ⟨b1, b2, b3, b4⟩ := hM k E _ E h ⟨m₁, P₁, V₁, y₁⟩ (algebraMap k E) (algebraMap _ E) x fun _ => rfl
  obtain ⟨d1, d2, d3, d4⟩ := jt_eq_and_on_sm_wr_iff_of_heq H (algebraMap _ E ∘ x) (e ∘ z) HEq.rfl
  refine ⟨x, ?_, rfl, fun n => by rw [← a1, ← b1, d1], by rw [← a2, ← b2, d2], by rw [← a3, ← b3, d3], by rw [← a4, ← b4, d4]⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl
theorem infinite_on_wr_of_infinite {C : Type} [Field C] {h : ℕ} {c : AffineCurveWithVectorField C h} (H : c.IsSmoothIrreducibleNotLine) {A : Set C} (hA : A.Infinite) :
    Set.Infinite {z : Fin (c.m + 1) → C | c.LiesOnAffineCurve z ∧ c.JetsLinearIndependent z ∧ z 0 ∈ A} := by
  have h1 : Set.Infinite {z : Fin (c.m + 1) → C | c.LiesOnAffineCurve z ∧ z 0 ∈ A} := by
    refine Set.Infinite.of_image (fun z => z 0) ((hA.sdiff (eventually_cofinite.1 H.2.1)).mono ?_)
    rintro x ⟨hx, hx'⟩
    obtain ⟨z, hz, rfl⟩ := not_not.1 hx'
    exact ⟨z, ⟨hz, hx⟩, rfl⟩
  refine (h1.sdiff (eventually_cofinite.1 H.2.2.1)).mono ?_
  rintro z ⟨hz, hz'⟩
  exact ⟨hz.1, not_not.1 hz' hz.1, hz.2⟩
theorem curvesDeterminedBySubspaces_of_genericElements : DoubleZeroExcludesGoodForm → GenericTangentHyperplaneAbstract → ParametrisedCurveBaseChange → DescentToCountableSubfield → VanishesOfInfinitelyManyPoints → TwoFormsKernelSpanned → RowsTransportAlongIsometry → GenericElementsExist → CurvesDeterminedBySubspaces := by
  intro hD hT hM hC hF hB hR hG p h E _ _ _ _ hp hn C D _ _ _ _ _ _ e e' Φ Ψ s s' c c' N N' he he' hU hs hΦ hΨ hw f d hf h0 v
  have : Countable Ab := countable_algebraicClosure₂ ℚ
  choose A hA hA' using fun v => hC D h (c' v)
  have hfg : ∀ ζ, ∃ T : Finset (Ix h → D), Submodule.span D T = Ψ ζ := fun ζ => IsNoetherian.noetherian (Ψ ζ)
  choose T hT' using hfg
  let S : Set D := Set.range (algebraMap Ab D) ∪ (⋃ v, A v) ∪ (⋃ n ∈ N', Set.range n) ∪ Set.range (fun m => f.coeff m) ∪ ⋃ ζ, ⋃ w ∈ T ζ, Set.range w
  have hS : S.Countable :=
    ((((Set.countable_range _).union (Set.countable_iUnion hA)).union (N'.countable_toSet.biUnion fun _ _ => Set.countable_range _)).union
      (Set.countable_range _)).union (Set.countable_iUnion fun ζ => (T ζ).countable_toSet.biUnion fun _ _ => Set.countable_range _)
  obtain ⟨B, hB1, hB2⟩ := hC E h ((c v).mp (e : C →+* E))
  let k := Subfield.closure (e' '' S ∪ B)
  have hk : Countable k := countable_subfield_closure ((hS.image _).union hB1)
  obtain ⟨c₁, hc₁⟩ := hB2 k (algebraMap k E) fun x hx => ⟨⟨x, Subfield.subset_closure (Or.inr hx)⟩, rfl⟩
  have hpC : ‖(p : C)‖ < 1 := by
    rw [← he, map_natCast, hn]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h1 := infinite_on_wr_of_infinite (hΦ.ok v) (hG C E k e p 0 1 hU hk hp.ne_zero hpC one_pos).1
  intro z hz
  rw [MvPolynomial.eval₂_eq_eval_map]
  refine hF C E e h (c v) _ (hΦ.ok v) (h1.mono ?_) z hz
  rintro z ⟨z1, z2, z3⟩
  refine ⟨z1, ?_⟩
  rw [← MvPolynomial.eval₂_eq_eval_map]
  obtain ⟨x, x1, x2, x3, x4, x5, x6⟩ := exists_descent_jt_on_sm_wr hM (e : C →+* E) (c v) c₁ hc₁ z
  have hL : Countable (IntermediateField.adjoin k (Set.range ((e : C →+* E) ∘ z))) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (IntermediateField.cardinalMk_adjoin_le _ _).trans (sup_le (sup_le Cardinal.mk_le_aleph0 ?_) le_rfl)
    exact Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _)
  refine genericPoint_transfer_of_coeff_mem hD hT hM hB hR hG hp hn (e : C →+* E) (e' : D →+* E) he he' e.commutes e'.commutes hU hs hL hΨ hw hf h0 hS
    (fun x hx => ⟨⟨e' x, Subfield.subset_closure (Or.inl ⟨x, hx, rfl⟩)⟩, rfl⟩) (fun x => ?_) (fun v ψ hψ => hA' v _ ψ fun x hx => hψ ?_)
    (fun n hn i => ?_) (fun m => ?_) (fun ζ => ⟨T ζ, hT' ζ, fun w hw i => ?_⟩) c₁ x x1 (x4.2 z1) (x5.2 ((hΦ.ok v).1 z z1)) (x6.2 z2) ?_
    _ _ (x3 0) (x3 1) fun α a1 a2 a3 a4 => hΦ.db v z α a1 a2 ⟨z1, a3, a4⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, hx⟩))))
  · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨n, hn, i, rfl⟩)))
  · exact Or.inl (Or.inr ⟨m, rfl⟩)
  · exact Or.inr (Set.mem_iUnion.2 ⟨ζ, Set.mem_iUnion₂.2 ⟨w, hw, i, rfl⟩⟩)
  · intro ht
    have h2 := ht.algebraMap (A := E)
    exact z3 (by rw [← x2]; exact h2)
end ProPGrothendieck.SeriesGrowthTranscendence
