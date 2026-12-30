import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Transcendence.SubfieldFunctionals

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open MvPolynomial

theorem cp_mp_id {k : Type} [Field k] {h : ℕ} (c : AffineCurveWithVectorField k h) : c.mp (RingHom.id k) = c := by
  classical
  obtain ⟨m, P, V, y⟩ := c
  simp only [AffineCurveWithVectorField.mp, AffineCurveWithVectorField.mk.injEq, heq_eq_eq, true_and, MvPolynomial.map_id, and_true]
  ext f
  simp [MvPolynomial.map_id]

theorem jt_comp_and_on_sm_wr_iff {k L C : Type} [Field k] [Field L] [Field C] [Algebra k L] [Algebra k C] {h : ℕ}
    (c : AffineCurveWithVectorField k h) (φ : L →+* C) (z : Fin (c.m + 1) → L) (H : ∀ x, φ (algebraMap k L x) = algebraMap k C x) :
    (∀ e, c.jt (φ ∘ z) e = φ ∘ c.jt z e) ∧ (c.LiesOnAffineCurve (φ ∘ z) ↔ c.LiesOnAffineCurve z) ∧ (c.IsSmoothCurvePoint (φ ∘ z) ↔ c.IsSmoothCurvePoint z) ∧
      (c.JetsLinearIndependent (φ ∘ z) ↔ c.JetsLinearIndependent z) := by
  have key : ∀ (c' : AffineCurveWithVectorField k h) (w : Fin (c'.m + 1) → C), c' = c → HEq w (φ ∘ z) →
      ((∀ e, c'.jt w e = φ ∘ c.jt z e) ∧ (c'.LiesOnAffineCurve w ↔ c.LiesOnAffineCurve z) ∧ (c'.IsSmoothCurvePoint w ↔ c.IsSmoothCurvePoint z) ∧ (c'.JetsLinearIndependent w ↔ c.JetsLinearIndependent z)) →
      (∀ e, c.jt (φ ∘ z) e = φ ∘ c.jt z e) ∧ (c.LiesOnAffineCurve (φ ∘ z) ↔ c.LiesOnAffineCurve z) ∧ (c.IsSmoothCurvePoint (φ ∘ z) ↔ c.IsSmoothCurvePoint z) ∧
        (c.JetsLinearIndependent (φ ∘ z) ↔ c.JetsLinearIndependent z) := by
    intro c' w h1 h2 h3
    subst h1
    obtain rfl := eq_of_heq h2
    exact h3
  exact key (c.mp (RingHom.id k)) (φ ∘ z) (cp_mp_id c) HEq.rfl
    (parametrisedCurveBaseChange_holds k k L C h c (RingHom.id k) φ z H)

theorem genericTangentHyperplaneAbstract_of_tangent : GenericTangentDeterminesPoint → GenericTangentHyperplaneAbstract := by
  intro T k L C _ _ _ _ _ _ _ _ h s c z u β α htop hon hsm hwr htr hind hsp hα
  obtain ⟨hj, h1, h2, h3⟩ := jt_comp_and_on_sm_wr_iff c (algebraMap L C) z
    fun x => (IsScalarTower.algebraMap_apply k L C x).symm
  have hK : IntermediateField.adjoin k (Set.range (algebraMap L C ∘ z)) =
      (⊤ : IntermediateField k L).map (IsScalarTower.toAlgHom k L C) := by
    rw [← htop, IntermediateField.adjoin_map, Set.range_comp]
    rfl
  have hmem : ∀ x : L, algebraMap L C x ∈ IntermediateField.adjoin k (Set.range (algebraMap L C ∘ z)) := by
    intro x
    rw [hK]
    exact ⟨x, trivial, rfl⟩
  let f : L →+* IntermediateField.adjoin k (Set.range (algebraMap L C ∘ z)) :=
    (algebraMap L C).codRestrict _ hmem
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hK] at hy'
    obtain ⟨x, -, hx⟩ := hy'
    exact ⟨x, Subtype.ext hx⟩
  have hind' : AlgebraicIndependent (IntermediateField.adjoin k (Set.range (algebraMap L C ∘ z))) u :=
    hind.ringHom_of_comp_eq f (RingHom.id C) hf Function.injective_id (RingHom.ext fun _ => rfl)
  have htr' : Transcendental k ((algebraMap L C ∘ z) 0) :=
    (transcendental_algebraMap_iff (algebraMap L C).injective).2 htr
  have := T k C h s c (algebraMap L C ∘ z) u (fun l i => f (β l i)) α (h1.2 hon) (h2.2 hsm) (h3.2 hwr)
    htr' hind' (fun w => by
      unfold AffineCurveWithVectorField.IsTangentHyperplane
      rw [hj, hj, and_iff_right (h1.2 hon)]
      exact hsp w) hα
  rw [hj] at this
  exact this
end ProPGrothendieck.SeriesGrowthTranscendence
