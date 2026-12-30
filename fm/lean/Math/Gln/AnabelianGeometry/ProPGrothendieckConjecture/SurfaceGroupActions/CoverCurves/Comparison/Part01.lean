import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
theorem dc1_of_vertexFunctionFields_sd1 : EmbeddedFunctionFieldPlaces → VertexFunctionFields → CoverLayerPointsFromPlaces → NodalLayerPointsFunctions := by
  intro ska _ sd1 p _ _ Q G _ _ _ _ _ _ _ g h r x hp hl S L
  obtain ⟨d1, d2⟩ := sd1 p Q G g h r x hp hl S L.b0
  have d3 : ∀ f v V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ f' v' V', IsPlaceTrivialOnConstants ℚ_[p] V' → (L.pt f v V = L.pt f' v' V' ↔ v = v' ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s) ∧ s • V = V') :=
    fun f v V hV => (d2 f v V hV).2.2
  refine ⟨d1, fun H hH => ?_, fun D hD w f v => ?_, fun f v V hV => ?_⟩
  · have : ∀ a, ∃ y : (L.X.C a).F, ∀ w : L.X.Fn, w a = y → ∀ f v, a = L.cm f v → L.fn w f v = H f v := fun a => by
      obtain ⟨f0, v0, rfl⟩ := L.sur a
      obtain ⟨y, hy⟩ := (L.rng f0 v0 (H f0 v0)).2 fun s hs => hH f0 f0 v0 s hs.1 (by rw [map_mul, MonoidHom.mem_ker.1 hs.2, mul_one])
      refine ⟨y, fun w hw f v e => ?_⟩
      obtain ⟨rfl, s, hs, e⟩ := (L.eq _ _ _ _).1 e
      rw [← hH f0 f v0 s hs e, ← hy, ← hw]
      exact (L.mv w f0 f v0 s hs e).symm
    choose w hw using this
    have e : L.fn w = H := funext₂ fun f v => hw _ w rfl f v rfl
    refine ⟨w, e, fun w' e' => funext fun a => ?_⟩
    obtain ⟨f, v, rfl⟩ := L.sur a
    exact (L.em f v).injective (congrFun₂ (e'.trans e.symm) f v)
  · exact (ska p S.X _ (L.em f v)).2.2.2.2.1 D (by rw [L.tx, hD]) _
  · obtain ⟨P, o, e⟩ : ∃ P, Ovp (L.em f v) V P ∧ L.pt f v V = ⟨L.cm f v, P⟩ := (d2 f v V hV).1
    obtain ⟨-, a, -⟩ := (ska p S.X _ (L.em f v)).2.2.2.2.2.2 V P hV o
    refine ⟨by rw [e], (d2 f v V hV).2.1, d3 f v V hV, ⟨?_, ?_⟩, ?_, fun w hw => ?_⟩
    · rintro ⟨η, hη⟩
      obtain ⟨f', i, e'⟩ := (L.nd _ _).1 ⟨η, hη, rfl⟩
      have : ∃ f' b, L.pt f' (S.vx b) (S.P b) = L.pt f v V := by
        rcases Sym2.eq_iff.1 e' with ⟨e1, -⟩ | ⟨e1, -⟩ <;> exact ⟨_, _, e1.symm⟩
      obtain ⟨f', b, e1⟩ := this
      obtain ⟨rfl, s, hs, -, e2⟩ := (d3 _ _ _ (S.marking₂ b).1.1 _ _ _ hV).1 e1
      exact ⟨b, rfl, s, hs, e2⟩
    · rintro ⟨b, rfl, s, hs, e2⟩
      rw [← (d3 (f * S.π _ s) _ _ (S.marking₂ b).1.1 f _ _ hV).2 ⟨rfl, s, hs, rfl, e2⟩]
      generalize f * S.π _ s = f'
      obtain ⟨i, _ | _⟩ := b
      · obtain ⟨η, e1, -⟩ := (L.nd _ _).2 ⟨f' * (S.τ i)⁻¹, i, rfl⟩
        exact ⟨η, by rw [e1, inv_mul_cancel_right]⟩
      · obtain ⟨η, -, e1⟩ := (L.nd _ _).2 ⟨f', i, rfl⟩
        exact ⟨_, e1⟩
    · rw [e, L.bb]
      have o1 := o (L.X.C _).x
      have a1 := a (L.X.C _).x
      rw [L.tx] at o1 a1
      exact ⟨fun k => ⟨hV, o1.1 k.1, a1 k.1 ▸ k.2⟩, fun k => ⟨o1.2 k.2.1, by rw [a1 (o1.2 k.2.1)]; exact k.2.2⟩⟩
    · rw [e]
      exact a _ ((o _).2 hw)
end ProPGrothendieck.NodalCurveReduction
