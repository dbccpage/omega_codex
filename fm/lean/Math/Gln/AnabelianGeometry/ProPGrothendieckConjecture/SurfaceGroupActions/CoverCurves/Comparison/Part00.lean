import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
theorem dc0_of_vertexFunctionFields_sd0_sd1 (ine : InertiaAtMarkedPoint) (kb : VertexFunctionFields) (d0 : ExistsUnnodedCoverLayer) (d1 : CoverLayerPointsFromPlaces) : NodalLayerExists := by
  intro p _ _ Q G _ _ _ _ _ _ _ g h r x hp hl S
  obtain ⟨L⟩ := d0 p Q G g h r x hp hl S
  obtain ⟨ps, hL⟩ := d1 p Q G g h r x hp hl S L
  have pl : ∀ b, IsPlaceTrivialOnConstants ℚ_[p] (S.P b) := fun b => (S.marking₂ b).1.1
  let τ : Fin S.k × Bool → Q := fun b => cond b.2 1 (S.τ b.1)
  let n : Q → Fin S.k × Bool → L.X.Pt := fun f b => L.pt (f * τ b) (S.vx b) (S.P b)
  have ty : ∀ b q, (∃ a, τ b * S.y b a * (τ b)⁻¹ = q) ↔ ∃ a, S.y (b.1, true) a = q := by
    rintro ⟨i, _ | _⟩ q
    · have e : ∀ a, τ (i, false) * S.y (i, false) a * (τ (i, false))⁻¹ = S.y (i, true) a⁻¹ := fun a => by
        rw [map_inv]; exact eq_inv_of_mul_eq_one_left (S.edge i a)
      simp only [e]
      exact ⟨fun ⟨a, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨a⁻¹, by rwa [inv_inv]⟩⟩
    · simp [τ]
  have ne : ∀ f b f' b', n f b = n f' b' ↔ b = b' ∧ ∃ a, r f = r (f' * S.y (b.1, true) a) := by
    intro f b f' b'
    rw [(hL _ _ _ (pl b)).2.2 _ _ _ (pl b')]
    constructor
    · rintro ⟨e, s, hs, e1, e2⟩
      obtain rfl := S.sep b b' e s hs e2
      obtain ⟨a, ha⟩ := ((ine p Q g S b hp).2 _).1 ⟨s, hs, e2, rfl⟩
      obtain ⟨a', ha'⟩ := (ty b _).1 ⟨a, rfl⟩
      refine ⟨rfl, a', ?_⟩
      rw [ha', ha, ← mul_assoc, ← mul_assoc, map_mul, ← e1, ← map_mul, mul_inv_cancel_right]
    · rintro ⟨rfl, a, e⟩
      obtain ⟨a', ha'⟩ := (ty b _).2 ⟨a, rfl⟩
      obtain ⟨s, hs, e2, e3⟩ := ((ine p Q g S b hp).2 _).2 ⟨a', rfl⟩
      refine ⟨rfl, s, hs, ?_, e2⟩
      rw [map_mul, e, ← ha', e3, ← map_mul]; congr 1; group
  have na : ∀ q f b, L.P (r q) (n f b) = n (q * f) b := fun q f b => by
    simp only [n, mul_assoc]; exact (hL _ _ _ (pl b)).2.1 q
  let H := {z // ∃ f b, n f b = z}
  have fin : Finite H := by
    refine Finite.of_surjective (fun c : G × (Fin S.k × Bool) => (⟨n (hl.1 c.1).choose c.2, _, _, rfl⟩ : H)) ?_
    rintro ⟨_, f, b, rfl⟩
    exact ⟨(r f, b), Subtype.ext ((ne _ _ _ _).2 ⟨rfl, 1, by simpa using (hl.1 (r f)).choose_spec⟩)⟩
  let ι : H → H := fun η => ⟨n η.2.choose (η.2.choose_spec.choose.1, !η.2.choose_spec.choose.2), _, _, rfl⟩
  have hι : ∀ f b, ι ⟨n f b, _, _, rfl⟩ = ⟨n f (b.1, !b.2), _, _, rfl⟩ := fun f b => by
    have e : ∃ f' b', n f' b' = n f b := ⟨_, _, rfl⟩
    obtain ⟨e1, e2⟩ := (ne _ _ _ _).1 e.choose_spec.choose_spec
    exact Subtype.ext ((ne _ _ _ _).2 ⟨congrArg (fun b : Fin S.k × Bool => (b.1, !b.2)) e1, e2⟩)
  have st : ∀ γ z, (∃ f b, n f b = L.P γ z) ↔ ∃ f b, n f b = z := fun γ z => by
    obtain ⟨q, rfl⟩ := hl.1 γ
    constructor
    · rintro ⟨f, b, e⟩
      exact ⟨q⁻¹ * f, b, (L.P (r q)).injective (by rw [na, mul_inv_cancel_left, e])⟩
    · rintro ⟨f, b, rfl⟩
      exact ⟨_, _, (na q f b).symm⟩
  let _ := Fintype.ofFinite H
  have iv : ∀ η, ι (ι η) = η ∧ ι η ≠ η := by
    rintro ⟨_, f, b, rfl⟩
    rw [hι f b, hι f (b.1, !b.2)]
    refine ⟨by simp only [Bool.not_not], fun e => ?_⟩
    simpa using congrArg Prod.snd ((ne _ _ _ _).1 (congrArg Subtype.val e)).1
  let X : NodalCurve (Qb p) := { V := L.X.V, H := H, C := L.X.C, nd := Subtype.val, inj := Subtype.val_injective, ι := ι, inv := iv }
  let A : G →* Equiv.Perm H := MonoidHom.mk' (fun γ => (L.P γ).subtypePerm (st γ)) fun a b => Equiv.ext fun η => Subtype.ext (by simp)
  refine ⟨⟨X, ⟨⟨L.V, A, fun γ η => L.pv γ η.1, ?_⟩, L.P, L.F, L.pv, fun _ _ => rfl, L.fv, L.fp, ?_⟩, S.fin.1.toFinset, L.cm, L.em, L.pt, by simp, L.sur, L.eq, L.tx, L.rng, L.mv, L.pl, ?_, L.ac⟩⟩
  · rintro γ ⟨_, f, b, rfl⟩
    obtain ⟨q, rfl⟩ := hl.1 γ
    have e : ∀ b, A (r q) ⟨n f b, _, _, rfl⟩ = ⟨n (q * f) b, _, _, rfl⟩ := fun b => Subtype.ext (na q f b)
    show ι (A _ _) = A _ (ι _)
    rw [e, hι, hι, e]
  · intro γ z e
    obtain ⟨q, rfl⟩ := hl.1 γ
    obtain ⟨f, v, V, hV, rfl⟩ := ps z
    by_cases m : S.IsMarkedPlaceAtVertex v V
    · obtain ⟨b, rfl, s, hs, rfl⟩ := m
      refine .inr ⟨⟨_, f * S.π (S.vx b) s * (τ b)⁻¹, b, rfl⟩, ?_⟩
      exact ((hL _ _ _ (pl b)).2.2 _ _ _ hV).2 ⟨rfl, s, hs, by rw [inv_mul_cancel_right], rfl⟩
    · obtain ⟨-, s, hs, e1, e2⟩ := ((hL _ _ _ hV).2.2 _ _ _ hV).1 (((hL f v V hV).2.1 q).symm.trans e)
      rw [(kb p Q G g h r x hp hl S v).2.2.1 V hV m s hs e2, mul_one, map_mul] at e1
      exact .inl (by simpa using e1)
  · intro z w
    have e : ∀ f i, L.pt f (S.vx (i, true)) (S.P (i, true)) = n f (i, true) := fun f i => by simp [n, τ]
    constructor
    · rintro ⟨⟨_, f, ⟨i, β⟩, rfl⟩, rfl, rfl⟩
      refine ⟨f, i, ?_⟩
      rw [e]
      show s(n f (i, β), (ι _).1) = s(n f (i, false), _)
      rw [hι]
      cases β
      · rfl
      · exact Sym2.eq_swap
    · rintro ⟨f, i, e1⟩
      rw [e] at e1
      rcases Sym2.eq_iff.1 e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨n f (i, false), _, _, rfl⟩, rfl, congrArg Subtype.val (hι f (i, false))⟩
      · exact ⟨⟨n f (i, true), _, _, rfl⟩, rfl, congrArg Subtype.val (hι f (i, true))⟩
end ProPGrothendieck.NodalCurveReduction
