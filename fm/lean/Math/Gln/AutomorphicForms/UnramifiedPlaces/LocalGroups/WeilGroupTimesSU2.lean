import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups
import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.Main
import Gln.GaussianModel.QuaternionForms.LocalFactors.Stabilisers

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Spin
open GaussianFoundations (Flow)
variable {K : Type} [CField K] {α : Translations K Flow.line} {o₀ : α.Place} (C : o₀.Completion)

def _root_.UnramifiedPlaces.Tower (α : Translations K Flow.line) : Prop := ∃ (E : α.Extension (.prod GaussianFoundations.Motives.GalQ)) (κ : Measure (Flow.prod GaussianFoundations.Motives.GalQ)),
  Arithmetic E.β κ ∧ ∀ D μ, Cone.Splits κ D μ → Weil.IsTower (Flow.snd GaussianFoundations.Motives.GalQ) D μ

variable [α.Integral]

theorem _root_.UnramifiedPlaces.Tower.eventually_product (H : UnramifiedPlaces.Tower α) {p : Nat.Primes} (h : o₀.IsOver p) : ∃ X : α.Extension (.prod GaussianFoundations.Motives.GalQ),
    ∀ (M : C.S.Covering) (l : Localisation X M) (Δ : Disc M.T.hat) (Y), Δ.Obeys Y → Y.H = ⊥ → ∃ (w : M.G ≃ₜ* WeilGroup p × S3) (ι : _),
      (∀ σ, (w σ).2 = Y.rot σ ∧ WeilGroup.weilToQuaternion (w σ) = Y.u σ ∧ (l.r σ).1.2 = PadicAbsoluteGaloisGroup.restrict ι (WeilGroup.gal (w σ).1)) ∧
        ∀ σ, l.r σ = 1 → Y.rot σ = 1 → σ = 1 := by
  obtain ⟨X, κ, A, tower⟩ := H
  refine ⟨X, fun M l Δ Y y b => ?_⟩
  obtain ⟨D, μ, S, d, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  obtain ⟨j, id⟩ : ∃ j : l.o.D ≃ₜ* D p, ∀ σ, (j σ).1 = σ := by rw [d]; exact ⟨.refl _, fun _ => rfl⟩
  obtain ⟨ι, w, usual, gal⟩ := (tower D μ S).exists_usual l.B.disc j (fun σ => congrArg _ (id σ)) (by simp only [id]; exact e)
  obtain ⟨w', f, u, -⟩ := usual.exists_product (fun V n => by
    filter_upwards [eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ _ fun g => ∀ σ : M.G, σ * g * σ⁻¹ ∈ V).1 (M.covers.small n)),
      (Spot.cyclic (l.local h y).periods).isOpen_inertia.mem_nhds (one_mem _)] with g k m
    exact k (o₀.pos_injective (by simpa using m))) l.r l.surjective (l.crossing Δ) y b
  exact ⟨w', ι, fun σ => ⟨by rw [f], u σ, by rw [f, ← gal, id]; rfl⟩, fun σ a b => w'.injective (by rw [map_one, f, a, b, map_one]; rfl)⟩

theorem _root_.UnramifiedPlaces.Tower.nonempty_largest (H : UnramifiedPlaces.Tower α) {p : Nat.Primes} (h : o₀.IsOver p) (k : ∃ M : C.S.Covering, M.HasHalf) : Nonempty (Largest C) := by
  obtain ⟨X, prod⟩ := H.eventually_product C h
  obtain ⟨M₀, half⟩ := k
  obtain ⟨M, ⟨l⟩, le⟩ := ((eventually_localisation C X).and (eventually_ge_atTop M₀)).exists
  obtain ⟨Δ, Y, y⟩ := exists_obeys M
  refine ⟨M, isTop_iff_isMax.2 fun N a => ?_, Δ, Y, y, half.bot le y⟩
  obtain ⟨j, r, b, c, back⟩ := Scaling.Covering.exists_tower a
  obtain ⟨Δ', Y', y'⟩ := exists_obeys N
  obtain ⟨-, -, -, one⟩ := prod N ⟨l.o, l.above, l.B, l.r.comp r, l.surjective.comp c.surjective, j.toOpHom.comp l.e, by simp [l.base, b],
    by simp [c.apply_map, l.equivariant], by simp [l.finite], fun Δ' => by
      rw [l.crossing Δ, Δ.crossing_covers Δ' c.isQuot.nearQuot, Measure.restrict_map l.r.continuous.measurable (.compl (.singleton _)),
        Measure.restrict_restrict_of_subset (by simp), ← Measure.restrict_map l.r.continuous.measurable (.compl (.singleton _)),
        Measure.map_map l.r.continuous.measurable r.continuous.measurable]; rfl⟩ Δ' Y' y' (half.bot (le.trans a) y')
  exact back ((injective_iff_map_eq_one r).2 fun σ z => one σ ((congrArg l.r z).trans (map_one _))
    (Shape.rot_eq_one (Scaling.Covering.HasHalf.tower ⟨Δ, Y, y, half.bot le y⟩ c y') z))

theorem _root_.UnramifiedPlaces.Tower.largest (H : UnramifiedPlaces.Tower α) (spin : α.HasSpin none) {p : Nat.Primes} (h : o₀.IsOver p) : Nonempty (Largest C) :=
  H.nonempty_largest C h (spin.exists_half_prime C h)

variable {C} in
theorem _root_.UnramifiedPlaces.Tower.exists_product (H : UnramifiedPlaces.Tower α) (T : Largest C) {p : Nat.Primes} (h : o₀.IsOver p) :
    ∃ w : T.M.G ≃ₜ* WeilGroup p × S3, ∀ σ, (w σ).2 = T.Y.rot σ ∧ WeilGroup.weilToQuaternion (w σ) = T.Y.u σ :=
  let ⟨X, k⟩ := H.eventually_product C h
  let ⟨w, _, e, _⟩ := k _ (T.localisation X) _ _ T.obeys T.bot; ⟨w, fun σ => ⟨(e σ).1, (e σ).2.1⟩⟩

end QuaternionForms.Translations
