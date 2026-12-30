import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.FibreTestBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceReduction

namespace FormsAsCovers.Summit.Far.Short

open Filter Main Fibres Summit.Boundary Layers Joint
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {mid : P → P} {g : Tests.Hecke.Good G.n C.N}

theorem Cases.mono {U p A} {B : (convex P).Convex → ∀ s : ℚ, Rig w s → Pick w → Set (P → ℝ) → ℝ → Prop} (h : Cases w mid U p A)
    (l : ∀ U s ρ c, ∀ a ≥ 0, A U s ρ c ∅ a → B U s ρ c ∅ a) : Cases w mid U p B :=
  ⟨fun s ρ c a z δ o => (h.1 s ρ c a z δ o).imp fun _ => .imp_right fun h u m => (h u m).imp fun _ => .imp_right (l _ s ρ c a z.le),
    (h.2.and (eventually_ge_atTop 0)).mono fun s ⟨h, z⟩ ρ c => l _ s ρ c _ (by unfold primeClassSize; positivity) (h ρ c)⟩

theorem Rig.HasLocalTestBound.more {s} {ρ : Rig w s} {c U U' D a} (h : ρ.HasLocalTestBound g c U D a) (l : IsConvex (U' - U)) : ρ.HasLocalTestBound g c U' D a :=
  Eventually.mono h fun _ h x concavity on => (h x concavity on).mono fun _ h k => h ((k.add l).congr fun _ => by simp)

theorem IsWhole.exists_cases (whole : IsWhole w mid) (raws : HasUnnormalisedClasses C) (good : g.v ∉ G.bad) (inscribes : X.NearlyContainsPolytopes) (less : ∀ p, X.weak (mid p) ≤ X.weak p) :
    ∃ U p, ∀ κ > 0, Cases w mid U p fun U _ ρ c D a => ρ.HasLocalTestBound g c U.1 D (κ * a) := by
  obtain ⟨⟨U, cU, p, far⟩, V, cV, parts⟩ := And.intro (whole.exists_goodPrime_bound raws good) (whole.exists_contracted raws good inscribes less)
  refine ⟨⟨U, cU⟩ + ⟨V, cV⟩, p, fun κ pos => ⟨fun s ρ c a z δ o => (parts s ρ c _ (mul_pos pos z) δ o).imp fun _ => .imp_right fun h u m => ?_,
    (far κ pos).2.mono fun s h ρ c => (h ρ c).more (cV.congr fun _ => by simp)⟩⟩
  obtain ⟨-, Φ, k, h⟩ := h u m
  exact ⟨⟨Φ, k.convex⟩, k, h.more (cU.congr fun _ => by simp)⟩

end FormsAsCovers.Summit.Far.Short
