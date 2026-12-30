import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section

def Alg_Cut : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (u : Gen g n → Rˣ), surfaceRelator₄ u = 1 →
    (∀ a : Gen g n → R, foxRelatorValue u a = a ⬝ᵥ rho u) ∧ bd u ⬝ᵥ rho u = 0 ∧ (∀ c : Fin n, IsUnit (rho u (gx c))) ∧
    (∀ a w : Gen g n → R, cup u a w = a ⬝ᵥ (CupProductMatrix u *ᵥ w)) ∧
    (∀ a : Gen g n → R, cup u a (cb u) = foxRelatorValue u a) ∧
    (∀ w : Gen g n → R, cup u (bd u) w = -foxRelatorValue u⁻¹ (UnderlyingCochain u w)) ∧
    (∀ w w' : Gen g n → R, cup u (UnderlyingCochain u⁻¹ w') w + cup u⁻¹ (UnderlyingCochain u w) w' =
      -(foxRelatorValue u (UnderlyingCochain u⁻¹ w') * foxRelatorValue u⁻¹ (UnderlyingCochain u w))) ∧
    (∀ a w : Gen g n → R, UnderlyingCochain u w = 0 → cup u a w = ∑ c : Fin n, w (gx c) * a (gx c)) ∧
    (u = 1 → ∀ a w : Gen g n → R, cup u a w = ∑ c : Fin n, w (gx c) * a (gx c) +
      ∑ i : Fin g, (a (ga i) * w (gb i) - a (gb i) * w (ga i)))

def Map_Cut : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] (θ : R →+* R') (g n : ℕ) (u : Gen g n → Rˣ)
    (u' : Gen g n → R'ˣ), (∀ s : Gen g n, θ (u s) = u' s) → ∀ a b : Gen g n → R,
    (ev u' (θ ∘ a) (θ ∘ b)).a = θ (ev u a b).a ∧ (ev u' (θ ∘ a) (θ ∘ b)).z = θ (ev u a b).z

def Det_Cut : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (u : Gen g n → Rˣ), surfaceRelator₄ u = 1 → IsUnit (CupProductMatrix u).det

variable (p : ℕ) [Fact p.Prime]

def Dense_Cut : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (g n : ℕ) (s : Gen g n → V), ProP p V → Pres p s →
    Dense (Subgroup.closure (Set.range s) : Set V)

def Sec_Cut : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (g n : ℕ) (s : Gen g n → V), ProP p V → Pres p s →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R], IsCoef p R →
    ∀ ψ : V →* Rˣ, Continuous (fun v : V => (ψ v : R)) → ∀ c : V → V → R,
      Continuous (fun q : V × V => c q.1 q.2) → c 1 1 = 0 →
      (∀ v w x : V, c v w + c (v * w) x = ψ v * c w x + c v (w * x)) →
      ∀ Z : FreeGroup (Gen g n) → R,
        (∀ v w : FreeGroup (Gen g n), Z (v * w) = Z v + ψ (FreeGroup.lift s v) * Z w +
          c (FreeGroup.lift s v) (FreeGroup.lift s w)) →
        Z (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = 0 →
        ∃ z : V → R, Continuous z ∧ (∀ v w : V, z (v * w) = z v + ψ v * z w + c v w) ∧
          ∀ j : Gen g n, z (s j) = Z (FreeGroup.of j)
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality
