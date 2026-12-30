import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.PlaneCubicComplement.Statement

namespace PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement

open Set Metric Complex Filter Topology
open scoped ComplexConjugate Real

noncomputable section

abbrev Poly : Type := MvPolynomial (Fin 3) ℂ

def pe (P : Poly) (x : V) : ℂ := MvPolynomial.eval x P

def gr (P : Poly) (x : V) : V := fun i => MvPolynomial.eval x (MvPolynomial.pderiv i P)

def size (P : Poly) (x : V) : ℝ := ‖x‖ ^ 3 / ‖pe P x‖

def Near (P : Poly) (ε : ℝ) : Set V := {y | ‖pe P y‖ < ε * ‖y‖ ^ 3}

def weierstrassCubicForm (a b : ℂ) (x : V) : ℂ :=
  x 1 ^ 2 * x 2 - (4 * x 0 ^ 3 - a * x 0 * x 2 ^ 2 - b * x 2 ^ 3)

def lat (ω : ℂ) : AddSubgroup ℂ where
  carrier := {l | ∃ m n : ℤ, l = m + n * ω}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

def IsSeparatedSubgroup (Λ : AddSubgroup ℂ) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ l ∈ Λ, ‖l‖ < d → l = 0

structure Theta (p : V → ℂ) where
  ω : ℂ
  k : ℝ
  Θ : ℂ → V
  im_pos : 0 < ω.im
  hk : k * ω.im = 3 * π
  diff : Differentiable ℂ Θ
  ne : ∀ u, Θ u ≠ 0
  cone : ∀ u, p (Θ u) = 0
  surj : ∀ x, x ≠ 0 → p x = 0 → ∃ τ u, x = exp τ • Θ u
  inj : ∀ u u' t : ℂ, Θ u' = t • Θ u → u' - u ∈ lat ω
  immersion₃ : ∀ u t : ℂ, deriv Θ u ≠ t • Θ u
  quasi : ∀ l : ℂ, l = 1 ∨ l = ω → ∃ b : ℝ, ∀ u,
    Θ (u + l) = exp (k * conj l * u + k * ‖l‖ ^ 2 / 2 + b * I) • Θ u

variable {P : Poly}

def Theta.nT (T : Theta (pe P)) (U ξ : ℂ) : V :=
  exp (-(T.k * conj U * ξ + T.k * ‖U‖ ^ 2 / 2)) • T.Θ (U + ξ)

def Theta.nv (T : Theta (pe P)) (U : ℂ) : V := star (gr P (T.nT U 0))

def Theta.Psi (T : Theta (pe P)) (U : ℂ) (a : V) : V :=
  exp (a 0) • (T.nT U (a 1) + a 2 • T.nv U)

def Theta.J (T : Theta (pe P)) (z : ℂ × ℂ × V) : V :=
  T.nT z.2.1 0 + exp (-z.1) • (T.nv z.2.1 + z.2.2)

structure Chart (T : Theta (pe P)) where
  r : ℝ
  ε : ℝ
  C : ℝ
  inv : ℂ → V → V
  r_pos : 0 < r
  r_le : r ≤ 1
  ε_pos : 0 < ε
  C_pos : 0 < C
  inj : ∀ U, InjOn (T.Psi U) (ball 0 r)
  diff : ∀ U, DifferentiableOn ℂ (inv U) (ball (T.nT U 0) ε)
  maps : ∀ U, MapsTo (inv U) (ball (T.nT U 0) ε) (ball 0 (r / 2))
  right : ∀ U, ∀ y ∈ ball (T.nT U 0) ε, T.Psi U (inv U y) = y
  lip : ∀ U, ∀ y ∈ ball (T.nT U 0) ε, ∀ y' ∈ ball (T.nT U 0) ε,
    ‖inv U y - inv U y'‖ ≤ C * ‖y - y'‖
  det : ∀ U ξ z z' : ℂ, ‖ξ‖ < r → ‖z‖ < r → ‖z'‖ < r →
    pe P (T.nT U ξ + z • T.nv U) = pe P (T.nT U ξ + z' • T.nv U) → z = z'

structure Retr (P : Poly) where
  ε : ℝ
  C : ℝ
  ρ : V → V
  ε_pos : 0 < ε
  C_pos : 0 < C
  half : C * ε ≤ 1 / 2
  cont : ContinuousOn ρ (Near P ε)
  smul : ∀ y ∈ Near P ε, ∀ t : ℂ, t ≠ 0 → ρ (t • y) = t • ρ y
  cone : ∀ y ∈ Near P ε, pe P (ρ y) = 0
  dir : ∀ y ∈ Near P ε, ∃ s : ℂ, ρ y = y + s • star (gr P y)
  close : ∀ y ∈ Near P ε, ‖ρ y - y‖ * ‖y‖ ^ 2 ≤ C * ‖pe P y‖

def RightHalfPlane (R : ℝ) : Set ℂ := {w | R < w.re}

structure EndCurve (T : Theta (pe P)) (ρ : Retr P) (R : ℝ) (c : ℂ → V) (τ u : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ c (RightHalfPlane R)
  one : ∀ w ∈ RightHalfPlane R, pe P (c w) = 1
  near : ∀ w ∈ RightHalfPlane R, c w ∈ Near P ρ.ε
  inf : ∀ B : ℝ, ∃ t : ℝ, ∀ w ∈ RightHalfPlane R, t ≤ w.re → B ≤ ‖c w‖
  contτ : ContinuousOn τ (RightHalfPlane R)
  continuousOn_u : ContinuousOn u (RightHalfPlane R)
  lift : ∀ w ∈ RightHalfPlane R, ρ.ρ (c w) = exp (τ w) • T.Θ (u w)
  same : ∀ w₁ ∈ RightHalfPlane R, ∀ w₂ ∈ RightHalfPlane R, c w₁ = c w₂ → ∀ᶠ s in 𝓝 (0 : ℂ), c (w₁ + s) = c (w₂ + s)

def NearHol (q : ℂ → ℂ) (W : Set ℂ) (δ η : ℝ) : Prop :=
  ∀ a ∈ W, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball a δ) ∧ ∀ s ∈ ball a δ, ‖q s - φ s‖ ≤ η

def Tay (q : ℂ → ℂ) (a : ℂ) (B e : ℝ) : Prop :=
  ∃ d : ℂ, ‖d‖ ≤ B ∧ ∀ s ∈ ball a 1, ‖q s - q a - d * (s - a)‖ ≤ B * ‖s - a‖ ^ 2 + e

def Conv (l : Filter ℕ) (q : ℕ → ℂ → ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ), Tendsto a l (𝓝 s) → Tendsto (fun j => q j (a j)) l (𝓝 (v s))

def Fine (l : Filter ℕ) (M : ℕ → ℝ) (q : ℕ → ℂ → ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ (a : ℕ → ℂ) (s : ℂ), Tendsto a l (𝓝 s) → ∀ L ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ x : ℂ, ‖x‖ ≤ L →
    ‖(M j : ℂ) * (q j (a j + x / M j) - q j (a j)) - deriv v s * x‖ ≤ ε

def ht (k : ℝ) (τ u : ℂ) : ℝ := 2 * τ.re + k * ‖u‖ ^ 2

def sg (k : ℝ) (U τ u : ℂ) : ℂ := τ + k * conj U * (u - U) + k * ‖U‖ ^ 2 / 2

structure Par where
  k : ℝ
  r : ℝ
  K : ℝ
  κ : ℝ
  D : ℝ
  Λ : Set ℂ
  k_pos : 0 < k
  r_pos : 0 < r
  K_pos : 0 < K
  κ_pos : 0 < κ
  κ_le : κ ≤ 1 / 2
  net : ∀ z : ℂ, ∃ l ∈ Λ, ‖z - l‖ ≤ D

structure CurveCoordinates where
  τ : ℂ → ℂ
  u : ℂ → ℂ
  σ : ℂ → ℂ → ℂ
  ξ : ℂ → ℂ → ℂ

def CurveCoordinates.h (c : CurveCoordinates) (k : ℝ) (w : ℂ) : ℝ := ht k (c.τ w) (c.u w)

def dom (u : ℂ → ℂ) (r : ℝ) (W : Set ℂ) (U : ℂ) : Set ℂ := {w | w ∈ W ∧ ‖u w - U‖ < r}

def Tiny (k r κ : ℝ) (W : Set ℂ) (τ u : ℂ → ℂ) : Prop :=
  ∀ (w : ℂ) (ρ B : ℝ), 0 < ρ → ball w ρ ⊆ W → (∀ s ∈ ball w ρ, ht k (τ s) (u s) ≤ B) →
    ∀ s ∈ ball w (κ * ρ * Real.exp ((ht k (τ w) (u w) - B) / 2)), ‖u s - u w‖ < r

structure Core (q : Par) (W : Set ℂ) (c : CurveCoordinates) : Prop where
  isOpen : IsOpen W
  contτ : ContinuousOn c.τ W
  continuousOn_u : ContinuousOn c.u W
  one_le : ∀ w ∈ W, 1 ≤ c.h q.k w
  holσ : ∀ U, DifferentiableOn ℂ (c.σ U) (dom c.u q.r W U)
  holξ : ∀ U, DifferentiableOn ℂ (c.ξ U) (dom c.u q.r W U)
  nearσ : ∀ U, ∀ w ∈ dom c.u q.r W U,
    ‖c.σ U w - sg q.k U (c.τ w) (c.u w)‖ ≤ q.K * Real.exp (-c.h q.k w)
  nearξ : ∀ U, ∀ w ∈ dom c.u q.r W U, ‖c.ξ U w - (c.u w - U)‖ ≤ q.K * Real.exp (-c.h q.k w)
  small : Tiny q.k q.r q.κ W c.τ c.u
  tangent : ∀ U, ∀ l ∈ q.Λ, ∃ θ : ℝ, ∀ w₁ ∈ dom c.u q.r W U, ∀ w₂ ∈ dom c.u q.r W (U + l),
    ∀ n : ℤ, c.ξ U w₁ = c.ξ (U + l) w₂ → c.σ U w₁ - c.σ (U + l) w₂ = θ * I + n * (2 * π * I) →
      deriv (c.σ U) w₁ * deriv (c.ξ (U + l)) w₂ = deriv (c.σ (U + l)) w₂ * deriv (c.ξ U) w₁

def Good (k : ℝ) (c : CurveCoordinates) (w : ℂ) (ρ : ℝ) : Prop :=
  ∀ s ∈ ball w ρ, k * ‖c.u s - c.u w‖ ^ 2 ≤ c.h k w / 100 ∧
    ‖c.τ s - c.τ w + k * conj (c.u w) * (c.u s - c.u w)‖ ≤ c.h k w / 100

structure Blow (q : Par) (l : Ultrafilter ℕ) (W : ℕ → Set ℂ) (c : ℕ → CurveCoordinates) (M : ℕ → ℝ)
    (v T : ℂ → ℂ) : Prop where
  core : ∀ j, Core q (W j) (c j)
  top : Tendsto M l atTop
  big : ∀ R B : ℝ, ∀ᶠ j in l, ball 0 R ⊆ W j ∧ ∀ s ∈ ball (0 : ℂ) R, B ≤ (c j).h q.k s
  differentiable_v : Differentiable ℂ v
  diffT : Differentiable ℂ T
  converges_v : Conv l (fun j s => (c j).u s / M j) v
  convT : Conv l (fun j s => (c j).τ s / (M j : ℂ) ^ 2) T
  fine_v : Fine l M (fun j s => (c j).u s / M j) v
  fineT : Fine l M (fun j s => (c j).τ s / (M j : ℂ) ^ 2) T

def slopeData (k : ℝ) (T v : ℂ → ℂ) (s : ℂ) : ℂ := deriv T s / deriv v s + k * conj (v s)

def Claim (k : ℝ) (T v : ℂ → ℂ) : Prop :=
  ∀ s₁ s₂ : ℂ, deriv v s₁ ≠ 0 → deriv v s₂ ≠ 0 → ht k (T s₁) (v s₁) = ht k (T s₂) (v s₂) →
    slopeData k T v s₁ = slopeData k T v s₂

structure IsAutomorphismGraph (P : Poly) (R : V → V → Prop) : Prop where
  ne : ∀ x y, R x y → pe P x ≠ 0 ∧ pe P y ≠ 0
  smul : ∀ x y, R x y → ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → R (a • x) (b • y)
  right : ∀ x y y', R x y → R x y' → ∃ b : ℂ, y' = b • y
  left : ∀ x x' y, R x y → R x' y → ∃ a : ℂ, x' = a • x
  hol : ∀ x, pe P x ≠ 0 → ∃ F : V → V, ∀ᶠ x' in 𝓝 x, DifferentiableAt ℂ F x' ∧ R x' (F x')
  hol' : ∀ y, pe P y ≠ 0 → ∃ G : V → V, ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ G y' ∧ R (G y') y'

def IsGraphPair (f : X P → X P) (x y : V) : Prop := ∃ p : X P, Over p x ∧ Over (f p) y

def CubeOrbit {E : Type} (R : E → V → Prop) (z : E) : Prop :=
  ∀ a, R z a → a ≠ 0 ∧ ∀ b, R z b ↔ ∃ ε : ℂ, ε ^ 3 = 1 ∧ b = ε • a

def Dom (R e : ℝ) : Set (ℂ × ℂ × V) := {z | R < z.1.re ∧ ‖z.2.2‖ < e}

structure Discs (T : Theta (pe P)) (R e : ℝ) : Prop where
  e_pos : 0 < e
  ne : ∀ z ∈ Dom R e, pe P (T.J z) ≠ 0
  rate : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z ∈ Dom R e,
    a * Real.exp z.1.re ≤ size P (T.J z) ∧ size P (T.J z) ≤ b * Real.exp z.1.re
  inj : ∀ (w₁ w₂ t : ℂ) (b : ℂ × V), ‖b.2‖ < e → T.J (w₂, b) = t • T.J (w₁, b) →
    ∃ m : ℤ, w₂ = w₁ + m * (2 * π * I)

structure Fam (T : Theta (pe P)) (ρ : Retr P) (G : V → V → Prop) (R e : ℝ)
    (Y : ℂ × ℂ × V → V) (τ u : ℂ × ℂ × V → ℂ) : Prop where
  discs : Discs T R e
  contY : ContinuousOn Y (Dom R e)
  contτ : ContinuousOn τ (Dom R e)
  continuousOn_u : ContinuousOn u (Dom R e)
  rel : ∀ z ∈ Dom R e, G (T.J z) (Y z)
  one : ∀ z ∈ Dom R e, pe P (Y z) = 1
  near : ∀ z ∈ Dom R e, Y z ∈ Near P ρ.ε
  lift : ∀ z ∈ Dom R e, ρ.ρ (Y z) = exp (τ z) • T.Θ (u z)
  hol : ∀ b : ℂ × V, ‖b.2‖ < e → DifferentiableOn ℂ (fun w => Y (w, b)) (RightHalfPlane R)
  inf : ∀ B : ℝ, ∃ t : ℝ, ∀ z ∈ Dom R e, t ≤ z.1.re → B ≤ ‖Y z‖

def PunctureMonodromy (R e : ℝ) (Y : ℂ × ℂ × V → V) (τ u : ℂ × ℂ × V → ℂ) (n : ℤ) : Prop :=
  ∀ z ∈ Dom R e, u (z.1 + 2 * π * I, z.2) = u z ∧
    τ (z.1 + 2 * π * I, z.2) = τ z + 2 * π * I * (n / 3) ∧
    Y (z.1 + 2 * π * I, z.2) = exp (2 * π * I * (n / 3)) • Y z

end

end PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement
