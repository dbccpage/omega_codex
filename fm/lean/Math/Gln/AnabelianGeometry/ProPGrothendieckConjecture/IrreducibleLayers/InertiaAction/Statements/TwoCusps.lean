import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F G : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G] (A : FilledCuspSurfaceGroup p g n P F) (x : Multiplicative ℤ_[p] →ₜ* P)
def TwoCuspSubgroup : Subgroup P := (Subgroup.closure {x (ofAdd 1), A.c 1}).topologicalClosure
def VanishesOnCuspTuples {j : ℕ} {R : Type} [Zero R] (φ : (Fin j → F) → R) : Prop := ∀ s : Fin j → Multiplicative ℤ_[p], φ (A.φ ∘ x ∘ s) = 0
abbrev cj (s : Multiplicative ℤ_[p]) {j : ℕ} (t : Fin j → F) : Fin j → F := MulAut.conj (A.φ (x s)) ∘ t
variable (σ : G →* MulAut P) (ac : G →* MulAut F) (χ : G →* ℤ_[p]ˣ) (C : Multiplicative ℤ_[p] →ₜ* G)
structure IsTwoCuspAction : Prop where
  ct : Continuous fun z : G × P => σ z.1 z.2
  ph : ∀ e q, A.φ (σ e q) = ac e (A.φ q)
  sx : ∀ e t, σ e (x (ofAdd t)) = x (ofAdd (χ e * t))
  sy : ∀ e, ∃ κ ∈ A.N, ∀ t, σ e (A.c t) = κ * A.c (χ e * t) * κ⁻¹
  cc : ∀ e t, e * C (ofAdd t) * e⁻¹ = C (ofAdd (χ e * t))
  ac1 : ∀ s, χ (C s) = 1 ∧ ac (C s) = MulAut.conj (A.φ (x s))
  inf : ∃ e, ¬ IsOfFinOrder (χ e)
  lf : ∀ e q t, t ≠ 1 → ac e t = q * t * q⁻¹ → IsOfFinOrder (χ e)
end
def ForallCuspSetting (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] (A : FilledCuspSurfaceGroup p g n P F), KernelMeasureFiltration A → (Multiplicative ℤ_[p] →ₜ* P) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (Λ : KernelMeasureFiltration A) (x : Multiplicative ℤ_[p] →ₜ* P), Λ.J1 → Λ.J2 →
    Function.Injective (A.φ ∘ x) → (∀ q s, s ≠ 1 → Commute q (A.φ (x s)) → ∃ t, q = A.φ (x t)) → T p g n P F A Λ x
def CuspRetraction : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [Pf F] (c : Multiplicative ℤ_[p] → F), Continuous c → c.Injective → ∃ r, Continuous r ∧ Function.LeftInverse r c
def InvariantMeasuresOnCusp : Prop := ForallCuspSetting fun p _ _ _ _ F _ _ _ _ _ A _ x => ∀ j (m : TestFunctionFunctional p (Fin j → F)) k s, s ≠ 1 → IsPadicMeasure₂ m → (∀ φ ψ, IsScaledPullback 1 (cj A x s) φ ψ → m k φ = m k ψ) → ∀ φ : LocallyConstant _ _, VanishesOnCuspTuples A x φ → m k φ = 0
def SU : Prop := ForallCuspSetting fun _ _ _ _ _ _ _ _ _ _ _ A Λ x => ∀ j, ∀ f ∈ Λ.H (j + 1), (∀ k (φ : LocallyConstant _ _), VanishesOnCuspTuples A x φ → Λ.pr (j + 1) f k φ = 0) → ∃ t ∈ TwoCuspSubgroup A x, t⁻¹ * f ∈ Λ.H (j + 2)
def CuspBoundaries : Prop := ForallCuspSetting fun _ _ _ _ _ _ _ _ _ _ _ A Λ x => ∀ j, ∀ f ∈ Λ.H (j + 1), (∀ k φ, IsScaledPullback 1 (cj A x (ofAdd 1)) φ φ → Λ.pr (j + 1) f k φ = 0) →
  ∃ h ∈ Λ.H (j + 1), Bd 1 (cj A x (ofAdd 1)) (Λ.pr (j + 1) f) (Λ.pr (j + 1) h)
def TwoCuspsFree : Prop := ForallCuspSetting fun p _ _ _ P _ _ _ _ _ _ A _ x => ∀ (T : Type) [Group T] [TopologicalSpace T] [Pf T] (B : FreePair₂ p T) (t : T →ₜ* P), (∀ s, t (B.x s) = x s ∧ t (B.y s) = A.c s.toAdd) → Function.Injective t
def ThirdCuspExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : Type) [Group T] [TopologicalSpace T] [Pf T] (B : FreePair₂ p T) (_ : CuspidalExtension.ProPSurfaceGroup p 0 3 T) (z : Multiplicative ℤ_[p] →ₜ* T), B.ex (z (ofAdd 1)) = ofAdd (-1) → B.ey (z (ofAdd 1)) = ofAdd (-1) →
  ∃ (S : CuspidalExtension.ProPSurfaceGroup p 0 3 T) (a b : T), ∀ s, S.c 0 s = a * B.x s * a⁻¹ ∧ S.c 1 s = b * B.y s * b⁻¹ ∧ S.c 2 s = z s
def ForallTwoCuspAction (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G], FilledCuspSurfaceGroup p g n P F → (Multiplicative ℤ_[p] →ₜ* P) →
    (G →* MulAut P) → (G →* ℤ_[p]ˣ) → (Multiplicative ℤ_[p] →ₜ* G) → Prop) : Prop :=
  ForallCuspSetting fun p _ g n P F _ _ _ _ _ A _ x => ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G] σ ac χ C, IsTwoCuspAction A x σ ac χ C → T p g n P F G A x σ χ C
def FixesConjugateOfLastCusp : Prop := ForallTwoCuspAction fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ σ _ C => ∃ k ∈ A.N, σ (C (ofAdd 1)) (k * A.c 1 * k⁻¹) = k * A.c 1 * k⁻¹
def LastCuspFixedPoints : Prop := ForallTwoCuspAction fun _ _ _ _ _ _ G _ _ _ _ _ _ _ A x σ χ C => σ (C (ofAdd 1)) (A.c 1) = A.c 1 → (∀ s ≠ 1, ∀ f ∈ A.N, σ (C s) f = f → f ∈ TwoCuspSubgroup A x) ∧
  (∀ e, ∃ κ ∈ TwoCuspSubgroup A x, σ e (A.c 1) = κ * A.c (χ e) * κ⁻¹) ∧ (∀ f ∈ A.N, ∀ t, σ (C (ofAdd 1)) (f * x (ofAdd 1)) = A.c t * (f * x (ofAdd 1)) * (A.c t)⁻¹ → t = 0) ∧
  ∀ D : Subgroup G, D.Normal → MarkedExtensions₂.IsTopologicallyFinitelyGenerated₂ D → D ≤ χ.ker → ∀ e ∈ D, σ e (A.c 1) = A.c 1
def OfB : Prop := (CuspRetraction → SU) ∧ (CuspRetraction → InvariantMeasuresOnCusp → CuspBoundaries) ∧ (CuspRetraction → TwoCuspsFree) ∧ (InvariantMeasuresOnCusp → SU → CuspBoundaries → FixesConjugateOfLastCusp ∧ LastCuspFixedPoints)
end ProPGrothendieck.MarkedExtensions₂.T
