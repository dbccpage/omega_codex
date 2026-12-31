import Gln.AnabelianGeometry.ReciprocityLaw.LObjectStatement
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open NumberField Filter Matrix Polynomial Function CompletedGroupRing
open scoped PowerSeries Classical

section complexes
variable {A B ι : Type} [Ring A] [Ring B] [Fintype ι]

structure IsExact (π : A →+* B) (x D : ι → A) : Prop where
  surjective : Surjective π
  exact₀ : ∀ a, π a = 0 ↔ ∃ u, x ⬝ᵥ u = a
  exact₁ : ∀ u, x ⬝ᵥ u = 0 ↔ ∃ t, ∀ i, D i * t = u i
  injective : ∀ t, (∀ i, D i * t = 0) → t = 0

structure Lift (x D : ι → A) (a : A) where
  F₁ : Matrix ι ι A
  F₂ : A
  comm₁ : x ᵥ* F₁ = a • x
  comm₂ : F₁ *ᵥ D = fun i => D i * F₂

def Lift.value {x D : ι → A} {a : A} (F : Lift x D a) {S k : Type} [Finite S] [Field k]
    (r : A → Matrix S S k) : k⟦X⟧ :=
  letI := Fintype.ofFinite S
  ((comp ι ι S S k (F.F₁.map r)).charpolyRev : k⟦X⟧) *
    (((r a).charpolyRev : k⟦X⟧) * ((r F.F₂).charpolyRev : k⟦X⟧))⁻¹

end complexes

def TransferUnique : Prop :=
  ∀ (A B : Type) [Ring A] [Ring B] (π : A →+* B) (b : B) (x y : K₁ A),
    IsTransfer π b x → IsTransfer π b y → x = y

def TransferOfProduct : Prop :=
  ∀ (A B ι P : Type) [Ring A] [Ring B] [Fintype ι] [LinearOrder P] (π : A →+* B) (x D : ι → A),
    IsExact π x D → ∀ (a : P → A) (F : ∀ v, Lift x D (a v)),
    ∃ y, IsTransfer (MvPowerSeries.map π) (zetaProduct fun v => π (a v)) y ∧
      ∀ (S k : Type) [Fintype S] [DecidableEq S] [Field k] (r : A →+* Matrix S S k),
        HasValue y r (eulerProduct fun v => (F v).value r)

def HasDeterminant {k V : Type} [Field k] [AddCommGroup V] [Module k V] (W : Set V) (F : V → V)
    (Q : k[X]) : Prop :=
  ∃ (N : ℕ) (b : Fin N → V) (M : Matrix (Fin N) (Fin N) k), LinearIndependent k b ∧
    W = Submodule.span k (Set.range b) ∧ (∀ j, F (b j) = ∑ i, M i j • b i) ∧ M.charpolyRev = Q

structure Presentation {K : Type} [Field K] (X : Extension K) where
  (g n : ℕ)
  (a b : Fin g → X.Δ)
  c : Fin n → X.Δ
  hyperbolic : 2 < 2 * g + n
  isPresentation : IsSurfacePresentation a b c
  cuspGroups : X.cuspGroups = {I | ∃ (i : Fin n) (d : X.Δ),
    I = (Subgroup.zpowers ((d * c i * d⁻¹ : X.Δ) : X.E)).topologicalClosure}

def foxDerivative {G A : Type} [Group G] [Ring A] (r : G →* A) {g n : ℕ} (a b : Fin g → G)
    (c : Fin n → G) : (Fin g ⊕ Fin g) ⊕ Fin n → A :=
  let tail (j : Fin g) : G :=
    ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).drop (j + 1)).prod * (List.ofFn c).prod
  Sum.elim (Sum.elim (fun j => (r (b j) - 1) * r ((a j)⁻¹ * (b j)⁻¹ * tail j))
    fun j => (r (a j)⁻¹ - 1) * r ((b j)⁻¹ * tail j)) fun i => r ((List.ofFn c).drop (i + 1)).prod

section extension
variable {K : Type} [Field K] {X : Extension K} (p : Presentation X) (ℓ : ℕ) [Fact ℓ.Prime]

def Presentation.row (i : (Fin p.g ⊕ Fin p.g) ⊕ Fin p.n) : CompletedGroupRing ℓ X.E :=
  CompletedGroupRing.of ℓ (Sum.elim (Sum.elim p.a p.b) p.c i).1 - 1

def Presentation.column : (Fin p.g ⊕ Fin p.g) ⊕ Fin p.n → CompletedGroupRing ℓ X.E :=
  foxDerivative ((CompletedGroupRing.of ℓ).comp X.Δ.subtype) p.a p.b p.c

abbrev Presentation.Lift (e : X.E) : Type :=
  LObject.Lift (p.row ℓ) (p.column ℓ) (CompletedGroupRing.of ℓ e)

def Presentation.ActsOnTop (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ) : Prop :=
  ∀ (e : X.E) (F : p.Lift ℓ e), CompletedGroupRing.map ℓ X.proj X.continuous F.F₂ =
    (ε (X.proj e)).val • CompletedGroupRing.of ℓ (X.proj e)

def Presentation.ActsOnCusps (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ) : Prop :=
  ∀ (e : X.E) (i : Fin p.n), ∃ (j : Fin p.n) (d : X.Δ), (e * p.c i * e⁻¹, (ε (X.proj e)).val) ∈
    closure (Set.range fun m : ℤ => ((d * p.c j * d⁻¹ : X.Δ).1 ^ m, (m : ℤ_[ℓ])))

variable (Y : X.Level)

def cocycles : Set (X.Δ → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) :=
  {f | Continuous f ∧ ∀ x y s, f (x * y) s = f x (y.1 • s) + f y s}

def OnCocycles (e : X.E) (Q : ℚ_[ℓ][X]) : Prop :=
  HasDeterminant (cocycles ℓ Y) (fun f x s => f (MulAut.conjNormal e x) (e • s)) Q

def OnFunctions (e : X.E) (Q : ℚ_[ℓ][X]) : Prop :=
  HasDeterminant (Set.univ : Set (X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ])) (fun f s => f (e • s)) Q

def OnInvariants (e : X.E) (Q : ℚ_[ℓ][X]) : Prop :=
  HasDeterminant {f : X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ] | ∀ d ∈ X.Δ, ∀ s, f (d • s) = f s}
    (fun f s => f (e • s)) Q

def OnCohomology (r : Y.R) (Q : ℚ_[ℓ][X]) : Prop :=
  HasDeterminant {f : Y.proj.ker → ℚ_[ℓ] | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
    (fun f x => f (MulAut.conjNormal r x)) Q

def AreCycles {ι : Type} (σ : GaloisGroup K) (f : ι → ℕ) (r : ι → Y.R) : Prop :=
  ∃ t : ι → GaloisGroup K, (∀ i, 0 < f i ∧ X.proj (r i) = (t i)⁻¹ * σ ^ f i * t i) ∧
    Bijective fun x : Σ i, Fin (f i) =>
      (QuotientGroup.mk (σ ^ x.2.1 * t x.1) : GaloisGroup K ⧸ Y.R.toSubgroup.map X.proj)

end extension

def FoxResolution : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : Presentation X) (ℓ : ℕ)
    [Fact ℓ.Prime], IsExact (CompletedGroupRing.map ℓ X.proj X.continuous) (p.row ℓ) (p.column ℓ)

def ValueOnCocycles : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : Presentation X) (ℓ : ℕ)
    [Fact ℓ.Prime] (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ), (p.n = 0 → p.ActsOnTop ℓ ε) →
    ∀ (Y : X.Level) (e : X.E) (F : p.Lift ℓ e) (Z M I : ℚ_[ℓ][X]), OnCocycles ℓ Y e Z →
    OnFunctions ℓ Y e M → OnInvariants ℓ Y e I →
    F.value (permutation ℓ Y.R) * (M : ℚ_[ℓ]⟦X⟧) *
      (if p.n = 0 then I.aeval (((ε (X.proj e)).val : ℚ_[ℓ]) • (PowerSeries.X : ℚ_[ℓ]⟦X⟧)) else 1) =
        (Z : ℚ_[ℓ]⟦X⟧)

def Shapiro : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → ∀ (ℓ : ℕ)
    [Fact ℓ.Prime] (Y : X.Level) (e : X.E) (ι : Type) [Fintype ι] (f : ι → ℕ) (r : ι → Y.R)
    (Q : ι → ℚ_[ℓ][X]), AreCycles Y (X.proj e) f r → (∀ i, OnCohomology ℓ Y (r i) (Q i)) →
    ∃ Z M, OnCocycles ℓ Y e Z ∧ OnFunctions ℓ Y e M ∧ OnInvariants ℓ Y e (∏ i, (1 - .X ^ f i)) ∧
      Z * ∏ i, (1 - .X ^ f i) = M * ∏ i, (Q i).comp (.X ^ f i)

def CuspSequence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : Presentation X) (ℓ : ℕ) [Fact ℓ.Prime] (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ), p.n ≠ 0 →
    p.ActsOnCusps ℓ ε → ∀ (Y : X.Level) (V : Y.Layer ℓ) (r : Y.R), Y.cusps.Finite ∧
    ∃ Q, OnCohomology ℓ Y r Q ∧ Q * (1 - ((ε (X.proj r)).val : ℚ_[ℓ]) • .X) =
      (V.ρ (Y.proj r)).val.charpolyRev * Y.cuspFactor r (((ε (X.proj r)).val : ℚ_[ℓ]) • .X)

def FrobeniusCycles : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (Y : X.Level),
    ∀ᶠ v : Place K in cofinite, Finite {w : Place Y.L // w.asIdeal.LiesOver v.asIdeal} ∧
      ∀ σ, IsFrobenius v σ → ∃ r : {w : Place Y.L // w.asIdeal.LiesOver v.asIdeal} → Y.R,
        (∀ w, IsFrobenius w.1 (Y.proj (r w))) ∧
        AreCycles Y σ (fun w => w.1.asIdeal.inertiaDeg (𝓞 K)) r

def TopCharacter : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : Presentation X) (ℓ : ℕ)
    [Fact ℓ.Prime], p.n = 0 → ∃ ε, p.ActsOnTop ℓ ε

def CuspCharacter : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (p : Presentation X) (ℓ : ℕ) [Fact ℓ.Prime], p.n ≠ 0 → ∃ ε, p.ActsOnCusps ℓ ε

def TopCyclotomic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K →
    ∀ (p : Presentation X) (ℓ : ℕ) [Fact ℓ.Prime] (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ), p.n = 0 →
    p.ActsOnTop ℓ ε → ∀ σ, ε σ = cyclotomicCharacter _ ℓ σ.toRingEquiv

def CuspCyclotomic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K →
    ∀ (p : Presentation X) (ℓ : ℕ) [Fact ℓ.Prime] (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ), p.n ≠ 0 →
    p.ActsOnCusps ℓ ε → ∀ σ, ε σ = cyclotomicCharacter _ ℓ σ.toRingEquiv

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
