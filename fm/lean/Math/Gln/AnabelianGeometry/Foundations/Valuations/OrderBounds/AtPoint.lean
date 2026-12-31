import Mathlib

namespace PadicSections.G.OrderBoundAtPoint

open Matrix

structure FrobeniusPsiRing where
  Γ : Type
  [cr : CommRing Γ]
  (p Q : ℕ)
  (π y : Γ)
  φ : Γ →+* Γ
  ψ : Γ →+ Γ
attribute [instance] FrobeniusPsiRing.cr
abbrev FrobeniusPsiRing.M (A : FrobeniusPsiRing) : Type := Matrix (Fin 2) (Fin 2) A.Γ
variable (A : FrobeniusPsiRing)
def FrobeniusPsiRing.IsAdmissibleFrobeniusRing : Prop := A.p.Prime ∧ (∃ a : ℕ, 1 ≤ a ∧ A.Q = A.p ^ a) ∧ IsDomain A.Γ ∧ (Ideal.span {A.π}).IsMaximal ∧ IsAdicComplete (Ideal.span {A.π}) A.Γ ∧
  A.π ∣ (A.p : A.Γ) ∧ (A.p : A.Γ) ≠ 0 ∧ A.φ A.π = A.π ∧ (∀ x, A.π ∣ A.φ x - x ^ A.Q) ∧ A.φ A.y = A.y ^ A.Q ∧ IsUnit A.y ∧
  (∀ x, ∃! c : Fin A.Q → A.Γ, x = ∑ i, A.φ (c i) * A.y ^ (i : ℕ)) ∧ ∀ (x : A.Γ) (i : ℕ), i < A.Q → A.ψ (A.φ x * A.y ^ i) = if i = 0 then x else 0
def IsLocalSubringWithParameter (R : Subring A.Γ) (t : A.Γ) : Prop := A.π ∈ R ∧ A.y ∈ R ∧ t ∈ R ∧ IsUnit t ∧ (∀ r ∈ R, t * r ≠ 1) ∧ (∀ r ∈ R, A.φ r ∈ R) ∧
  (∀ c : Fin A.Q → A.Γ, ∑ i, A.φ (c i) * A.y ^ (i : ℕ) ∈ R → ∀ i, c i ∈ R) ∧ (∀ x, A.π * x ∈ R → x ∈ R) ∧
  (∀ x, IsUnit x → ∃ (m m' : ℕ) (u : Rˣ), A.π ∣ t ^ m * x - t ^ m' * ((u : R) : A.Γ)) ∧ ∀ x, (∀ n : ℕ, ∃ r ∈ R, A.π ^ n ∣ x - r) → x ∈ R
def Lc (R : Subring A.Γ) (t : A.Γ) : Prop := IsLocalSubringWithParameter A R t ∧ (∀ r ∈ R, ∃ s ∈ R, A.φ r - r = t * s) ∧ ∀ (x : ℕ → A.Γ) (U : Ultrafilter ℕ), (∀ n, x n ∈ R) →
  ∃ z ∈ R, ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ r ∈ R, ∃ s ∈ R, x n - z = A.π ^ k * r + t ^ k * s
def HasEntriesInSubring₂ (R : Subring A.Γ) (Φ : A.M) : Prop := ∀ i j, Φ i j ∈ R
def IsTriangularForm (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) : Prop := Φ * (P : A.M).map A.φ = (P : A.M) * !![(b : A.Γ), B; 0, (A.Q : A.Γ) * c]
def IsNormalTriangularForm (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) : Prop := IsTriangularForm A Φ P b c B ∧ A.ψ (B * ((b⁻¹ : A.Γˣ) : A.Γ)) = 0
def U0 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ (Φ : A.M) (u : A.Γˣ), Φ.det = (A.Q : A.Γ) * u → (∃ i j, IsUnit ((Φ * Φ.map A.φ) i j)) → ∃ P b c B, IsNormalTriangularForm A Φ P b c B
def UnitRootLineUnique : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ Φ P b c B, IsTriangularForm A Φ P b c B → (∀ P' b' c' B', IsTriangularForm A Φ P' b' c' B' → ∃ x z : A.Γˣ,
    (b' : A.Γ) * x = A.φ x * b ∧ (c' : A.Γ) * z = A.φ z * c) ∧ ∀ S : A.Mˣ, IsTriangularForm A (((S⁻¹ : A.Mˣ) : A.M) * Φ * (S : A.M).map A.φ) (S⁻¹ * P) b c B
def OrdinaryTriangularFormExists : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, IsLocalSubringWithParameter A R t → ∀ Φ Ψ : A.M, HasEntriesInSubring₂ A R Φ → HasEntriesInSubring₂ A R Ψ → Φ * Ψ = (A.Q : A.Γ) • (1 : A.M) → ∀ u : A.Γˣ,
  Φ.det = (A.Q : A.Γ) * u → ((u : A.Γ) ∈ R ∧ ((u⁻¹ : A.Γˣ) : A.Γ) ∈ R) ∧ ((∃ i j, ∃ r ∈ R, (Φ * Φ.map A.φ) i j * r = 1) → ∃ P b c B, IsTriangularForm A Φ P b c B ∧
    HasEntriesInSubring₂ A R (P : A.M) ∧ HasEntriesInSubring₂ A R ((P⁻¹ : A.Mˣ) : A.M) ∧ (b : A.Γ) ∈ R ∧ ((b⁻¹ : A.Γˣ) : A.Γ) ∈ R ∧ B ∈ R)
def IsPsiStableLatticeModPower (R : Subring A.Γ) (t : A.Γ) (c : A.Γˣ) (n : ℕ) (N : Submodule R A.Γ) : Prop := (∀ x, A.π ^ n * x ∈ N) ∧
  (∃ m : ℕ, t ^ m ∈ N ∧ ∀ x ∈ N, ∃ r ∈ R, A.π ^ n ∣ t ^ m * x - r) ∧ ∀ x ∈ N, A.ψ (x * ((c⁻¹ : A.Γˣ) : A.Γ)) ∈ N
def ForallCompactRationalPoint (P : ∀ (A : FrobeniusPsiRing) (_ : Subring A.Γ) (_ : A.Γ), Prop) : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, Lc A R t → P A R t
def PsiStableSubmodulesExist : Prop := ForallCompactRationalPoint fun A R t => ∀ c : A.Γˣ, (∀ n, ∃ N, IsPsiStableLatticeModPower A R t c n N) → ∃ D : ℕ → Submodule R A.Γ, ∀ n, IsPsiStableLatticeModPower A R t c n (D n) ∧
  (∀ N, IsPsiStableLatticeModPower A R t c n N → D n ≤ N) ∧ D (n + 1) ≤ D n ∧ ∀ x ∈ D n, (∃ x' ∈ D n, A.ψ (x' * ((c⁻¹ : A.Γˣ) : A.Γ)) = x) ∧ ∃ x' ∈ D (n + 1), A.π ^ n ∣ x - x'
def IsPsiSurjectiveSubmodule (R : Subring A.Γ) (c : A.Γˣ) (D : Submodule R A.Γ) : Prop := D ≠ ⊥ ∧ (fun x => A.ψ (x * ((c⁻¹ : A.Γˣ) : A.Γ))) '' (D : Set A.Γ) = D
def L1 : Prop := ForallCompactRationalPoint fun A R t => ∀ c : A.Γˣ, (∀ n, ∃ N, IsPsiStableLatticeModPower A R t c n N) → ∃ D, IsPsiSurjectiveSubmodule A R c D ∧ ∀ n N, IsPsiStableLatticeModPower A R t c n N → D ≤ N
def IsIntegralTriangularMatrixData (R : Subring A.Γ) (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) : Prop :=
  HasEntriesInSubring₂ A R Φ ∧ (∃ Ψ, HasEntriesInSubring₂ A R Ψ ∧ Φ * Ψ = (A.Q : A.Γ) • (1 : A.M)) ∧ IsNormalTriangularForm A Φ P b c B
def pr (R : Subring A.Γ) (P : A.Mˣ) : Submodule R A.Γ := Submodule.span R {((P⁻¹ : A.Mˣ) : A.M) 1 0, ((P⁻¹ : A.Mˣ) : A.M) 1 1}
def L2 : Prop := ForallCompactRationalPoint fun A R t => ∀ Φ P b c B, IsIntegralTriangularMatrixData A R Φ P b c B → (∀ n, ∃ N, IsPsiStableLatticeModPower A R t c n N ∧ ∀ x ∈ N, ∃ z ∈ pr A R P, A.π ^ n ∣ x - z) ∧
  ∀ x, (∀ n : ℕ, ∃ z ∈ pr A R P, A.π ^ n ∣ x - z) → x ∈ pr A R P
def HasNonOrdinaryTrace (R : Subring A.Γ) (Φ : A.M) : Prop := ∀ r ∈ R, Φ.trace * r ≠ 1
def L3a : Prop := ForallCompactRationalPoint fun A R _ => ∀ Φ P b c B, IsIntegralTriangularMatrixData A R Φ P b c B → HasNonOrdinaryTrace A R Φ → ∀ (n : Fin 2 → A.Γ) (e : A.Γˣ), (∀ i, n i ∈ R) →
  (Φ.mulVec (A.φ ∘ n) = (e : A.Γ) • n ∨ Φ.mulVec (A.φ ∘ n) = ((A.Q : A.Γ) * e) • n) → n = 0
def L3 : Prop := ForallCompactRationalPoint fun A R _ => ∀ Φ P b c B, IsIntegralTriangularMatrixData A R Φ P b c B → HasNonOrdinaryTrace A R Φ → ∀ D, IsPsiSurjectiveSubmodule A R c D → D ≤ pr A R P →
  B ≠ 0 ∧ ∃ x ∈ D, ∃ x' ∈ D, LinearIndependent R ![x, x']
def L5 : Prop := ForallCompactRationalPoint fun A R _ => ∀ Φ₁ P₁ b₁ B₁ Φ₂ P₂ b₂ B₂ c, IsIntegralTriangularMatrixData A R Φ₁ P₁ b₁ c B₁ → IsIntegralTriangularMatrixData A R Φ₂ P₂ b₂ c B₂ → ∀ x x' : A.Γ, LinearIndependent R ![x, x'] →
  x ∈ pr A R P₁ ⊓ pr A R P₂ → x' ∈ pr A R P₁ ⊓ pr A R P₂ → ∃ (la : A.Γ) (k : ℕ), la ≠ 0 ∧ la * b₂ = A.φ la * b₁ ∧ la * B₂ = A.π ^ k * B₁
def NonOrdinaryLocalStep : Prop := ForallCompactRationalPoint fun A R _ => ∀ Φ₁ P₁ b₁ c₁ B₁ Φ₂ P₂ b₂ c₂ B₂, IsIntegralTriangularMatrixData A R Φ₁ P₁ b₁ c₁ B₁ → IsIntegralTriangularMatrixData A R Φ₂ P₂ b₂ c₂ B₂ → HasNonOrdinaryTrace A R Φ₁ →
  ∀ (κ : Rˣ) (la : A.Γˣ), ((κ : R) : A.Γ) * c₂ * la = A.φ la * c₁ →
    B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ A.φ (B₂ * b₁ * c₁ * b₂) * (B₁ * b₂) = A.φ (B₁ * b₂ * c₂ * b₁) * (B₂ * b₁)
def IsFrobeniusCompatibleDerivation (d : A.Γ →+ A.Γ) : Prop := (∀ x z, d (x * z) = x * d z + z * d x) ∧ d A.π = 0 ∧ d A.y = 1 ∧
  ∀ x, d (A.φ x) = (A.Q : A.Γ) * A.y ^ (A.Q - 1) * A.φ (d x)
def IsHorizontalFrobenius (d : A.Γ →+ A.Γ) (Φ N : A.M) : Prop := Φ.map d + N * Φ = ((A.Q : A.Γ) * A.y ^ (A.Q - 1)) • (Φ * N.map A.φ)
def IsKodairaSpencerForm (d : A.Γ →+ A.Γ) (N : A.M) (P : A.Mˣ) (B : A.Γ) (η : A.Γˣ) : Prop := ∃ (v : ℕ) (ω₁ ω₂ : A.Γ),
  (P : A.M).map d + N * (P : A.M) = (P : A.M) * !![ω₁, A.π ^ v * η; 0, ω₂] ∧ A.π ^ (v + 1) ∣ B
def D1 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∃ d, IsFrobeniusCompatibleDerivation A d ∧ (∀ d', IsFrobeniusCompatibleDerivation A d' → d' = d) ∧ ∀ R t, IsLocalSubringWithParameter A R t → ∀ r ∈ R, d r ∈ R
def K1 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ d Φ N P b c B, IsFrobeniusCompatibleDerivation A d → IsHorizontalFrobenius A d Φ N → IsNormalTriangularForm A Φ P b c B → B ≠ 0 →
  ∃ η : A.Γˣ, IsKodairaSpencerForm A d N P B η ∧ A.ψ (A.y * η * c * ((b⁻¹ : A.Γˣ) : A.Γ)) = A.y * η
def K2 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, IsLocalSubringWithParameter A R t → ∀ T : A.M, T.det ≠ 0 → ∃ (S S' : A.M) (G : A.Mˣ) (k : ℕ), HasEntriesInSubring₂ A R S ∧ HasEntriesInSubring₂ A R S' ∧
  S * S' = A.π ^ k • (1 : A.M) ∧ T = S * (G : A.M)
def K3 : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, IsLocalSubringWithParameter A R t → ∀ d Φ N P b c B η ω₁ ω₂, IsFrobeniusCompatibleDerivation A d → (∀ r ∈ R, d r ∈ R) → HasEntriesInSubring₂ A R Φ → HasEntriesInSubring₂ A R N →
  (∃ u : Rˣ, Φ.det = (A.Q : A.Γ) * ((u : R) : A.Γ)) → IsTriangularForm A Φ P b c B → A.π ∣ B → (P : A.M).map d + N * (P : A.M) = (P : A.M) * !![ω₁, η; 0, ω₂] →
  ∃ r ∈ R, A.π ∣ η ^ (A.Q - 1) * b - r * c
def OrderBoundAtPoint₂ : Prop := ∀ A : FrobeniusPsiRing, A.IsAdmissibleFrobeniusRing → ∀ R t, IsLocalSubringWithParameter A R t → ∀ d Φ N P b c B η, IsFrobeniusCompatibleDerivation A d → HasEntriesInSubring₂ A R N → IsIntegralTriangularMatrixData A R Φ P b c B → IsKodairaSpencerForm A d N P B η →
  ∃ r ∈ R, A.π ∣ (η : A.Γ) ^ (A.Q - 1) * b - r * c
def PsiStableSubmoduleReduction : Prop := PsiStableSubmodulesExist → L1
def NonOrdinaryLemmaReduction : Prop := L3a → L3
def NonOrdinaryLocalStepReduction : Prop := L1 → L2 → L3 → L5 → NonOrdinaryLocalStep
def OrderBoundAtPointReduction : Prop := D1 → OrdinaryTriangularFormExists → K2 → K3 → OrderBoundAtPoint₂

end PadicSections.G.OrderBoundAtPoint
