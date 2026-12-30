import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Correspondence
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
def cst (γ : GL (Fin k) K) : Fam ka K k := fun _ => γ
def IsInPrincipalCongruenceLevel (N : B.HDiv ka K) (h : Fam ka K k) : Prop := ∀ V, Cong V (N V) (h V)
def IsDeg (g : Fam ka K k) (d : ℤ) : Prop := ∃ D : B.HDiv ka K, D.deg = d ∧ ∀ V t, B.IsUnif V t → V.1.valuation (g V).val.det = V.1.valuation t ^ D V
def Cls (N : B.HDiv ka K) (k : ℕ) := Quot fun g g' : Fam ka K k => ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g' = cst γ * g * h
def DegreeClassIntegral (N : B.HDiv ka K) (d : ℤ) (f : Fam ka K k → Om) : Om :=
  ∑ᶠ (c : Cls N k) (_ : IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d), f (Quot.out c) / (Nat.card {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)} : Om)
def IsCuspFormWithoutCentralCharacter (N : B.HDiv ka K) (φ : Fam ka K k → Om) : Prop := 0 ≤ N ∧ (∀ g, IsAdelicFamily g → ∀ γ, φ (cst γ * g) = φ g) ∧ (∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → φ (g * h) = φ g) ∧
  ∀ j, 0 < j → j < k → ∀ g, IsAdelicFamily g → ∃ D₀ : B.HDiv ka K, ∀ D ≤ D₀, ∀ R, FunctionFieldLFunctionRoots.IsRep D R →
    ∀ nu : (Fin k × Fin k → R) → Fam ka K k, (∀ u, IsParabolicUnipotentBlock j (fun ab => (u ab).1) (nu u)) → ∑ u, φ (nu u * g) = 0
def Up (n : Fam ka K k) : Prop := IsAdelicFamily n ∧ ∀ V a b, b ≤ a → (n V).val a b = if a = b then 1 else 0
def UpperUnitriangularSubgroup₂ (k : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin k) K) := Subgroup.closure {n | ∀ a b, b ≤ a → n.val a b = if a = b then 1 else 0}
def IsMirabolicMatrix (γ : GL (Fin (k + 1)) K) : Prop := ∀ b, γ.val (Fin.last k) b = if b = Fin.last k then 1 else 0
variable (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om)
def psN (n : Fam ka K (k + 1)) : Om := ψ (om fun V => ∑ i : Fin k, (n V).val i.castSucc i.succ)
def IsWhittakerFunction₂ (φ W : Fam ka K (k + 1) → Om) : Prop := (∀ n g, Up n → IsAdelicFamily g → W (n * g) = psN om ψ n * W g) ∧ (∀ g, ¬ IsAdelicFamily g → W g = 0) ∧
  ∀ g, IsAdelicFamily g → {c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K | IsMirabolicMatrix (Quotient.out c) ∧ W (cst (Quotient.out c)⁻¹ * g) ≠ 0}.Finite ∧
    φ g = ∑ᶠ (c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K) (_ : IsMirabolicMatrix (Quotient.out c)), W (cst (Quotient.out c)⁻¹ * g)
def HoweAt (pi : P ka K → Kˣ) (S : Finset (P ka K)) (m : ℕ) (φ : Fam ka K (k + 1) → Om) : Prop := ∀ z ∈ S, ∀ g, IsAdelicFamily g → ∀ h, Cong z m h →
  φ (g * Pi.mulSingle z h) = ψ (om (Pi.single z ((∑ i : Fin k, h.val i.castSucc i.succ) / (pi z : K) ^ (2 * m)))) * φ g
abbrev AdelicMatrixFamily (ka K : Type) [Field ka] [Field K] [Algebra ka K] (k : ℕ) := P ka K → Matrix (Fin k) (Fin k) K
def InAdelicMatrixLattice (D : B.HDiv ka K) (y : AdelicMatrixFamily ka K k) : Prop := ∀ a b, (fun V => y V a b) ∈ PadicSections.K.RrA D
def IsMatrixFourierTransform₂ (gen : ℤ) (Φ Φ' : AdelicMatrixFamily ka K k → Om) : Prop := ∃ (D₁ D₂ : B.HDiv ka K) (R : Finset (AdelicMatrixFamily ka K k)), D₂ ≤ D₁ ∧ (∀ y, Φ y ≠ 0 → InAdelicMatrixLattice D₁ y) ∧ (∀ y u, InAdelicMatrixLattice D₂ u → Φ (y + u) = Φ y) ∧
  (∀ y ∈ R, InAdelicMatrixLattice D₁ y) ∧ (∀ y, InAdelicMatrixLattice D₁ y → ∃! r, r ∈ R ∧ InAdelicMatrixLattice D₂ (y - r)) ∧ ∀ x, (∃ D, InAdelicMatrixLattice D x) → Φ' x =
    if ∀ u, InAdelicMatrixLattice D₂ u → om (fun V => (u V * x V).trace) = 0 then (Nat.card ka : Om) ^ ((k : ℤ) ^ 2 * (D₂.deg + 1 - gen)) * ∑ y ∈ R, Φ y * ψ (om fun V => (y V * x V).trace) else 0
def MatrixThetaSeries (Φ : AdelicMatrixFamily ka K k → Om) (g g' : Fam ka K k) : Om := ∑ᶠ γ : GL (Fin k) K, Φ fun V => ((g V)⁻¹ * γ * g' V).val
def IsGlobalCharacterFrame (ka K Om : Type) [Field ka] [Field K] [Algebra ka K] [Field Om] (gen : ℤ) (K0 : B.HDiv ka K) (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) : Prop :=
  Finite ka ∧ B.IsFunField ka K ∧ CharZero Om ∧ IsAlgClosed Om ∧ FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om ∧ ψ ≠ 1
def AllF (H : (ka K Om : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → ℤ → B.HDiv ka K → ((P ka K → K) →ₗ[ka] ka) → AddChar ka Om → ℕ → Prop) : Prop :=
  ∀ (ka K Om : Type) [Field ka] [Field K] [Algebra ka K] [Field Om] gen K0 om ψ k, IsGlobalCharacterFrame ka K Om gen K0 om ψ → H ka K Om gen K0 om ψ k
def CuspFormsFiniteSupport := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (N : B.HDiv ka K) d,
  {c : Cls N k | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ (Quot.out c) ≠ 0}.Finite
def Four := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ N (φ : Fam ka K (k + 1) → Om), IsCuspFormWithoutCentralCharacter N φ → ∃! W, IsWhittakerFunction₂ om ψ φ W
def Diag := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) N (φ : Fam ka K k → Om), sq ^ 2 = Nat.card ka → IsFiniteOrderCuspForm N φ → ∃ (n : ℕ) (f : Fin n → Fam ka K k → Om) (A : Fin n → Sat ka K Om),
  (∀ g, IsAdelicFamily g → φ g = ∑ i, f i g) ∧ ∀ i, IsFiniteOrderCuspForm N (f i) ∧ ∀ V, N V = 0 → EigAt sq (f i) V (A i V)
def Howe := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (pi : P ka K → Kˣ) (S : Finset (P ka K)) (A : Sat ka K Om), sq ^ 2 = Nat.card ka → (∀ V, B.IsUnif V (pi V : K)) → (∀ z ∈ S, K0 z = 0) →
  (∀ m, 1 ≤ m → ∀ φ φ' : Fam ka K (k + 1) → Om, Eig sq {V | ∃ z ∈ S, z.1 = V} φ A → Eig sq {V | ∃ z ∈ S, z.1 = V} φ' A → HoweAt om ψ pi S m φ → HoweAt om ψ pi S m φ' →
    ∃ c, ∀ g, IsAdelicFamily g → φ' g = c * φ g) ∧
  ∀ φ : Fam ka K (k + 1) → Om, Eig sq {V | ∃ z ∈ S, z.1 = V} φ A → ∃ m₀, ∀ m, m₀ ≤ m → ∃ φ', Eig sq {V | ∃ z ∈ S, z.1 = V} φ' A ∧ HoweAt om ψ pi S m φ' ∧
    φ' ∈ Submodule.span Om {f | ∃ h : Fam ka K (k + 1), (∀ V, V ∉ S → h V = 1) ∧ f = fun g => φ (g * h)}
def ScC := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N (v : P ka K) (φ : Fam ka K (k + 1) → Om), 0 ≤ N → (∀ g, IsAdelicFamily g → ∀ γ, φ (cst γ * g) = φ g) →
  (∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → φ (g * h) = φ g) → ScAt v φ → IsCuspFormWithoutCentralCharacter N φ
def GodementJacquetPoisson := AllF fun ka K Om _ _ _ _ gen _ om ψ k => ∀ N (φ φ' : Fam ka K k → Om) (Φ Φ' : AdelicMatrixFamily ka K k → Om) (d d' : ℤ), IsCuspFormWithoutCentralCharacter N φ → IsCuspFormWithoutCentralCharacter N φ' → IsMatrixFourierTransform₂ om ψ gen Φ Φ' →
  (∀ y h h', IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → Φ (fun V => (h V).val * y V * (h' V).val) = Φ y) → (2 ≤ k ∨ DegreeClassIntegral N d φ = 0) →
  DegreeClassIntegral N d (fun g => φ g * DegreeClassIntegral N d' fun g' => φ' g' * MatrixThetaSeries Φ g g') =
    (Nat.card ka : Om) ^ ((k : ℤ) * (d' - d)) * DegreeClassIntegral N d fun g => φ g * DegreeClassIntegral N d' fun g' => φ' g' * MatrixThetaSeries Φ' g' g
end PadicSections.G.FunctionFieldLanglands
