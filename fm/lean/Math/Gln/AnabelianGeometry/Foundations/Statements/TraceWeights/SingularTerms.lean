import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.PoissonSummation
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.EventuallyPeriodicSeries
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂ po hk)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {I : Type} [Fintype I]
abbrev PlaceIndexedVector (ka K I : Type) [Field ka] [Field K] [Algebra ka K] := I → P ka K → K
def AdV (u : PlaceIndexedVector ka K I) : Prop := ∀ i, u i ∈ PadicSections.K.RepartitionSpace ka K
def InV (D : B.HDiv ka K) (u : PlaceIndexedVector ka K I) : Prop := ∀ i, u i ∈ PadicSections.K.RrA D
def cV (y : I → K) : PlaceIndexedVector ka K I := fun i _ => y i
def IsInvariantModDivisorAndRational (f : PlaceIndexedVector ka K I → Om) : Prop := ∃ D, ∀ u y a, AdV u → InV D a → f (u + cV y + a) = f u
def HasAdelicAverage (f : PlaceIndexedVector ka K I → Om) (c : Om) : Prop := ∃ D₀ : B.HDiv ka K, ∀ D ≤ D₀, ∀ R, FunctionFieldLFunctionRoots.IsRep D R → ∑ u : I → R, f (fun i => (u i).1) = (R.card : Om) ^ Fintype.card I * c
def av (f : PlaceIndexedVector ka K I → Om) : Om := epsilon (HasAdelicAverage f)
def mv (g : P ka K → Matrix I I K) (u : PlaceIndexedVector ka K I) : PlaceIndexedVector ka K I := fun i V => ∑ j, g V i j * u j V
section
variable (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om)
def pr (u x : PlaceIndexedVector ka K I) : Om := ψ (om fun V => ∑ i, u i V * x i V)
def FT (gen : ℤ) (Φ Φ' : PlaceIndexedVector ka K I → Om) : Prop := ∃ (D₁ D₂ : B.HDiv ka K) (R : Finset (PlaceIndexedVector ka K I)), D₂ ≤ D₁ ∧ (∀ y, Φ y ≠ 0 → InV D₁ y) ∧ (∀ y u, InV D₂ u → Φ (y + u) = Φ y) ∧
  (∀ y ∈ R, InV D₁ y) ∧ (∀ y, InV D₁ y → ∃! r, r ∈ R ∧ InV D₂ (y - r)) ∧ ∀ x, AdV x → Φ' x = if ∀ u, InV D₂ u → om (fun V => ∑ i, u i V * x i V) = 0 then
    (Nat.card ka : Om) ^ ((Fintype.card I : ℤ) * (D₂.deg + 1 - gen)) * ∑ y ∈ R, Φ y * pr om ψ y x else 0
end
def gl (M : Matrix (Fin k) (Fin k) K) : GL (Fin k) K := if h : M.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero M h else 1
def uj (j : ℕ) (u : PlaceIndexedVector ka K (Fin k × Fin k)) : Fam ka K k := fun V => gl (Matrix.of fun a b => if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then u (a, b) V else 0)
def ct (j : ℕ) (φ : Fam ka K k → Om) (g : Fam ka K k) : Om := av fun u => φ (uj j u * g)
def MaximalParabolicSubgroup₂ (k j : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin k) K) := Subgroup.closure {γ | ∀ a b : Fin k, (b : ℕ) < j → j ≤ a → γ.val a b = 0}
variable (ka) in
def cG (Δ : Subgroup (GL (Fin k) K)) : Subgroup (Fam ka K k) := Subgroup.closure (cst '' (Δ : Set _))
def AdelicCongruenceSubgroup (k : ℕ) (N : B.HDiv ka K) : Subgroup (Fam ka K k) := Subgroup.closure {h | IsInPrincipalCongruenceLevel N h}
def cut (d : ℤ) (f : Fam ka K k → Om) : Fam ka K k → Om := fun g => if IsAdelicFamily g ∧ IsDeg g d then f g else 0
def IsLeftRightInvariantOfLevel (Δ : Subgroup (GL (Fin k) K)) (N : B.HDiv ka K) (φ : Fam ka K k → Om) : Prop := 0 ≤ N ∧ ∀ g, IsAdelicFamily g → ∀ γ ∈ Δ, ∀ h, IsInPrincipalCongruenceLevel N h → φ (cst γ * g * h) = φ g
def Tri (g : Fam ka K k) (D : Fin k → B.HDiv ka K) : Prop := IsAdelicFamily g ∧ ∀ V, ∃ b : GL (Fin k) K, b⁻¹ * g V ∈ Kx k V ∧ (∀ i j, j < i → b.val i j = 0) ∧
  ∀ i t, B.IsUnif V t → V.1.valuation (b.val i i) = V.1.valuation t ^ D i V
def tp (pi : P ka K → Kˣ) (D : Fin k → B.HDiv ka K) : Fam ka K k := fun V => Lo.pw (pi V) fun i => D i V
def hd (D : Fin k → B.HDiv ka K) (j : ℕ) : ℤ := ∑ i : Fin k, if (i : ℕ) < j then (D i).deg else 0
def ForAllFramesAndIndexTypes (H : (ka K Om I : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → [Fintype I] → ℤ → B.HDiv ka K → ((P ka K → K) →ₗ[ka] ka) → AddChar ka Om → Prop) : Prop :=
  AllF fun ka K Om _ _ _ _ gen K0 om ψ _ => ∀ (I : Type) [Fintype I], H ka K Om I gen K0 om ψ
def G0 := AllF fun ka K Om _ _ _ _ _ _ _ _ k => (∀ g h : Fam ka K k, IsAdelicFamily g → IsAdelicFamily h → IsAdelicFamily (g * h⁻¹) ∧ (∃! d, IsDeg g d) ∧ ∀ d e, IsDeg g d → IsDeg h e → IsDeg (g * h⁻¹) (d - e)) ∧
  (∀ γ, IsAdelicFamily (cst γ : Fam ka K k) ∧ IsDeg (cst γ : Fam ka K k) 0) ∧ ∀ N : B.HDiv ka K, 0 ≤ N → (∀ h, h ∈ AdelicCongruenceSubgroup k N ↔ IsInPrincipalCongruenceLevel N h) ∧ (AdelicCongruenceSubgroup k N).relIndex (AdelicCongruenceSubgroup k 0) ≠ 0 ∧
    (∀ g, IsAdelicFamily g → Finite (DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) (AdelicCongruenceSubgroup k N) g) ∧ ∃ N', N ≤ N' ∧ (∀ V, g V ∈ Kx k V → N' V = N V) ∧ ∀ h, IsInPrincipalCongruenceLevel N' h → IsInPrincipalCongruenceLevel N (g⁻¹ * h * g)) ∧
    ∀ d (f : Fam ka K k → Om), IsLeftRightInvariantOfLevel ⊤ N f → IsBiInvariant₂ (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut d f) ∧ DegreeClassIntegral N d f = ms (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut d f)
def G1 := AllF fun ka K Om _ _ _ _ gen K0 om ψ k => (∀ (V : P ka K) (t : Kˣ), B.IsUnif V (t : K) → Nat.card (Lo.κ V.1) = Nat.card ka ^ V.deg ∧ ∃ ψ' : AddChar K Om, Lo.Fr V.1 t ψ' ∧
    ∀ x, ψ' x = ψ (om (Pi.single V (x / (t : K) ^ K0 V)))) ∧ ∀ S : Finset (P ka K), (∃ K1 om', FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K1 om' ∧ ∀ z ∈ S, K1 z = 0) ∧
  ∀ (g : Fam ka K k) (m : ℕ), ∃ γ : GL (Fin k) K, ∀ z ∈ S, Cong z m (γ * g z)
def F1 := ForAllFramesAndIndexTypes fun ka K Om I _ _ _ _ _ _ _ _ _ => ∀ f : PlaceIndexedVector ka K I → Om, IsInvariantModDivisorAndRational f → (∀ c, HasAdelicAverage f c ↔ c = av f) ∧ (av f ≠ 0 → ∃ u, AdV u ∧ f u ≠ 0) ∧ (∀ c, (∀ u, AdV u → f u = c) → av f = c) ∧
  (∀ (f' : PlaceIndexedVector ka K I → Om) (c : Om), IsInvariantModDivisorAndRational f' → IsInvariantModDivisorAndRational (c • f + f') ∧ IsInvariantModDivisorAndRational (f * f') ∧ av (c • f + f') = c * av f + av f') ∧ (∀ x : PlaceIndexedVector ka K I, AdV x → av (fun u : PlaceIndexedVector ka K I => f (u + x)) = av f) ∧
  ∀ (I' : Type) [Fintype I'] (L : Matrix I I' K), Function.Surjective L.mulVec → av (fun u : PlaceIndexedVector ka K I' => f fun i V => ∑ j, L i j * u j V) = av f
def F1b := ForAllFramesAndIndexTypes fun ka K Om I _ _ _ _ _ _ _ _ _ => ∀ (I' : Type) [Fintype I'] (f : PlaceIndexedVector ka K (I ⊕ I') → Om), IsInvariantModDivisorAndRational f → IsInvariantModDivisorAndRational (fun u => av fun u' => f (Sum.elim u u')) ∧ av f = av fun u => av fun u' => f (Sum.elim u u')
def F2 := ForAllFramesAndIndexTypes fun ka K Om I _ _ _ _ _ _ _ om ψ => (∀ y : I → K, IsInvariantModDivisorAndRational (pr om ψ (cV y : PlaceIndexedVector ka K I)) ∧ av (pr om ψ (cV y : PlaceIndexedVector ka K I)) = if y = 0 then 1 else 0) ∧ ∀ f : PlaceIndexedVector ka K I → Om, IsInvariantModDivisorAndRational f →
  {y : I → K | av (f * pr om ψ (cV (-y))) ≠ 0}.Finite ∧ f 0 = ∑ᶠ y : I → K, av (f * pr om ψ (cV (-y)))
def AdelicPoissonSummation₂ := ForAllFramesAndIndexTypes fun ka K Om I _ _ _ _ _ gen _ om ψ => ∀ Φ : PlaceIndexedVector ka K I → Om, (∀ D₁ D₂, (∀ y, Φ y ≠ 0 → InV D₁ y) → (∀ y u, InV D₂ u → Φ (y + u) = Φ y) → ∃ Φ', FT om ψ gen Φ Φ') ∧
  ∀ Φ', FT om ψ gen Φ Φ' → (∀ Φ'', FT om ψ gen Φ Φ'' → ∀ x, AdV x → Φ'' x = Φ' x) ∧ (∃ D, ∀ x, AdV x → Φ' x ≠ 0 → InV D x) ∧ {y | Φ (cV y) ≠ 0 ∨ Φ' (cV y) ≠ 0}.Finite ∧ ∑ᶠ y, Φ (cV y) = ∑ᶠ y, Φ' (cV y)
def AdelicVectorChangeOfVariables := ForAllFramesAndIndexTypes fun ka K Om I _ _ _ _ _ gen _ om ψ => ∀ (Φ Φ' : PlaceIndexedVector ka K I → Om) (g g' : P ka K → Matrix I I K) (D : B.HDiv ka K), FT om ψ gen Φ Φ' → (∀ V, g V * g' V = 1) →
  (∀ i, AdV (fun j V => g V i j) ∧ AdV fun j V => g' V i j) → (∀ V t, B.IsUnif V t → V.1.valuation (g V).det = V.1.valuation t ^ D V) →
  FT om ψ gen (fun y => Φ (mv g y)) fun x => (Nat.card ka : Om) ^ D.deg * Φ' (mv (fun V => (g' V).transpose) x)
def T0 := AllF fun ka K _ _ _ _ _ _ _ _ _ k => ∀ g : Fam ka K k, IsAdelicFamily g → (∃! D, Tri g D) ∧ ∀ D (pi : P ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  (Tri g D ↔ ∃ n h, Up n ∧ IsInPrincipalCongruenceLevel 0 h ∧ g = n * tp pi D * h) ∧ (Tri g D → IsDeg g (hd D k))
def T1 := AllF fun ka K _ _ _ _ _ _ _ _ _ k => ∀ g : Fam ka K k, IsAdelicFamily g → ∃ C : ℤ, ∀ γ D j, Tri (cst γ * g) D → -C ≤ hd D j
def IsReducedDivisorSequence (c : ℤ) (D : Fin (k + 1) → B.HDiv ka K) : Prop := ∀ i : Fin k, (D i.castSucc).deg ≤ (D i.succ).deg + c
def T2 := AllF fun ka K _ _ _ _ _ _ _ _ _ k => ∃ c : ℤ, ∀ g : Fam ka K (k + 1), IsAdelicFamily g → ∃ γ D, Tri (cst γ * g) D ∧ IsReducedDivisorSequence c D
def T3 := AllF fun ka K _ _ _ _ _ _ _ _ _ k => ∀ (N : B.HDiv ka K) (e : Fin k → ℤ), 0 ≤ N →
  {c : DoubleCosetMass.DoubleCosetQuotient₃ (cG ka (⨅ j, MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) | ∃ D, Tri (Quot.out c) D ∧ ∀ i, (D i).deg = e i}.Finite
def T4 := AllF fun ka K _ _ _ _ _ gen _ _ _ k => ∀ (g g' : Fam ka K k) D D' (E : B.HDiv ka K) (j : ℕ), Tri g D → Tri g' D' →
  ((∀ a b : Fin k, (a : ℕ) < j → j ≤ b → 2 * gen - 2 < (D b - D a - E).deg) → 0 ≤ E → ∀ u, AdV u → ∃ y, IsInPrincipalCongruenceLevel E (g⁻¹ * uj j (u - cV y) * g)) ∧
  ((∀ a b : Fin k, (b : ℕ) < j → j ≤ a → (E + D' b - D a).deg < 0) → ∀ y : Matrix (Fin k) (Fin k) K, InAdelicMatrixLattice E (fun V => (g V)⁻¹.val * y * (g' V).val) → ∀ a b : Fin k, (b : ℕ) < j → j ≤ a → y a b = 0)
def h0 (g : Fam ka K k) (E : B.HDiv ka K) : ℕ := Nat.card {y : Fin k → K // InV E (mv (fun V => (g V)⁻¹.val) (cV y))}
def dv (g : Fam ka K k) : Fam ka K k := fun V => gl (g V)⁻¹.val.transpose
def RiemannRochForAdelicFamily := AllF fun ka K _ _ _ _ _ gen K0 _ _ k => ∀ (g : Fam ka K k) d (E : B.HDiv ka K), IsAdelicFamily g → IsDeg g d → h0 g E ≠ 0 ∧
  (h0 g E : ℚ) = (Nat.card ka : ℚ) ^ (k * (E.deg + 1 - gen) - d) * h0 (dv g) (K0 - E) ∧
  (h0 (dv g) (K0 - E) = 1 ↔ ∀ u, AdV u → ∃ y, InV E (mv (fun V => (g V)⁻¹.val) (u - cV y)))
def C0 := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N (φ : Fam ka K k → Om), (IsCuspFormWithoutCentralCharacter N φ ↔ IsLeftRightInvariantOfLevel ⊤ N φ ∧ ∀ j, 0 < j → j < k → ∀ g, IsAdelicFamily g → ct j φ g = 0) ∧
  ∀ j, (IsLeftRightInvariantOfLevel (MaximalParabolicSubgroup₂ k j K) N φ → IsLeftRightInvariantOfLevel (MaximalParabolicSubgroup₂ k j K) N (ct j φ)) ∧ ∀ g u, IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ k K) N φ → IsAdelicFamily g → AdV u → IsInvariantModDivisorAndRational (fun u => φ (uj j u * g)) ∧ IsAdelicFamily (uj j u : Fam ka K k) ∧ ct j φ (uj j u * g) = ct j φ g
def PartialSubgroupMassIdentity := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N j d (f : Fam ka K k → Om), IsLeftRightInvariantOfLevel (MaximalParabolicSubgroup₂ k j K) N f → HasFiniteDoubleCosetSupport (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) (cut d f) →
  HasFiniteDoubleCosetSupport (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) (cut d (ct j f)) ∧ ms (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) (cut d (ct j f)) = ms (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) (cut d f)
def SingularTermsVanish := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N d (φ : Fam ka K k → Om) (n : ℕ) (F : Matrix (Fin k) (Fin n) K → Fam ka K k → Om), IsCuspFormWithoutCentralCharacter N φ →
  (∀ y g, F y g ≠ 0 → y ≠ 0 ∧ y.rank < k) → (∀ g, IsAdelicFamily g → {y | F y g ≠ 0}.Finite ∧ ∀ (y y' : Matrix (Fin k) (Fin n) K) (x h : Fam ka K k), IsAdelicFamily x → IsInPrincipalCongruenceLevel N h → (∀ V, y' = (x V).val * y) → F y' (x * g * h) = F y g) →
  DegreeClassIntegral N d (fun g => φ g * ∑ᶠ y, F y g) = 0
def I0 := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N d (φ : Fam ka K k → Om), IsCuspFormWithoutCentralCharacter N φ → 2 ≤ k → DegreeClassIntegral N d φ = 0
def CuspFormDualInvolution := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ N d (φ : Fam ka K k → Om), (IsCuspFormWithoutCentralCharacter N φ → IsCuspFormWithoutCentralCharacter N fun g => φ (dv g)) ∧ (IsLeftRightInvariantOfLevel ⊤ N φ → DegreeClassIntegral N (-d) (fun g => φ (dv g)) = DegreeClassIntegral N d φ)
def FSupOf : Prop := G0 → T0 → T2 → T3 → T4 → F1 → C0 → CuspFormsFiniteSupport
def ScCOf : Prop := G1 → C0 → Lo.IwL → ScC
def GodementJacquetImplication : Prop := DoubleCosetMass.M0 → G0 → CuspFormsFiniteSupport → AdelicPoissonSummation₂ → AdelicVectorChangeOfVariables → SingularTermsVanish → I0 → GodementJacquetPoisson
end PadicSections.G.FunctionFieldLanglands.B2
