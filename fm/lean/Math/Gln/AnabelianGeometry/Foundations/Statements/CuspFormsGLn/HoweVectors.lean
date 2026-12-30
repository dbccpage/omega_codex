import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.SingularTerms
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂ po hk)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
def bd {a b : ℕ} (x : Fam ka K a) (y : Fam ka K b) : Fam ka K (a + b) := fun V => gl (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (x V).val 0 0 (y V).val))
def cs {a b : ℕ} (e : a = b) (x : Fam ka K a) : Fam ka K b := e ▸ x
def MirabolicSubgroup₃ (k : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin (k + 1)) K) := Subgroup.closure {γ | IsMirabolicMatrix γ}
def IsMirabolicCuspidal₂ (N : B.HDiv ka K) (φ : Fam ka K (k + 1) → Om) : Prop := IsLeftRightInvariantOfLevel (MirabolicSubgroup₃ k K) N φ ∧ ∀ j, 0 < j → j ≤ k → ∀ g, IsAdelicFamily g → ct j φ g = 0
def IsUnipotentTrivialColumns₃ (a : ℕ) (n : Fam ka K k) : Prop := Up n ∧ ∀ V (i j : Fin k), i ≠ j → (j : ℕ) < a → (n V).val i j = 0
def IntegralCosetSum (V : P ka K) (t : K) (n : ℕ) (φ : Fam ka K k → Om) (g : Fam ka K k) : Om := ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : (∀ i j, (Quotient.out c).val i j ∈ V.1) ∧
  V.1.valuation (Quotient.out c).val.det = V.1.valuation t ^ n), φ (g * Pi.mulSingle V (Quotient.out c))
abbrev sS (S : Finset (P ka K)) : ValuationSubringSet K := {V | ∃ z ∈ S, z.1 = V}
def IsSupportedOnPlaces₂ (S : Finset (P ka K)) (h : Fam ka K k) : Prop := ∀ V, V ∉ S → h V = 1
def IsHeckeEigenOffSet (sq : Om) (S : Finset (P ka K)) (N : B.HDiv ka K) (φ : Fam ka K k → Om) (A : Sat ka K Om) : Prop := IsLeftRightInvariantOfLevel ⊤ N φ ∧ ∀ V, V ∉ S → N V = 0 ∧ 0 ∉ A V ∧ EigAt sq φ V (A V)
def t0 (k : ℕ) (K0 : B.HDiv ka K) : Fin (k + 1) → B.HDiv ka K := fun i => (((i : ℕ) : ℤ) - k) • K0
def de (a : Fin (k + 1) → B.HDiv ka K) : ℤ := ∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * (a i).deg
def B0 := AllF fun ka K _ _ _ _ _ _ _ _ _ a => ∀ (b : ℕ) (x x' : Fam ka K a) (y y' : Fam ka K b), bd (x * x') (y * y') = bd x y * bd x' y' ∧ (IsAdelicFamily (bd x y) ↔ IsAdelicFamily x ∧ IsAdelicFamily y) ∧
  (∀ N, IsInPrincipalCongruenceLevel N (bd x y) ↔ IsInPrincipalCongruenceLevel N x ∧ IsInPrincipalCongruenceLevel N y) ∧ (∀ D D', Tri x D → Tri y D' → Tri (bd x y) (Fin.append D D')) ∧
  ∀ g : Fam ka K (a + b), IsAdelicFamily g → ∃ (u : _) (x : Fam ka K a) (y : Fam ka K b) (h : _), AdV u ∧ IsAdelicFamily x ∧ IsAdelicFamily y ∧ IsInPrincipalCongruenceLevel 0 h ∧ g = uj a u * bd x y * h
def W1 := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ N (φ : Fam ka K (k + 1 + 1) → Om), IsMirabolicCuspidal₂ N φ → ∃ φ₁ : Fam ka K (k + 1 + 1) → Om, ∀ g, IsAdelicFamily g →
  (∃ N', IsMirabolicCuspidal₂ N' fun h : Fam ka K (k + 1) => φ₁ (bd h (1 : Fam ka K 1) * g)) ∧ (∀ n, IsUnipotentTrivialColumns₃ (k + 1) n → φ₁ (n * g) = psN om ψ n * φ₁ g) ∧ (φ₁ g ≠ 0 → ∃ n : Fam ka K _, IsUnipotentTrivialColumns₃ (k + 1) n ∧ φ (n * g) ≠ 0) ∧
  {c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K | φ₁ (bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * g) ≠ 0}.Finite ∧
  φ g = ∑ᶠ c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K, φ₁ (bd (cst (Quotient.out c)⁻¹) (1 : Fam ka K 1) * g)
def WhittakerFunctionUniqueness₂ := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ φ W φ' W' : Fam ka K (k + 1) → Om, IsWhittakerFunction₂ om ψ φ W → ((∀ g, IsAdelicFamily g → φ g = 0) → W = 0) ∧
  (∀ c : Om, IsWhittakerFunction₂ om ψ φ' W' → IsWhittakerFunction₂ om ψ (c • φ + φ') (c • W + W')) ∧ ∀ h : Fam ka K (k + 1), IsAdelicFamily h → IsWhittakerFunction₂ om ψ (fun g => φ (g * h)) fun g => W (g * h)
def MirabolicWhittakerExistence := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ N (φ : Fam ka K (k + 1) → Om), IsMirabolicCuspidal₂ N φ → ∃ W, IsWhittakerFunction₂ om ψ φ W
def WhittakerPartialMean := AllF fun ka K Om _ _ _ _ _ _ om ψ a => ∀ (m k : ℕ) (e : a + 1 + m = k + 1) N (φ W : Fam ka K (k + 1) → Om) g, IsMirabolicCuspidal₂ N φ → IsWhittakerFunction₂ om ψ φ W → IsAdelicFamily g →
  ∃ φ' : Fam ka K (a + 1) → Om, IsWhittakerFunction₂ om ψ φ' (fun h => W (cs e (bd h (1 : Fam ka K m)) * g)) ∧ ∀ h, IsAdelicFamily h → φ' h ≠ 0 → ∃ n : Fam ka K _, IsUnipotentTrivialColumns₃ (a + 1) n ∧ φ (n * cs e (bd h (1 : Fam ka K m)) * g) ≠ 0
def IsDualWhittakerEquivariant (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (N : B.HDiv ka K) (κ : Fam ka K (k + 1) → Om) : Prop := IsLeftRightInvariantOfLevel ⊥ N κ ∧ ∀ n g, Up n → IsAdelicFamily g → psN om ψ n * κ (n * g) = κ g
def WhittakerMirabolicProperty := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ N d (φ W κ : Fam ka K (k + 1) → Om), IsLeftRightInvariantOfLevel (MirabolicSubgroup₃ k K) N φ → IsWhittakerFunction₂ om ψ φ W → IsDualWhittakerEquivariant om ψ N κ → HasFiniteDoubleCosetSupport (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d (κ * φ)) →
  HasFiniteDoubleCosetSupport (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d (κ * W)) ∧ ms (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d (κ * φ)) = ms (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d (κ * W))
def TorusDivisorSum (pi : P ka K → Kˣ) (N : B.HDiv ka K) (d : ℤ) (F : Fam ka K (k + 1) → Om) : Om :=
  ∑ᶠ (a : Fin (k + 1) → B.HDiv ka K) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * hk (AdelicCongruenceSubgroup _ N) (AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K)) F (tp pi a)
def UnipotentQuotientVolume := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∃ c : ℚ, 0 < c ∧ ∀ (pi : P ka K → Kˣ) N d (F : Fam ka K (k + 1) → Om), (∀ V, B.IsUnif V (pi V : K)) → IsLeftRightInvariantOfLevel ⊥ N F → (∀ n g, Up n → IsAdelicFamily g → F (n * g) = F g) →
  (HasFiniteDoubleCosetSupport (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d F) ↔ {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ F (tp pi a * h) ≠ 0}.Finite) ∧
  (HasFiniteDoubleCosetSupport (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d F) → ms (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup _ N) (cut d F) = c * TorusDivisorSum pi N d F)
def PoincareSeries₄ (κ : Fam ka K k → Om) (g : Fam ka K k) : Om := ∑ᶠ c : GL (Fin k) K ⧸ UpperUnitriangularSubgroup₂ k K, κ (cst (Quotient.out c)⁻¹ * g)
def PoincareSeriesUnfolding := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∃ c : ℚ, 0 < c ∧ ∀ (pi : P ka K → Kˣ) N d (φ W κ : Fam ka K (k + 1) → Om), (∀ V, B.IsUnif V (pi V : K)) → IsCuspFormWithoutCentralCharacter N φ → IsWhittakerFunction₂ om ψ φ W → IsDualWhittakerEquivariant om ψ N κ →
  (∀ g : Fam ka K (k + 1), IsAdelicFamily g → {c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K | κ (cst (Quotient.out c)⁻¹ * g) ≠ 0}.Finite) →
  {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ (κ * W) (tp pi a * h) ≠ 0}.Finite ∧ DegreeClassIntegral N d (PoincareSeries₄ κ * φ) = c * TorusDivisorSum pi N d (κ * W)
def LocalZetaHeckeIdentity := Lo.All fun K _ O π Om _ _ k => ∀ (W : GL (Fin k) K → Om) (A : Multiset Om) (r : Om), Lo.IsRightIntegralInvariant₄ O W → A.card = k → r ^ 2 = Nat.card (Lo.κ O) →
  ((∀ n g, Lo.Zn O π n W g = r ^ ((k - 1) * n) * FunctionFieldLFunctionRoots.hC A n * W g) ↔ ∀ j g, Lo.LocalHeckeOperator₄ O π j W g = r ^ (j * (k - j)) * A.esymm j * W g) ∧ ∀ g, Lo.LocalHeckeOperator₄ O π k W g = W (g * Lo.pw π 1)
def ShintaniFormulaPlacewise := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (S : Finset (P ka K)) N (φ W : Fam ka K (k + 1) → Om) (A : Sat ka K Om) (pi : P ka K → Kˣ), sq ^ 2 = Nat.card ka → (∀ V, B.IsUnif V (pi V : K)) → IsHeckeEigenOffSet sq S N φ A → IsWhittakerFunction₂ om ψ φ W →
  ∀ V, V ∉ S → ∀ s : (Fin (k + 1) → ℤ) → Om, SymmetricFunctionAlgebra.IsSch (A V) s → ∀ (g : Fam ka K (k + 1)) (a : Fin (k + 1) → ℤ), IsAdelicFamily g → g V = tp pi (t0 k K0) V →
    W (g * Pi.mulSingle V (Lo.pw (pi V) a)) = sq ^ (-de fun i => Finsupp.single V (a i)) * s a * W g
def FormDeterminedByMirabolicWhittaker := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (S : Finset (P ka K)) N (φ W : Fam ka K (k + 1) → Om) (A : Sat ka K Om) (pi : P ka K → Kˣ), sq ^ 2 = Nat.card ka → (∀ V, B.IsUnif V (pi V : K)) → IsHeckeEigenOffSet sq S N φ A → IsWhittakerFunction₂ om ψ φ W →
  (∀ g : Fam ka K (k + 1), (∀ V, if V ∈ S then IsMirabolicMatrix (g V) else g V = tp pi (t0 k K0) V) → W g = 0) → ∀ g, IsAdelicFamily g → φ g = 0
def FiniteCuspDataOfLevel := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ [CharZero Om] (sq : Om) (N : B.HDiv ka K) (e : ℕ) (z : Fam ka K (k + 1)), sq ^ 2 = Nat.card ka → 0 ≤ N → 1 ≤ e → IsAdelicFamily z → z ∈ Subgroup.center _ → IsDeg z e →
  ∃ (n : ℕ) (f f' : Fin n → Fam ka K (k + 1) → Om) (A : Fin n → Sat ka K Om)
  (E : IntermediateField ℚ Om), FiniteDimensional ℚ E ∧ (∀ i j, ∑ d ∈ Finset.range e, DegreeClassIntegral N d (f i * f' j) = if i = j then 1 else 0) ∧
  (∀ φ, IsCuspFormWithoutCentralCharacter N φ → (∀ g, IsAdelicFamily g → φ (z * g) = φ g) → ∃ c : Fin n → Om, ∀ g, IsAdelicFamily g → φ g = ∑ i, c i * f i g) ∧ ∀ i, IsFiniteOrderCuspForm N (f i) ∧ IsFiniteOrderCuspForm N (f' i) ∧ (∀ g, IsAdelicFamily g → f i (z * g) = f i g ∧ f' i (z * g) = f' i g) ∧
    ∀ V, N V = 0 → EigAt sq (f i) V (A i V) ∧ EigAt sq (f' i) V ((A i).inv V) ∧ IsOfFinOrder (A i V).prod ∧ (∀ j, (A i V).esymm j ∈ E ∧ IsIntegral ℤ (sq ^ (V.deg * (j * (k + 1 - j))) * (A i V).esymm j)) ∧
      ∀ io : Om →+* ℂ, (A i V).map (fun a => (starRingEnd ℂ) (io a)) = (A i V).map fun a => io a⁻¹
def dg (g : Fam ka K k) : ℤ := epsilon (IsDeg g)
def CuspFormTwistsAndAdjoints := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (N : B.HDiv ka K) (φ φ' : Fam ka K k → Om) (V : P ka K) (A : Multiset Om), sq ^ 2 = Nat.card ka → IsLeftRightInvariantOfLevel ⊤ N φ → N V = 0 → EigAt sq φ V A →
  (∀ c : Om, c ≠ 0 → EigAt sq (fun g => c ^ dg g * φ g) V (A.map (c ^ V.deg * ·))) ∧ (∀ A', (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) → EigAt sq φ V A' → A' = A ∧ 0 ∉ A) ∧
  (∀ t : Kˣ, B.IsUnif V (t : K) → (∀ g, IsAdelicFamily g → φ (g * Pi.mulSingle V (Lo.pw t 1)) = A.prod * φ g) ∧ ∀ (n : ℕ) (d : ℤ), IsCuspFormWithoutCentralCharacter N φ' → 0 ∉ A → IsCuspFormWithoutCentralCharacter N (IntegralCosetSum V t n φ') ∧
    DegreeClassIntegral N d (IntegralCosetSum V t n φ' * φ) = sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (A.map (·⁻¹)) n * DegreeClassIntegral N (d + n * V.deg) (φ' * φ)) ∧
  (IsCuspFormWithoutCentralCharacter N φ → IsOfFinOrder A.prod → IsFiniteOrderCuspForm N φ) ∧ (0 ∉ A → EigAt sq (fun g => φ (dv g)) V (A.map (·⁻¹)))
def ConstantTermHeckeFormula := AllF fun ka K Om _ _ _ _ _ _ _ _ a => ∀ (b : ℕ) (N : B.HDiv ka K) (φ : Fam ka K (a + b) → Om) (V : P ka K) t (n : ℕ) (x : Fam ka K a) (y : Fam ka K b) (h : Fam ka K (a + b)), IsLeftRightInvariantOfLevel ⊤ N φ → N V = 0 → B.IsUnif V t → IsAdelicFamily x → IsAdelicFamily y → IsInPrincipalCongruenceLevel 0 h →
  IsLeftRightInvariantOfLevel ⊤ N (fun x' => ct a φ (bd x' y * h)) ∧ IsLeftRightInvariantOfLevel ⊤ N (fun y' => ct a φ (bd x y' * h)) ∧ ((∀ j, 0 < j → j < a → ∀ g, IsAdelicFamily g → ct j φ g = 0) → IsCuspFormWithoutCentralCharacter N fun x' => ct a φ (bd x' y * h)) ∧
  ct a (IntegralCosetSum V t n φ) (bd x y * h) = ∑ m ∈ Finset.range (n + 1), (Nat.card ka : Om) ^ (b * V.deg * m) * IntegralCosetSum V t m (fun x' => IntegralCosetSum V t (n - m) (fun y' => ct a φ (bd x' y' * h)) y) x
def CSup := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (S : Finset (P ka K)) N (φ : Fam ka K k → Om) (A : Sat ka K Om), sq ^ 2 = Nat.card ka → IsHeckeEigenOffSet sq S N φ A → (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) →
  ∃ (s : ℕ) (r : Fin s → ℕ) (A' : Fin s → Sat ka K Om) (la : Fin s → Om), (∀ i, Cusp (r i) sq (sS S) (A' i)) ∧ ∀ V, V ∉ S → A V = ∑ i, (A' i).tw (la i) V
def HasPeriodicDegreeIntegrals (N : B.HDiv ka K) (e : ℕ) (f : Fam ka K k → Om) : Prop := 1 ≤ e ∧ IsLeftRightInvariantOfLevel ⊤ N f ∧ ∀ d : ℤ, DegreeClassIntegral N (d + e) f = DegreeClassIntegral N d f
def CuspFormOrthogonalUnlessDual := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (N : B.HDiv ka K) (e : ℕ) (φ φ' : Fam ka K k → Om) (V : P ka K) (A A' : Multiset Om), sq ^ 2 = Nat.card ka → IsCuspFormWithoutCentralCharacter N φ → IsLeftRightInvariantOfLevel ⊤ N φ' → N V = 0 → EigAt sq φ V A → EigAt sq φ' V A' →
  HasPeriodicDegreeIntegrals N e (φ * φ') → ∑ d ∈ Finset.range e, DegreeClassIntegral N d (φ * φ') ≠ 0 → A' = A.map (·⁻¹)
def HoweVectorEigenformProperty := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (pi : P ka K → Kˣ) (S : Finset (P ka K)) (A : Sat ka K Om) (m : ℕ) N (e : ℕ) (φ φ' : Fam ka K (k + 1) → Om), sq ^ 2 = Nat.card ka → (∀ V, B.IsUnif V (pi V : K)) → (∀ z ∈ S, K0 z = 0) → 1 ≤ m →
  Eig sq (sS S) φ A → Eig sq (sS S) φ' A.inv → HoweAt om ψ pi S m φ → HoweAt om ψ⁻¹ pi S m φ' → HasPeriodicDegreeIntegrals N e (φ * φ') → ∑ d ∈ Finset.range e, DegreeClassIntegral N d (φ * φ') ≠ 0
def Irr := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (S : Finset (P ka K)) (A : Sat ka K Om) (φ φ' : Fam ka K (k + 1) → Om), sq ^ 2 = Nat.card ka → Eig sq (sS S) φ A → Eig sq (sS S) φ' A.inv →
  ∃ (h : Fam ka K (k + 1)) (N : _) (e : ℕ), IsSupportedOnPlaces₂ S h ∧ HasPeriodicDegreeIntegrals N e (fun g => φ (g * h) * φ' g) ∧ ∑ d ∈ Finset.range e, DegreeClassIntegral N d (fun g => φ (g * h) * φ' g) ≠ 0
def ScT (b : Prop) (v : P ka K) (t : K) (χ : AddChar K Om) (φ : Fam ka K (k + 1) → Om) : Prop := B.IsUnif v t ∧ (∀ x, v.1.valuation x < 1 → χ x = 1) ∧ (∃ x ∈ v.1, χ x ≠ 1) ∧
  ∀ g, IsAdelicFamily g → ∀ h ∈ Kx (k + 1) v, (∀ a b, b ≤ a → v.1.valuation ((h.val - 1) a b) < 1) → (b → IsMirabolicMatrix h) → φ (g * Pi.mulSingle v h) =
    χ ((∑ i : Fin k, h.val i.castSucc i.succ) + (h.val - 1) (Fin.last k) 0 / t) * φ g
def be (k : ℕ) (t : K) : GL (Fin (k + 1)) K := gl (Matrix.of fun a b => if (a : ℕ) + 1 = b then 1 else if a = Fin.last k ∧ b = 0 then t else 0)
def ScL := AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (sq : Om) (pi : P ka K → Kˣ) (S : Finset (P ka K)) (v : P ka K) (A : Sat ka K Om) (m : ℕ) t t' χ (φ φ' : Fam ka K (k + 1) → Om), sq ^ 2 = Nat.card ka → (∀ V, B.IsUnif V (pi V : K)) → (∀ z ∈ S, K0 z = 0) → v ∉ S → 1 ≤ m →
  Eig sq (sS (insert v S)) φ A → Eig sq (sS (insert v S)) φ' A → HoweAt om ψ pi S m φ → HoweAt om ψ pi S m φ' → ScT True v t χ φ → ScT True v t' χ φ' → ∃ c, ∀ g, IsAdelicFamily g → φ' g = c * φ g
def HeckeEigensystemProperty := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (S : Finset (P ka K)) (v : P ka K) (A : Sat ka K Om) t χ, sq ^ 2 = Nat.card ka → v ∈ S → ∃ c : Om, IsOfFinOrder c ∧ ∀ φ : Fam ka K (k + 1) → Om,
  Eig sq (sS S) φ A → ScT False v t χ φ → ∀ g, IsAdelicFamily g → φ (g * Pi.mulSingle v (be k t)) = c * φ g
def FourOf : Prop := C0 → WhittakerFunctionUniqueness₂ → MirabolicWhittakerExistence → Four
def DiagOf : Prop := G0 → FiniteCuspDataOfLevel → CuspFormTwistsAndAdjoints → Diag
def HoweOf : Prop := G0 → G1 → Four → WhittakerFunctionUniqueness₂ → FormDeterminedByMirabolicWhittaker → CuspFormTwistsAndAdjoints → Lo.HoweSubgroupProperties → Howe
end PadicSections.G.FunctionFieldLanglands.B2
