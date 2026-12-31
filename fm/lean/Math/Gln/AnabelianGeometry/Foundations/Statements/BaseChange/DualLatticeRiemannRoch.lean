import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.ConstantExtension
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
def hk (V : P ka K) (j : ℤ) (φ : Fam ka K k → Om) (g : Fam ka K k) : Om := ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, fj V j c.out * φ (g * Pi.mulSingle V c.out)
def kr : List (P ka K × ℤ) → (Fam ka K k → Om) → Fam ka K k → Om
  | [], Φ => Φ
  | a :: l, Φ => fun u => hk a.1 a.2 (fun h => kr l Φ (h⁻¹ * u)) 1
def ev (k : ℕ) (sq : Om) (A : Sat ka K Om) (a : P ka K × ℤ) : Om := sq ^ ((k - 1) * a.1.deg * a.2.natAbs) * ((A a.1).map (· ^ a.2)).sum
def dl (l : List (P ka K × ℤ)) : ℤ := (l.map fun a : P ka K × ℤ => (a.1.deg : ℤ) * a.2).sum
def Inv (N : B.HDiv ka K) (φ : Fam ka K k → Om) : Prop := ∀ g, IsAdelicFamily g → (∀ γ : GL (Fin k) K, φ (cst γ * g) = φ g) ∧ ∀ h, IsInPrincipalCongruenceLevel N h → φ (g * h) = φ g
def Pl' (T : Finset (P ka K)) : ValuationSubringSet K := {V | ∃ z ∈ T, z.1 = V}
structure WeightData (ka K Om : Type) [Field ka] [Field K] [Algebra ka K] (k : ℕ) where
  T : Finset (P ka K)
  N : B.HDiv ka K
  c : P ka K → NonUnitalMatrixSubalgebra ka K k
  i : P ka K → NonUnitalMatrixSubalgebra ka K k
  J : P ka K → NonUnitalMatrixSubalgebra ka K k
  W : P ka K → GL (Fin k) K → Om
  z : P ka K
  t : Kˣ
  M : ℕ
def Chr (x : P ka K) (N : ℤ) (i J : NonUnitalMatrixSubalgebra ka K k) (Θ : GL (Fin k) K → Om) : Prop := (∀ h, Cong x N h → Θ h = 1) ∧ (∀ g ∈ OnePlusExtendedSubalgebra (one ka K) J, ∀ h ∈ OnePlusExtendedSubalgebra (one ka K) J, Θ (g * h) = Θ g * Θ h) ∧
  ∀ g ∈ OnePlusExtendedSubalgebra (one ka K) i, ∀ h ∈ OnePlusExtendedSubalgebra (one ka K) i, ∀ u : GL (Fin k) K, u.val + 1 = g.val + h.val → Θ u = Θ g * Θ h
def WeightData.IsValidWeightData (D : WeightData ka K Om k) : Prop := D.z ∈ D.T ∧ B.IsUnif D.z (D.t : K) ∧ 1 ≤ D.M ∧ (∀ x ∉ D.T, D.N x = 0) ∧ ∀ x ∈ D.T, IsNilpotentLevelSubalgebra x (D.N x) (D.i x) ∧ Nil x (D.J x) ∧
  (D.J x).toSubmodule = (D.c x).toSubmodule ⊔ (D.i x).toSubmodule ∧ (∀ a ∈ D.c x, ∀ b ∈ D.c x, Commute a b) ∧ (∀ a ∈ D.J x, ∀ b ∈ D.i x, a * b ∈ D.i x ∧ b * a ∈ D.i x) ∧
  ∃ L : List (Om × (GL (Fin k) K → Om)), (∀ y ∈ L, y.1 ∈ Subring.closure {a : Om | IsOfFinOrder a} ∧ Chr x (D.N x) (D.i x) (D.J x) y.2) ∧ ∀ g ∈ OnePlusExtendedSubalgebra (one ka K) (D.J x), D.W x g = (L.map fun y => y.1 * y.2 g).sum
def WeightData.b (D : WeightData ka K Om k) : ℕ := k * D.M * D.z.deg
section
variable (X : Ce ka K) (D : WeightData ka K Om k)
def IsNormTraceLift₂ (x : P ka K) (W' : G X k → Om) : Prop := ∀ c ∈ OnePlusExtendedSubalgebra X (D.c x), ∀ κ ∈ OnePlusExtendedSubalgebra X (D.i x), ∀ γ γ' : GL (Fin k) K, TwistedNorm₃ X c = io X γ →
  (io X γ').val - 1 = ∑ a ∈ Finset.range X.n, (((tg X)^[a] κ).val - 1) → W' (c * κ) = D.W x (γ * γ')
def bx (r : ℤ) (W' : P ka K → G X k → Om) (x : P ka K) (δ : G X k) : Om := wt X x (D.N x) (D.J x) (W' x) (if x = D.z then io X (sc k (D.t ^ (D.M * r))) * δ else δ)
def IsShiftedBaseKernel (r : ℤ) (Φ : ExtendedMatrixFamily X k → Om) : Prop := ∃ W' : P ka K → G X k → Om, (∀ x ∈ D.T, IsNormTraceLift₂ X D x (W' x)) ∧ IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W')
def IsLegListOffPlaces (r : ℤ) (l : List (P X.kb X.L × ℤ)) : Prop := dl l = D.b * r ∧ ∀ a ∈ l, a.2 ≠ 0 ∧ ∀ x ∈ D.T, ¬ liesOverPlace₄ X x a.1
def HasNoInvariantSubspace (Φ : ExtendedMatrixFamily X k → Om) : Prop := ∀ δ, Sup X Φ δ → ∀ Y : Submodule X.L (Fin k → X.L), (∀ v ∈ Y, δ.val *ᵥ (X.θ ∘ v) ∈ Y) → Y = ⊥ ∨ Y = ⊤
def az (r : ℤ) : ExtendedMatrixFamily X k := fun V => if liesOverPlace₄ X D.z V then io X (sc k (D.t ^ (D.M * r))) else 1
def Rop (N' : B.HDiv X.kb X.L) (Φ φ : ExtendedMatrixFamily X k → Om) (g : ExtendedMatrixFamily X k) : Om :=
  ∑ᶠ (c : ExtendedMatrixFamily X k ⧸ Subgroup.closure {h : ExtendedMatrixFamily X k | IsInPrincipalCongruenceLevel N' h}) (_ : IsAdelicFamily c.out), Φ c.out * φ ((tf X)^[X.n - 1] (g * c.out))
def CuspFormSpan (N' : B.HDiv X.kb X.L) (Q : (ExtendedMatrixFamily X k → Om) → Prop) : Submodule Om (ExtendedMatrixFamily X k → Om) :=
  Submodule.span Om {φ | IsCuspFormWithoutCentralCharacter N' φ ∧ (∀ g, ¬ IsAdelicFamily g → φ g = 0) ∧ (∀ g, φ (az X D 1 * g) = φ g) ∧ Q φ}
def HeckeEigenspace (N' : B.HDiv X.kb X.L) (sq : Om) (A : Sat X.kb X.L Om) := CuspFormSpan X D N' fun φ => ∀ V, N' V = 0 → EigAt sq φ V (A V)
def trc (Y : Submodule Om (ExtendedMatrixFamily X k → Om)) (R : (ExtendedMatrixFamily X k → Om) → ExtendedMatrixFamily X k → Om) : Om :=
  if h : ∃ T : Y →ₗ[Om] Y, ∀ φ g, IsAdelicFamily g → (T φ).1 g = R φ.1 g then LinearMap.trace Om Y h.choose else 0
end
section
variable (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) (m : ℕ) (D : WeightData ka K Om (k + 1))
def lw (k : ℕ) (K : Type) [Field K] : Matrix (Fin k) (Fin k) K := Matrix.of fun a b => if (a : ℕ) = b + 1 then 1 else 0
def IsTranslatedHoweType (x : P ka K) (g₀ : GL (Fin (k + 1)) K) : Prop := D.N x = 2 * m ∧ (∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x) ↔ Cong x m h) ∧ (∀ y ∈ D.c x, Commute y (lw (k + 1) K)) ∧ g₀ ∈ OnePlusExtendedSubalgebra (one ka K) (D.c x) ∧
  ∀ h : GL (Fin (k + 1)) K, D.W x (g₀ * h) = if Cong x m h then ((OnePlusExtendedSubalgebra (one ka K) (D.i x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.J x)) : Om) *
    ψ (-om (Pi.single x ((∑ i : Fin k, h.val i.castSucc i.succ) / (pi x : K) ^ (2 * m)))) else 0
def TyP : Prop := k + 1 < m ∧ (∃ g₀ : GL (Fin (k + 1)) K, g₀.val = (1 + (pi D.z : K)) • (1 + lw (k + 1) K) ∧ IsTranslatedHoweType om ψ pi m D D.z g₀) ∧ ∀ x ∈ D.T, x ≠ D.z → IsTranslatedHoweType om ψ pi m D x 1
def TyS (v : P ka K) (ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om) : Prop := v ∈ D.T ∧ ω ≠ 1 ∧ 1 ≤ m ∧ D.N v = 2 ∧ D.c v = ⊥ ∧
  (∀ y : Matrix (Fin (k + 1)) (Fin (k + 1)) K, y ∈ D.i v ↔ ∀ a b, y a b ∈ v.1 ∧ (b ≤ a → v.1.valuation (y a b) < 1)) ∧ (∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v) → ∀ a : v.1,
    a.1 = (∏ i : Fin k, h.val i.castSucc i.succ) * ((h.val - 1) (Fin.last k) 0 / (pi v : K)) → D.W v h = (Nat.card ka : Om) ^ (v.deg * (k + 1)) * ω (IsLocalRing.residue _ a)) ∧
  ∀ x ∈ D.T, x ≠ v → IsTranslatedHoweType om ψ pi m D x 1
end
def ForAllWeightData₂ (H : (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → (X : Ce ka K) → (Om : Type) → [Field Om] → (k : ℕ) → WeightData ka K Om k → B.HDiv X.kb X.L → Prop) : Prop :=
  ForAllConstantExtensions fun ka K _ _ _ X Om _ k => IsAlgClosed Om → ∀ (D : WeightData ka K Om k) N', D.IsValidWeightData → IsPullbackDivisor X D.N N' → H ka K X Om k D N'
def ForAllUniformizersAndPlaceSets (H : (ka K Om : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → ((P ka K → K) →ₗ[ka] ka) → AddChar ka Om → (P ka K → Kˣ) → ℕ → Finset (P ka K) → Prop) : Prop :=
  AllF fun ka K Om _ _ _ _ _ K0 om ψ k => ∀ (pi : P ka K → Kˣ) (T : Finset (P ka K)), (∀ V, B.IsUnif V (pi V : K)) → (∀ z ∈ T, K0 z = 0) → H ka K Om om ψ pi k T
def WeightDataExistence := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ z ∈ T, ∀ M m : ℕ, 1 ≤ M → k + 1 < m → (∃ D : WeightData ka K Om (k + 1), D.IsValidWeightData ∧ D.T = T ∧ D.M = M ∧ TyP om ψ pi m D) ∧
  ∀ ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K z) Om, ω ≠ 1 → ∃ D : WeightData ka K Om (k + 1), D.IsValidWeightData ∧ D.T = T ∧ D.M = M ∧ TyS om ψ pi m D z ω
def WeightLiftsMatch := ForAllWeightData₂ fun _ _ _ _ _ X _ _ _ D _ => (∀ x ∈ D.T, (∃ W', IsNormTraceLift₂ X D x W') ∧ ∀ W', IsNormTraceLift₂ X D x W' → IsTwistedClassLift X x (D.N x) (D.J x) W' (D.W x) ∧ ∀ W'', IsNormTraceLift₂ X D x W'' → ∀ δ ∈ OnePlusExtendedSubalgebra X (D.J x), W' δ = W'' δ) ∧
  ∀ r, ∃ Φ, IsShiftedBaseKernel X D r Φ
def DistinctLegsProduct := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ N T (Φ : ExtendedMatrixFamily X k → Om) Φx (x : P ka K) V j, IsProductOfLocalFunctions X N T Φ Φx → liesOverPlace₄ X x V →
  (x ∉ T → IsProductOfLocalFunctions X N (insert x T) (kr [(V, j)] Φ) (Function.update Φx x (lg X x V j))) ∧ (x ∈ T → N x = 0 → ∃ Ψ, IsProductOfLocalFunctions X N T (kr [(V, j)] Φ) (Function.update Φx x Ψ))
def TwoPlaceOperatorRelation := AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (V V' : P ka K) (j j' : ℤ) (φ : Fam ka K k → Om), (∀ g h : Fam ka K k, (∀ W, W ≠ V → W ≠ V' → h W = 1) → IsInPrincipalCongruenceLevel 0 h → φ (g * h) = φ g) →
  {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite ∧ (j ≠ 0 → j' ≠ 0 → hk V j (hk V' j' φ) = hk V' j' (hk V j φ)) ∧
  ∀ (sq : Om) (A : Sat ka K Om) g, sq ^ 2 = Nat.card ka → j ≠ 0 → EigAt sq φ V (A V) → IsAdelicFamily g → hk V j φ g = ev k sq A (V, j) * φ g
def DistinctLegsCount := ForAllWeightData₂ fun ka K _ _ _ X Om _ k D N' => ∀ r (l : List ((P X.kb X.L × ℤ) × P ka K × ℤ)) (Φ' : ExtendedMatrixFamily X k → Om) Φ, IsLegListOffPlaces X D r (l.map (·.1)) → (l.map (·.2.1)).Nodup →
  (∀ a ∈ l, liesOverPlace₄ X a.2.1 a.1.1 ∧ a.2.2 * a.2.1.deg = a.1.2 * X.n * a.1.1.deg) → IsShiftedBaseKernel X D r Φ' → IsShiftedBaseKernel (one ka K) D (X.n * r) Φ → IsEllipticSupported X (kr (l.map (·.1)) Φ') → IsEllipticSupported (one ka K) (kr (l.map (·.2)) Φ) →
  ∑ d ∈ Finset.range D.b, Tr X N' d (kr (l.map (·.1)) Φ') = ∑ d ∈ Finset.range D.b, Tr (one ka K) D.N d (kr (l.map (·.2)) Φ)
def LegRotationProperties := ForAllWeightData₂ fun _ _ _ _ _ X Om _ k D N' => ∀ r l (Φ : ExtendedMatrixFamily X k → Om), IsLegListOffPlaces X D r l → IsShiftedBaseKernel X D r Φ → (IsEllipticSupported X (kr l Φ) → HasFiniteTwistedSupport X N' (kr l Φ)) ∧ (∀ l' u, l.Perm l' → IsAdelicFamily u → kr l' Φ u = kr l Φ u) ∧
  ∀ d : ℤ, Tr X N' (d + D.b) (kr l Φ) = Tr X N' d (kr l Φ) ∧ ∀ (V : P X.kb X.L) (j : ℤ) l', l = (pl X V, j) :: l' → HasFiniteTwistedSupport X N' (kr l Φ) → Tr X N' d (kr l Φ) = Tr X N' (d + V.deg * j) (kr ((V, j) :: l') Φ)
def IR := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (X : Ce ka K) m (D : WeightData ka K Om (k + 1)) r l Φ, X.IsValidConstantExtension → D.IsValidWeightData → D.T = T → IsLegListOffPlaces X D r l → IsShiftedBaseKernel X D r Φ →
  (TyP om ψ pi m D ∧ r = 0 ∧ ∃ V W j, 0 < j ∧ l = [(V, j), (W, -1)]) ∨ (∃ v ω, TyS om ψ pi m D v ω) → HasNoInvariantSubspace X (kr l Φ) ∧ IsEllipticSupported X (kr l Φ)
def MapsToCuspFormsBothSides := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (X : Ce ka K) m (D : WeightData ka K Om (k + 1)) N' v ω r l Φ φ, X.IsValidConstantExtension → D.IsValidWeightData → D.T = T → IsPullbackDivisor X D.N N' → TyS om ψ pi m D v ω → IsLegListOffPlaces X D r l → IsShiftedBaseKernel X D r Φ →
  Inv N' φ → IsCuspFormWithoutCentralCharacter N' (Rop X N' (kr l Φ) φ)
def S0 := ForAllWeightData₂ fun _ _ _ _ _ X Om _ k D N' => ∀ (I : Type) [Fintype I] (la : I → Om) r (l : I → List (P X.kb X.L × ℤ)) (Φ : ExtendedMatrixFamily X k → Om), (∀ i, IsLegListOffPlaces X D r (l i)) → IsShiftedBaseKernel X D r Φ →
  let Ψ := ∑ i, la i • kr (l i) Φ; trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' Ψ) = ∑ i, la i * trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' (kr (l i) Φ)) ∧
  ((∀ φ, Inv N' φ → IsCuspFormWithoutCentralCharacter N' (Rop X N' Ψ φ)) → (∀ g : ExtendedMatrixFamily X k, IsAdelicFamily g → (∀ φ : ExtendedMatrixFamily X k → Om, IsCuspFormWithoutCentralCharacter N' φ → φ g = 0) → ∑ᶠ δ : G X k, Ψ (g⁻¹ * cst δ * tf X g) = 0) ∧
    ∑ d ∈ Finset.range D.b, Tr X N' d Ψ = trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' Ψ))
def S1 := ForAllWeightData₂ fun _ _ _ _ _ X Om _ k D N' => ∀ (sq : Om) (Φ₀ : ExtendedMatrixFamily X k → Om), sq ^ 2 = Nat.card X.kb → IsShiftedBaseKernel X D 0 Φ₀ → ∃ (n : ℕ) (A : Fin n → Sat X.kb X.L Om),
  (∀ i, Cusp k sq (Pl' N'.support) (A i)) ∧ (∀ A' : Sat X.kb X.L Om, HeckeEigenspace X D N' sq A' ≠ ⊥ ↔ ∃ i, ∀ V, N' V = 0 → A' V = A i V) ∧ (∀ i i', (∀ V, N' V = 0 → A i V = A i' V) → i = i') ∧
  ∀ r l Φ, IsLegListOffPlaces X D r l → IsShiftedBaseKernel X D r Φ → trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' (kr l Φ)) = ∑ i, trc X (HeckeEigenspace X D N' sq (A i)) (Rop X N' Φ₀) * (l.map (ev k sq (A i))).prod
def LegRelationOfDegree (k k' : ℕ) (sq : Om) (N : B.HDiv ka K) (Q : (Fam ka K k → Om) → Prop) : Prop := ∃ (M : ℕ) (A : Fin M → Sat ka K Om), (∀ i, ∃ j < k', Cusp j sq (Pl' N.support) (A i)) ∧
  ∀ (I : Type) [Fintype I] (la : I → Om) (a : I → P ka K × ℤ) (n : ℤ) (φ : Fam ka K k → Om), n ≠ 0 → (∀ i, N (a i).1 = 0 ∧ (a i).1.deg * (a i).2 = n) → (∀ i', ∑ i, la i * ev 1 sq (A i') (a i) = 0) →
    Inv N φ → Q (∑ i, la i • hk (a i).1 (a i).2 φ)
def ForAllLevels (H : (ka K Om : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → ℕ → Om → B.HDiv ka K → Prop) : Prop :=
  AllF fun ka K Om _ _ _ _ _ _ _ _ k => ∀ (sq : Om) (N : B.HDiv ka K), sq ^ 2 = Nat.card ka → 0 ≤ N → H ka K Om k sq N
def LegRelationFirstReduction := ForAllLevels fun _ _ _ _ _ _ _ k sq N => (∀ j, 0 < j → j < k → LegRelationOfDegree j (j + 1) sq N fun f => ∀ g, IsAdelicFamily g → f g = 0) → LegRelationOfDegree k k sq N (IsCuspFormWithoutCentralCharacter N)
def LegRelationSecondReduction := ForAllLevels fun _ _ _ _ _ _ _ k sq N => 0 < k → LegRelationOfDegree k k sq N (IsCuspFormWithoutCentralCharacter N) → LegRelationOfDegree k (k + 1) sq N fun f => ∀ g, IsAdelicFamily g → f g = 0
def CuspidalLegRelation := ForAllLevels fun _ _ _ _ _ _ _ k sq N => LegRelationOfDegree k k sq N (IsCuspFormWithoutCentralCharacter N)
def TwistsShareCoefficient := ForAllWeightData₂ fun _ _ _ _ _ X Om _ k D N' => ∀ (sq c : Om) (A : Sat X.kb X.L Om) (Φ₀ : ExtendedMatrixFamily X k → Om), sq ^ 2 = Nat.card X.kb → IsShiftedBaseKernel X D 0 Φ₀ → HeckeEigenspace X D N' sq A ≠ ⊥ →
  (HeckeEigenspace X D N' sq (A.tw c) ≠ ⊥ ↔ c ^ D.b = 1) ∧ (c ^ D.b = 1 → trc X (HeckeEigenspace X D N' sq (A.tw c)) (Rop X N' Φ₀) = trc X (HeckeEigenspace X D N' sq A) (Rop X N' Φ₀))
def CuspidalTypeRealization := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (sq : Om) (A : Sat ka K Om), sq ^ 2 = Nat.card ka → Cusp (k + 1) sq (Pl' T) A → ∃ M m₀, 1 ≤ M ∧ ∀ m ≥ m₀, ∀ (D : WeightData ka K Om (k + 1)) Φ₀,
  D.IsValidWeightData → D.T = T → D.M = M → TyP om ψ pi m D → IsShiftedBaseKernel (one ka K) D 0 Φ₀ → IsOfFinOrder (trc (one ka K) (HeckeEigenspace (one ka K) D D.N sq A) (Rop (one ka K) D.N Φ₀))
def SatakeTypeRealization := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (sq : Om) (A : Sat ka K Om), sq ^ 2 = Nat.card ka → IsSupercuspidalEigensystem k sq (Pl' T) A → ∃ (M m₀ : ℕ) (v : P ka K) (ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om), 1 ≤ M ∧ v ∈ T ∧ ω ≠ 1 ∧ ∀ m ≥ m₀, ∀ (D : WeightData ka K Om (k + 1)) Φ₀,
  D.IsValidWeightData → D.T = T → D.M = M → TyS om ψ pi m D v ω → IsShiftedBaseKernel (one ka K) D 0 Φ₀ → let c := fun A' : Sat ka K Om => trc (one ka K) (HeckeEigenspace (one ka K) D D.N sq A') (Rop (one ka K) D.N Φ₀);
  c A ≠ 0 ∧ ∀ A', IsIntegral ℤ (c A') ∧ (c A' ≠ 0 → ∀ e, (∀ V ∉ T, A' V = A'.tw e V) → e = 1)
def IsMirabolicEquivariantAt (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (t : K) (v : P ka K) (φ : Fam ka K (k + 1) → Om) : Prop := ∀ g, IsAdelicFamily g → ∀ h ∈ Kx (k + 1) v, IsMirabolicMatrix h →
  (∀ a b, b ≤ a → v.1.valuation ((h.val - 1) a b) < 1) → φ (g * Pi.mulSingle v h) = ψ (om (Pi.single v ((∑ i : Fin k, h.val i.castSucc i.succ) / t))) * φ g
def HoweIwahoriTypeLine := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (sq : Om) (A : Sat ka K Om), ∀ v ∈ T, sq ^ 2 = Nat.card ka →
  (∀ m, 1 ≤ m → ∀ φ φ' : Fam ka K (k + 1) → Om, Eig sq (Pl' T) φ A → Eig sq (Pl' T) φ' A → HoweAt om ψ pi (T.erase v) m φ → HoweAt om ψ pi (T.erase v) m φ' → IsMirabolicEquivariantAt om ψ (pi v) v φ → IsMirabolicEquivariantAt om ψ (pi v) v φ' → ∃ c : Om, ∀ g, IsAdelicFamily g → φ' g = c * φ g) ∧
  ∀ φ : Fam ka K (k + 1) → Om, Eig sq (Pl' T) φ A → ∃ m₀, ∀ m, m₀ ≤ m → ∃ φ', Eig sq (Pl' T) φ' A ∧ HoweAt om ψ pi (T.erase v) m φ' ∧
    φ' ∈ Submodule.span Om {f | ∃ h : Fam ka K (k + 1), (∀ V, V ∉ T.erase v → h V = 1) ∧ f = fun g => φ (g * h)}
def RiemannRochDualLattice := AllF fun ka K _ _ _ _ _ gen K0 _ _ k => ∀ (g : Fam ka K k) d (D : B.HDiv ka K) (r : Fin k → P ka K → K), IsAdelicFamily g → IsDeg g d → (∀ i, r i ∈ PadicSections.K.RepartitionSpace ka K) →
  (∀ v : Fin k → K, (∀ i, (fun V => ((g V)⁻¹.val *ᵥ v) i) ∈ PadicSections.K.RrA (K0 - D)) → v = 0) →
  ∃ b : ℕ, (b : ℤ) = k * (D.deg + 1 - gen) + d ∧ Nat.card {u : Fin k → K // ∀ i, (fun V => (u ᵥ* (g V).val) i - r i V) ∈ PadicSections.K.RrA D} = Nat.card ka ^ b
def LegCountImplications : Prop := (E0 → ClosureApproximationDescent → WeightLiftsMatch) ∧ (E0 → ClosureApproximationDescent → TwoPlaceOperatorRelation → DistinctLegsProduct) ∧ (E0 → L0 → L2 → L3 → TwistedTraceComparison → WeightLiftsMatch → DistinctLegsProduct → DistinctLegsCount) ∧ (OrbitSumFubini → E0 → TwistedClassNorms → ClassSumVolumeFactorization → SupportedCharpolySet → TwoPlaceOperatorRelation → DistinctLegsProduct → LegRotationProperties) ∧
  (Lo.IwasawaCartanDecomposition → E0 → ClosureApproximationDescent → TwistedClassNorms → WeightLiftsMatch → IR) ∧ (ScC → E0 → ClosureApproximationDescent → WeightLiftsMatch → TwoPlaceOperatorRelation → MapsToCuspFormsBothSides)
def SpectralSideImplications : Prop := (CuspFormsFiniteSupport → OrbitSumFubini → KernelOperatorTraceFormula → E0 → SupportedCharpolySet → TwoPlaceOperatorRelation → S0) ∧ (CuspFormsFiniteSupport → Diag → E0 → TwoPlaceOperatorRelation → S1 ∧ TwistsShareCoefficient) ∧ (LegRelationFirstReduction → LegRelationSecondReduction → CuspidalLegRelation) ∧
  (CuspFormsFiniteSupport → Howe → CuspidalTypeRealization) ∧ (CuspFormsFiniteSupport → HoweIwahoriTypeLine → SatakeTypeRealization)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
