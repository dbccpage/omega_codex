import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
structure Fn (k : Type) [Field k] where
  F : Type
  [f1 : Field F] [f2 : Algebra (RatFunc k) F] [f3 : FiniteDimensional (RatFunc k) F] [f4 : Algebra k F] [f5 : IsScalarTower k (RatFunc k) F]
attribute [instance] Fn.f1 Fn.f2 Fn.f3 Fn.f4 Fn.f5
section
variable {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L]
def OrderAtPlaceBound (V : Place k F) (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ ord V a
def HasValueAtPlace₉ (V : Place k F) (a : F) (c : k) : Prop := V.1.valuation (a - algebraMap k F c) < 1
def IsDivisorOfDualForm (d : Derivation k F F) (K : Dv k F) : Prop := ∀ V u, IsUnif V u → d u ≠ 0 ∧ K V = -ord V (d u)
def IsDiagonalExpansion (x : F) (t : F →ₐ[k] F⟦X⟧) : Prop := (∀ a, constantCoeff (t a) = a) ∧ t x = C x + X
def IsExpansionAtPlace (V : Place k F) (u : F) (θ : F →ₐ[k] LaurentSeries k) : Prop := IsUnif V u ∧ θ u = HahnSeries.single 1 1 ∧ ∀ a m, OrderAtPlaceBound V m a ↔ ∀ j < m, (θ a).coeff j = 0
def IsBundleWithSection {r : ℕ} (M : Place k F → Matrix (Fin r) (Fin r) F) : Prop := (∀ V, (M V).det ≠ 0) ∧ {V | M V ≠ 1}.Finite
def Bd {r : ℕ} (M : Place k F → Matrix (Fin r) (Fin r) F) (E : Dv k F) : Prop := ∃ v ≠ 0, ∀ V i, OrderAtPlaceBound V (-E V) ((M V *ᵥ v) i)
def HasExactFormWithPoles (p : ℕ) (d : Derivation k F F) (K E : Dv k F) : Prop := ∃ f, d f ≠ 0 ∧ d f ∈ LL (K + p • E)
def CoefficientAlongGraph {I : Type} [Fintype I] (t : F →ₐ[k] F⟦X⟧) (ψ : F →ₐ[k] L) (l : I → L) (v : I → F) (r : ℕ) : L := ∑ a, l a * ψ (coeff r (t (v a)))
def HasFunctionWithZeros (ρ : Prop) (g n : ℕ) (t : F →ₐ[k] F⟦X⟧) (K : Dv k F) (ψ : Option (Fin g) → F →ₐ[k] L) : Prop := Function.Injective ψ ∧ (∃ w : Fin g → F, (∀ j, w j ∈ LL K) ∧ (of fun i j => ψ (some i) (w j)).det ≠ 0) ∧
  ∃ (D : Dv k F) (m : ℕ) (v : Fin (m + 1) → F) (l : Fin (m + 1) → L), deg D = n * g + 1 ∧ LinearIndependent k v ∧ (∀ a, v a ∈ LL D) ∧ l 0 = 1 ∧ CoefficientAlongGraph t (ψ none) l v 0 = 0 ∧ (∀ i, ∀ r < n, CoefficientAlongGraph t (ψ (some i)) l v r = 0) ∧
    (ρ → ∀ (μ : Fin (m + 1) → L) (ν : Fin g → L), μ 0 = 0 → CoefficientAlongGraph t (ψ none) μ v 0 = 0 → (∀ i, ∀ r < n, CoefficientAlongGraph t (ψ (some i)) μ v r + ν i * (r + 1) * CoefficientAlongGraph t (ψ (some i)) l v (r + 1) = 0) → μ = 0 ∧ ν = 0)
variable (k F L) in
structure CurveMapWithPlaces where
  ψ : F →ₐ[k] L
  π : Place k L → Place k F
  ov : ∀ τ a, ψ a ∈ τ.1 ↔ a ∈ (π τ).1
def CurveMapWithPlaces.dg (m : CurveMapWithPlaces k F L) : ℕ := Module.finrank m.ψ.fieldRange L
def PushforwardPlaceDivisor {J : Type} [Fintype J] (m : J → CurveMapWithPlaces k F L) (n : J → ℕ) (τ : Place k L) : Dv k F := ∑ j, single ((m j).π τ) (n j : ℤ)
def IsGaloisFamily (g n : ℕ) (t : F →ₐ[k] F⟦X⟧) (K : Dv k F) (m : Option (Fin g) → CurveMapWithPlaces k F L) : Prop := HasFunctionWithZeros False g n t K (fun i => (m i).ψ) ∧ Nat.card {γ : L ≃ₐ[k] L // ∀ a, γ ((m none).ψ a) = (m none).ψ a} = (m none).dg
end
section
variable {k : Type} [Field k] [IsAlgClosed k] (Y : Fn k)
abbrev AuxiliaryDivisorType : Type := Dv k Y.F ⧸ AbsoluteGrothendieck.ClassGroupPTorsion.principalDivisorSubgroup k Y.F
def PicardTorsion (n : ℕ) : Set (AuxiliaryDivisorType Y) := {c | n • c = 0}
end
def A0 (R : ∀ (_ : ℕ) (k : Type) [Field k] [IsAlgClosed k] (Y : Fn k), Derivation k Y.F Y.F → Y.F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (Y : Fn k) d x, d x = 1 → R p k Y d x
def A1 (R : ∀ (_ _ : ℕ) (k : Type) [Field k] [IsAlgClosed k] (Y : Fn k), Derivation k Y.F Y.F → (Y.F →ₐ[k] Y.F⟦X⟧) → Dv k Y.F → Prop) : Prop :=
  A0 fun p k _ _ Y d x => ∀ (g : ℕ) t K, IsRiemannGenus k Y.F g → IsDiagonalExpansion x t → IsDivisorOfDualForm d K → R p g k Y d t K
def HS : Prop := A0 fun _ k _ _ Y d x => (∃ t : Y.F →ₐ[k] _, IsDiagonalExpansion x t) ∧ (∃ K, IsDivisorOfDualForm d K) ∧ {V : Place k Y.F | ¬ ∃ c, IsUnif V (x - algebraMap k _ c)}.Finite ∧
  (∀ (L : Type) [Field L] [Algebra k L], (∀ A B : Y.F →ₐ[k] L⟦X⟧, (∀ a, constantCoeff (A a) = constantCoeff (B a)) → A x = B x → A = B) ∧ ∀ (ψ : Y.F →ₐ[k] L) (δ : Derivation k L L) a, δ (ψ a) = ψ (d a) * δ (ψ x)) ∧
  ∀ t : Y.F →ₐ[k] _, IsDiagonalExpansion x t → (∀ a r, d (coeff r (t a)) = (r + 1) * coeff (r + 1) (t a)) ∧ ∀ (V : Place k Y.F) c, IsUnif V (x - algebraMap k _ c) → ∀ a ∈ V.1, (∀ r, coeff r (t a) ∈ V.1) ∧ ∀ m : ℕ, OrderAtPlaceBound V m a ↔ ∀ r < m, HasValueAtPlace₉ V (coeff r (t a)) 0
def ExpansionAtPlace : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (Y : Fn k) (V : Place k Y.F) (u : V.1), IsUnif V u.1 → ∃ θ : V.1 →+* k⟦X⟧, θ u = X ∧ (∀ c, θ ⟨_, V.2.1 c⟩ = C c) ∧ ∀ a (m : ℕ), X ^ m ∣ θ a ↔ OrderAtPlaceBound V m a.1
def RiemannRochWithForms : Prop := A1 fun _ g k _ _ _ _ _ K => ∀ D, (dm k (LL D) : ℤ) - dm k (LL (K - D)) = deg D + 1 - g
def FunctionFieldAuxiliaryStatement : Prop := A0 fun _ k _ _ Y d _ => ∀ (V : Place k Y.F) u, IsUnif V u → (∃ θ, IsExpansionAtPlace V u θ) ∧ ∀ θ, IsExpansionAtPlace V u θ → ∀ a j, (θ (d a / d u)).coeff j = (j + 1) * (θ a).coeff (j + 1)
def PrescribedPrincipalParts : Prop := A1 fun _ _ k _ _ Y d _ K => ∀ (I : Type) [Fintype I] (P : I → Place k Y.F) (u : I → Y.F) (θ : I → Y.F →ₐ[k] LaurentSeries k) (n : I → ℤ) (φ : I → LaurentSeries k), Function.Injective P → (∀ i, IsExpansionAtPlace (P i) (u i) (θ i)) →
  ((∀ h ∈ LL (K + ∑ i, Finsupp.single (P i) (n i)), ∑ i, (θ i (h / d (u i)) * φ i).coeff (-1) = 0) ↔ ∃ f, (∀ V ∉ Set.range P, f ∈ V.1) ∧ ∀ i, ∀ j < n i, (θ i f).coeff j = (φ i).coeff j)
def ConnectionPthPower : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (D : Derivation ℤ A A), p.Prime → (p : A) = 0 → (∀ a, D^[p] a = 0) → ∀ h a, (fun b => D b + h * b)^[p] a = (h ^ p + D^[p - 1] h) * a
def OperatorOnForms : Prop := A1 fun p _ k _ _ Y d _ K => ∃ c : Y.F →+ Y.F, (∀ h, c h ^ p = -d^[p - 1] h ∧ (∀ a, c (a ^ p * h) = a * c h) ∧ (c h = 0 ↔ ∃ f, h = d f) ∧ (c h = h ↔ ∃ f, h = d f / f) ∧ ∀ E, h ∈ LL (K + p • E) → c h ∈ LL (K + E)) ∧
  ∀ U : Submodule k Y.F, Module.Finite k U → {h ∈ U | c h = h}.Finite ∧ ((∀ h ∈ U, c h ∈ U ∧ (c h = 0 → h = 0)) → U ≤ Submodule.span k {h ∈ U | c h = h})
def BB : Prop := A1 fun p _ k _ _ Y d _ K => ∃ M : Place k Y.F → Matrix (Fin (p - 1)) (Fin (p - 1)) Y.F, IsBundleWithSection M ∧ ∀ E, Bd M E ↔ HasExactFormWithPoles p d K E
def W : Prop := ∀ (k : Type) [Field k] (g : ℕ) (x : Fin g → MvPowerSeries (Fin g) k) (A : Matrix (Fin g) (Fin g) _), Ideal.span (Set.range x) = IsLocalRing.maximalIdeal _ →
  IsLocalRing.maximalIdeal _ ≤ (Ideal.span (Set.range (x ᵥ* A))).radical → A.det ≠ 0
def LA : Prop := ∀ (k : Type) [Field k] (g a b a' b' : ℕ) (α : Matrix (Fin b) (Fin a) (MvPowerSeries (Fin g) k)) (α' : Matrix (Fin b') (Fin a') _) (c : Matrix (Fin a') (Fin a) _) (c' : Matrix (Fin b') (Fin b) _) e,
  a + 1 = b + g → a' + 1 = b' + g → c' * α = α' * c → (∀ w, ∃ v r, w = α *ᵥ v + (r : MvPowerSeries (Fin g) k) • e) → (∀ w, ∃ v r, w = α' *ᵥ v + (r : MvPowerSeries (Fin g) k) • c' *ᵥ e) → (∀ r : MvPowerSeries (Fin g) k, (∃ v, r • c' *ᵥ e = α' *ᵥ v) ↔ ¬ IsUnit r) →
  (∀ i, ∃ (N : ℕ) (v : _), (MvPowerSeries.X i : MvPowerSeries (Fin g) k) ^ N • e = α *ᵥ v) → ∀ v, α *ᵥ v = 0 → c *ᵥ v = 0 → v = 0
def F1 : Prop := A1 fun p _ _ _ _ _ d _ K => ∃ E, deg E = 0 ∧ ¬ HasExactFormWithPoles p d K E
def F2 : Prop := A0 fun _ k _ _ Y _ _ => ∀ r (M : Place k Y.F → Matrix (Fin r) (Fin r) Y.F) E₀, IsBundleWithSection M → ¬ Bd M E₀ → ∃ C, ∀ n : ℕ, (n : k) ≠ 0 → (PicardTorsion Y n).Finite → ∀ z, deg z = deg E₀ →
  {c ∈ PicardTorsion Y n | ∃ E : Dv k Y.F, c = E ∧ Bd M (z + E)}.ncard * n ^ 2 ≤ C * (PicardTorsion Y n).ncard
def ContractionStatement : Prop := ∀ (k I : Type) [Field k] [Fintype I] (Φ : (I → k⟦X⟧) → I → k⟦X⟧) (A : Matrix I I k), A.det ≠ 0 → (∀ i, X ∣ Φ 0 i) →
  (∀ v w (m : ℕ), (∀ i, X ∣ v i ∧ X ^ (m + 1) ∣ w i) → ∀ i, X ^ (m + 2) ∣ Φ (v + w) i - Φ v i - (A.map C *ᵥ w) i) → ∃ v, (∀ i, X ∣ v i) ∧ Φ v = 0
def NonspecialPointsExist : Prop := A1 fun _ g k _ _ Y _ _ _ => ∀ S : Finset (Place k Y.F), ∃ P : Option (Fin g) → Place k Y.F, Function.Injective P ∧ ∀ j, P j ∉ S ∧ dm k (LL (∑ i, single (P i) 1 - single (P j) 1)) = 1
def FormalSolutionExists : Prop := A1 fun _ g k _ _ Y _ t K => ∀ n : ℕ, (n : k) ≠ 0 → 2 ≤ n → ∃ ψ : _ → Y.F →ₐ[k] LaurentSeries k, HasFunctionWithZeros True g n t K ψ
def AlgebraicAndSeparable : Prop := A1 fun _ g k _ _ Y _ t K => ∀ (n : ℕ) (L : Type) [Field L] [Algebra k L] (ψ : _ → Y.F →ₐ[k] L), HasFunctionWithZeros True g n t K ψ → ∃ (T : Fn k) (m : _ → CurveMapWithPlaces k Y.F T.F), IsGaloisFamily g n t K m
def CurvePullbackStatement : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (Y T : Fn k), (∀ ψ, ∃ m : CurveMapWithPlaces k Y.F T.F, m.ψ = ψ) ∧ ∀ (m : CurveMapWithPlaces k Y.F T.F) (u : Place k Y.F → Y.F), (∀ V, IsUnif V (u V)) → Function.Surjective m.π ∧ m.dg ≠ 0 ∧
  (∀ τ a, 0 < ord τ (m.ψ (u (m.π τ))) ∧ ord τ (m.ψ a) = ord (m.π τ) a * ord τ (m.ψ (u (m.π τ)))) ∧ ∀ E : Dv k Y.F, ∃ E' : Dv k T.F, (∀ τ, E' τ = E (m.π τ) * ord τ (m.ψ (u (m.π τ)))) ∧ deg E' = m.dg * deg E
def LF : Prop := A1 fun _ _ k _ _ Y d t _ => ∀ (T : Fn k) (I J : Type) [Fintype I] [Fintype J] (m : J → CurveMapWithPlaces k Y.F T.F) (n : J → ℕ) (l : I → T.F) (l' : I → k) (v : I → Y.F) τ Q u (b : ℤ), (Function.Injective fun j => (m j).ψ) → (∀ j, (m j).π τ = Q) →
  IsUnif Q u → (∀ a, HasValueAtPlace₉ τ (l a) (l' a) ∧ OrderAtPlaceBound Q (-b) (v a)) → (∀ j, ∀ r < n j, CoefficientAlongGraph t (m j).ψ l v r = 0) → (Function.Injective fun j => (m j).ψ u) ∧ OrderAtPlaceBound Q (∑ j, n j - b) (∑ a, l' a • v a) ∧
    (∀ c : I → k, (∀ a, HasValueAtPlace₉ Q (v a * u ^ b) (c a)) → OrderAtPlaceBound τ (∑ j, n j * ord τ ((m j).ψ u)) (∑ a, c a • l a)) ∧
    ∀ j N w, N = ∑ i, n i * ord τ ((m i).ψ u - (m j).ψ u) → w = CoefficientAlongGraph t (m j).ψ l v (n j) * (m j).ψ (u ^ b / d u ^ n j) → OrderAtPlaceBound τ N w ∧ (OrderAtPlaceBound τ (N + 1) w ↔ OrderAtPlaceBound Q (∑ j, n j - b + 1) (∑ a, l' a • v a))
def DeterminantVanishesWhereGraphsMeet : Prop := A0 fun _ k _ _ Y _ _ => ∀ (T : Fn k) g (m : Fin g → CurveMapWithPlaces k Y.F T.F) (u : Place k Y.F → Y.F) (E : Dv k Y.F) (w : Fin g → Y.F) τ, (∀ V, IsUnif V (u V)) → (∀ j, w j ∈ LL E) →
  OrderAtPlaceBound τ (∑ i, ((∑ j with j < i ∧ (m j).π τ = (m i).π τ, ord τ ((m j).ψ (u ((m i).π τ)) - (m i).ψ (u ((m i).π τ)))) - E ((m i).π τ) * ord τ ((m i).ψ (u ((m i).π τ))))) (of fun i j => (m i).ψ (w j)).det
def FamilyDegree₂ : Prop := A1 fun _ g k _ _ Y _ t K => ∀ (T : Fn k) n (m : _ → CurveMapWithPlaces k Y.F T.F), n ≠ 0 → IsGaloisFamily g n t K m → (∑ i, (m (some i)).dg) * n ^ 2 ≤ g * (m none).dg ∧
  ∃ c : AuxiliaryDivisorType Y, ∀ τ, c = (n • PushforwardPlaceDivisor (fun i => m (some i)) 1 τ + single ((m none).π τ) 1 : Dv k Y.F)
def InfinitelyOftenImpliesAlways : Prop := A0 fun _ k _ _ Y _ _ => ∀ (T : Fn k) (J : Type) [Fintype J] (m : J → CurveMapWithPlaces k Y.F T.F) n (D : Dv k Y.F), {τ | 0 < dm k (LL (D - PushforwardPlaceDivisor m n τ))}.Infinite → ∀ τ, 0 < dm k (LL (D - PushforwardPlaceDivisor m n τ))
def SingleMinorStatement : Prop := A0 fun _ k _ _ Y _ _ => ∀ r (M : Place k Y.F → Matrix (Fin r) (Fin r) Y.F) e, IsBundleWithSection M → ∃ C, ∀ (T : Fn k) g (m : Fin g → CurveMapWithPlaces k Y.F T.F) c τ, (Function.Injective fun j => (m j).ψ) → deg c = e →
  ¬ Bd M (c - PushforwardPlaceDivisor m 1 τ) → {τ | Bd M (c - PushforwardPlaceDivisor m 1 τ)}.Finite ∧ {τ | Bd M (c - PushforwardPlaceDivisor m 1 τ)}.ncard ≤ C * ∑ i, (m i).dg
def SingleFreeOrbit : Prop := A1 fun _ g k _ _ Y _ t K => ∀ (T : Fn k) n (m : _ → CurveMapWithPlaces k Y.F T.F), n ≠ 0 → IsGaloisFamily g n t K m → (PicardTorsion Y n).Finite → ∃ (τ₁ : _) (H : AddSubgroup (AuxiliaryDivisorType Y)), ↑H ⊆ PicardTorsion Y n ∧ ∀ (B : Set (AuxiliaryDivisorType Y)) S,
  S = {τ | ((PushforwardPlaceDivisor (fun i => m (some i)) 1 τ₁ - PushforwardPlaceDivisor (fun i => m (some i)) 1 τ : Dv k Y.F) : AuxiliaryDivisorType Y) ∈ B} → S.Finite → {h ∈ H | h ∈ B}.ncard * (m none).dg ≤ S.ncard * Nat.card H
def WalkStatement : Prop := ∀ (A : Type) [AddCommGroup A] (H N : AddSubgroup A) (B S : Set A) (C q : ℕ) y z, Finite N → H ≤ N → C < q → 0 ∈ S → y ∉ B → (∀ w, ∀ s ∈ S, w + s ∉ B → {h ∈ H | w + h ∈ B}.ncard * q ≤ C * Nat.card H) →
  (∀ c ∈ N, y - (z + c) ∈ AddSubmonoid.closure S) → {c ∈ N | z + c ∈ B}.ncard * q ≤ C * Nat.card N
def CurveFamilyExample : Prop := ∀ q : ℕ, q.Prime → ¬ A1 fun p _ _ _ _ _ _ _ _ => p ≠ q
def OfF : Prop := (HS → CurveFamilyExample ∧ RiemannRochWithForms ∧ (ConnectionPthPower → OperatorOnForms) ∧ BB ∧ (ExpansionAtPlace → FunctionFieldAuxiliaryStatement) ∧ (FunctionFieldAuxiliaryStatement → RiemannRochWithForms → PrescribedPrincipalParts)) ∧ (W → LA) ∧ (RiemannRochWithForms → NonspecialPointsExist) ∧ (HS → ExpansionAtPlace → RiemannRochWithForms → ContractionStatement → NonspecialPointsExist → FormalSolutionExists) ∧ (HS → CurvePullbackStatement → AlgebraicAndSeparable) ∧ (HS → ExpansionAtPlace → CurvePullbackStatement → LF) ∧
  (HS → CurvePullbackStatement → LF → DeterminantVanishesWhereGraphsMeet ∧ InfinitelyOftenImpliesAlways ∧ SingleMinorStatement ∧ (RiemannRochWithForms → DeterminantVanishesWhereGraphsMeet → FamilyDegree₂)) ∧ (CurvePullbackStatement → InfinitelyOftenImpliesAlways → FamilyDegree₂ → SingleFreeOrbit) ∧ (HS → CurvePullbackStatement → FormalSolutionExists → AlgebraicAndSeparable → FamilyDegree₂ → SingleMinorStatement → SingleFreeOrbit → WalkStatement → F2)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
