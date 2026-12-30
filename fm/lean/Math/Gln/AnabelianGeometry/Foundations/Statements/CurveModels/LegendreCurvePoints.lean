import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK)
section D
variable {κ K L F : Type} [Field κ] [Field K] [Field L] [Field F]
def LegendreAffineCurve (a : K) : WeierstrassCurve.Affine K := ⟨0, -(1 + a), 0, a, 0⟩
abbrev Pt (a : K) := (LegendreAffineCurve a).Point
def HasAffineCoordinates₂ {a : K} (P : Pt a) (x y : K) : Prop := ∃ h : (LegendreAffineCurve a).Nonsingular x y, P = WeierstrassCurve.Affine.Point.some x y h
def IsLegendreParameter (a : K) : Prop := (2 : K) ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1
def im {a : K} (a' : L) (s : K → L → Prop) (P : Pt a) : Pt a' :=
  if h : ∃ P' : Pt a', ∃ x y x' y', HasAffineCoordinates₂ P x y ∧ s x x' ∧ s y y' ∧ HasAffineCoordinates₂ P' x' y' then h.choose else 0
variable [Algebra K L] (a : K)
abbrev PtL (L : Type) [Field L] [Algebra K L] := Pt (algebraMap K L a)
def ct (P : Pt a) : PtL a L := im _ (fun x x' => algebraMap K L x = x') P
def vp (u : PtL a L) (Q : HPlace K L) : Pt a := im a (Val Q) u
def IsNonconstantPoint (u : PtL a L) : Prop := u ∉ Set.range (ct a)
def IsPointPushforward (u : PtL a L) (φ : Pic K L →+ Pt a) : Prop := ∀ Q, φ (QuotientAddGroup.mk (Finsupp.single Q 1)) = vp a u Q
def IsPointPullback (u : PtL a L) (P : Pt a) (E : HDiv K L) : Prop := ∀ Q, (vp a u Q ≠ P → E Q = 0) ∧
  (vp a u Q = P → ∀ x y t, HasAffineCoordinates₂ (u - ct a P) x y → IsUnif Q t → Q.1.valuation (x / y) = Q.1.valuation t ^ E Q)
def IsPicardPullbackMap (u : PtL a L) (ψ : Pt a →+ Pic K L) : Prop := ∀ P E E', IsPointPullback a u P E → IsPointPullback a u 0 E' → ψ P = QuotientAddGroup.mk (E - E')
def pu (u : PtL a L) : Pic K L →+ Pt a := epsilon (IsPointPushforward a u)
def pl (u : PtL a L) : Pt a →+ Pic K L := epsilon (IsPicardPullbackMap a u)
def P0 (K L : Type) [Field K] [Field L] [Algebra K L] : AddSubgroup (Pic K L) := AddSubgroup.closure {x | ∃ Q Q', x = df Q Q'}
def HasCoordsIn₂ {a : K} (S : Set K) (u : Pt a) : Prop := ∀ x y, HasAffineCoordinates₂ u x y → x ∈ S ∧ y ∈ S
def IsRationalEndomorphism (S : Set K) (δ : AddMonoid.End (Pt a)) : Prop := δ = 0 ∨ ∃ p : Fin 3 → MvPolynomial (Fin 2) K, (∀ i d, (p i).coeff d ∈ S) ∧
  ∀ᶠ P in cofinite, ∀ x y, HasAffineCoordinates₂ P x y → MvPolynomial.eval ![x, y] (p 2) ≠ 0 ∧
    HasAffineCoordinates₂ (δ P) (MvPolynomial.eval ![x, y] (p 0) / MvPolynomial.eval ![x, y] (p 2)) (MvPolynomial.eval ![x, y] (p 1) / MvPolynomial.eval ![x, y] (p 2))
def IsSupersingularParameter (l : ℕ) (ε : ℤˣ) (a : κ) : Prop := IsLegendreParameter a ∧ a ^ l ^ 2 = a ∧ ∀ (L : Type) [Field L] [Algebra κ L] (P : PtL a L) x y, HasAffineCoordinates₂ P x y →
  HasAffineCoordinates₂ (((ε : ℤ) * l) • P) (x ^ l ^ 2) (y ^ l ^ 2)
def IsConstantFieldExtension₄ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] : Prop :=
  l.Prime ∧ CharP κ l ∧ IsAlgClosed κ ∧ PadicSections.V.IsAlgebraicOverFiniteField κ ∧ IsAlgClosed K ∧ IsFunField κ F ∧ IsFunField K L ∧ PadicSections.V.IsConstantFieldExtension κ F K L ∧
    ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)
def IsFrobeniusWithFiniteOrbits [Algebra F L] (q : ℕ) (s : ConstantPreservingAut₃ K L) : Prop := (∀ c, s.σ (algebraMap K L c) = algebraMap K L (c ^ q)) ∧
  ∀ z : F, (∃ z', s.σ (algebraMap F L z) = algebraMap F L z') ∧ ∃ N > (0 : ℕ), (s.σ ^ N) (algebraMap F L z) = algebraMap F L z
def IsQuaternionPair (S : Set K) (I J : AddMonoid.End (Pt a)) : Prop := IsRationalEndomorphism a S I ∧ IsRationalEndomorphism a S J ∧ I * J = -(J * I) ∧
  (∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ I * I = m ∧ J * J = n) ∧
  ∀ δ, IsRationalEndomorphism a S δ → ∃ (N : ℤ) (c : Fin 4 → ℤ), N ≠ 0 ∧ N • δ = c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J)
end D
def E1 : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (R : V →+* L) (a : V), IsLocalHom R → IsLegendreParameter (R a) →
  ∃ φ : Pt a.1 →+ Pt (R a), ∀ P, φ P = im (R a) (fun x x' => ∃ h : x ∈ V, R ⟨x, h⟩ = x') P
def E2 : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (a : K), IsFunField K L → IsLegendreParameter a →
  ∀ u : PtL a L, IsPointPushforward a u (pu a u) ∧ (∀ v, pu a (u + v) = pu a u + pu a v) ∧ (¬ IsNonconstantPoint a u ↔ ∀ x ∈ P0 K L, pu a u x = 0)
def E3 : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (a : K), IsFunField K L → IsLegendreParameter a → ∀ u : PtL a L, IsNonconstantPoint a u →
  (∀ P, ∃! E, IsPointPullback a u P E) ∧ IsPicardPullbackMap a u (pl a u) ∧ (∃ d > (0 : ℕ), ∀ P, pl a u P ∈ P0 K L ∧ pu a u (pl a u P) = d • P) ∧
  ∀ x y (m c : K) P P' E E' E'' E₀, HasAffineCoordinates₂ u x y → IsPointPullback a u P E → IsPointPullback a u P' E' → IsPointPullback a u (-(P + P')) E'' → IsPointPullback a u 0 E₀ → ∀ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ P x₀ y₀ → HasAffineCoordinates₂ P' x₁ y₁ →
    (P' = -P → IsPrincipalDivisorOf (x - algebraMap K L x₀) (E + E' - 2 • E₀)) ∧
    (x₀ ≠ x₁ → y₀ = m * x₀ + c → y₁ = m * x₁ + c → IsPrincipalDivisorOf (y - algebraMap K L m * x - algebraMap K L c) (E + E' + E'' - 3 • E₀))
def E4 : Prop := ∀ (l : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], l.Prime → l ≠ 2 → CharP κ l → ∃ (a : κ) (ε : ℤˣ), IsSupersingularParameter l ε a
def X0 : Prop := ∀ (l : ℕ) (κ F K : Type) [Field κ] [Field F] [Field K] [Algebra κ F] [Algebra κ K], l.Prime → CharP κ l → IsAlgClosed κ →
  PadicSections.V.IsAlgebraicOverFiniteField κ → IsAlgClosed K → IsFunField κ F → ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra F L), IsConstantFieldExtension₄ l κ F K L
def X1 : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L], IsConstantFieldExtension₄ l κ F K L → (∃ φ : Pic κ F →+ Pic K L, Function.Injective φ ∧ ∀ W : HPlace κ F, (∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1) ∧
    ∀ W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1 → (∀ t, IsUnif W t → IsUnif W' (algebraMap F L t)) ∧
      φ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single W' 1)) ∧
  (∀ ι : F →ₐ[κ] K, ∃! Q : HPlace K L, ∀ z, Val Q (algebraMap F L z) (ι z)) ∧
  ∀ (s : F ≃+* F) (g : K ≃+* K), (∀ c, ∃ c', s (algebraMap κ F c) = algebraMap κ F c' ∧ g (algebraMap κ K c) = algebraMap κ K c') →
    ∃ s' : ConstantPreservingAut₃ K L, OnK s' g ∧ ∀ z, s'.σ (algebraMap F L z) = algebraMap F L (s z)
def T1 : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L], IsConstantFieldExtension₄ l κ F K L → ∀ (a : κ) ε, IsSupersingularParameter l ε a → ∀ u : PtL (algebraMap κ K a) L, HasCoordsIn₂ (Set.range (algebraMap F L)) u →
  (∀ v, HasCoordsIn₂ (Set.range (algebraMap F L)) v → IsNonconstantPoint _ v → ∃ r : ℕ, IsRationalEndomorphism _ (Set.range (algebraMap κ K)) (l ^ r • (pu _ u).comp (pl _ v))) ∧
  ∀ δ, IsRationalEndomorphism _ (Set.range (algebraMap κ K)) δ → ∃ u', HasCoordsIn₂ (Set.range (algebraMap F L)) u' ∧ ∀ x ∈ P0 K L, pu _ u' x = δ (pu _ u x)
def T0 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (a : K) (S : Subfield K), IsLegendreParameter a → a ∈ S → IsRationalEndomorphism a S 1 ∧
  ∀ δ δ', IsRationalEndomorphism a S δ → IsRationalEndomorphism a S δ' → IsRationalEndomorphism a S (δ - δ') ∧ IsRationalEndomorphism a S (δ * δ') ∧ (δ ≠ 0 → Function.Surjective δ ∧ {P | δ P = 0}.Finite)
def T2 : Prop := ∀ (l : ℕ) (κ K : Type) [Field κ] [Field K] [Algebra κ K] (a : κ) ε, l.Prime → CharP κ l → IsAlgClosed κ → PadicSections.V.IsAlgebraicOverFiniteField κ → IsAlgClosed K →
  IsSupersingularParameter l ε a → (∃ I J, IsQuaternionPair (algebraMap κ K a) (Set.range (algebraMap κ K)) I J) ∧ ∀ δ ≠ 0, IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ → ∃ δ', ∃ N ≠ (0 : ℤ), IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ' ∧ δ' * δ = N
def IsDualBasisOfMaps {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (S : Set K) (T : Set L) {n : ℕ} (u u' : Fin n → PtL a L) (N : ℕ) : Prop := 0 < N ∧
  (∀ i, HasCoordsIn₂ T (u i) ∧ HasCoordsIn₂ T (u' i) ∧ IsNonconstantPoint a (u i) ∧ ∀ j P, pu a (u' i) (pl a (u j) P) = if i = j then N • P else 0) ∧
  ∀ v, HasCoordsIn₂ T v → ∀ x ∈ P0 K L, pu a v (N • x - ∑ i, pl a (u i) (pu a (u' i) x)) = 0
def B1 : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L], IsConstantFieldExtension₄ l κ F K L → ∀ (a : κ) ε, IsSupersingularParameter l ε a → ∀ (T : Finset (HPlace K L)) (m : ℕ), (∀ W ∈ T, W.1.comap (algebraMap F L) ≠ ⊤) →
  ∃ (n : ℕ) (u u' : Fin n → _) (N : ℕ), IsDualBasisOfMaps (algebraMap κ K a) (Set.range (algebraMap κ K)) (Set.range (algebraMap F L)) u u' N ∧ ∀ i, ∃ x y, HasAffineCoordinates₂ (u i) (x ^ l ^ m) (y ^ l ^ m) ∧ x ∈ (Set.range (algebraMap F L)) ∧ y ∈ (Set.range (algebraMap F L)) ∧
    ∀ W ∈ T, Val W x 0 ∧ Val W y 0
def B2 : Prop := ∀ (l p f : ℕ) (κ F : Type) [Field κ] [Field F] [Algebra κ F] (a : κ) ε (s : ConstantPreservingAut₃ κ F), IsConstantFieldExtension₄ l κ F κ F → p.Prime → p ≠ l → 0 < f → IsSupersingularParameter l ε a →
  IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * f)) s → ∃ c : ℕ, ∀ x (n : ℕ), p ^ n • x = 0 → (∀ u : PtL a F, pu a u x = 0) →
    ∃ y, p ^ c • x = Pic.push s y - ((ε : ℤ) * l) ^ f • y ∧ p ^ n • y = 0
def Z1 : Prop := ∀ (l f : ℕ) (κ F : Type) [Field κ] [Field F] [Algebra κ F] (s : ConstantPreservingAut₃ κ F) (φ : AddMonoid.End (Pic κ F)), IsConstantFieldExtension₄ l κ F κ F → 0 < f →
  IsFrobeniusWithFiniteOrbits (F := F) (l ^ f) s → (∀ x ∈ P0 κ F, φ x ∈ P0 κ F ∧ φ (Pic.push s x) = Pic.push s (φ x) ∧ ∀ N : ℕ, ¬ l ∣ N → N • x = 0 → φ x = 0) →
  ∃ Q, {Q' | φ (df Q' Q) = 0}.Infinite
def Z2 : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L], IsConstantFieldExtension₄ l κ F K L → ∀ (L' : Type) [Field L'] [Algebra κ L'] (ι : L' →ₐ[κ] K) (n : ℕ) (e : Fin n → F →ₐ[κ] L') (c : Fin n → ℤ) (W : Fin n → HPlace κ F)
    (Q W' : Fin n → HPlace K L), IsFunField κ L' → (∀ i, (∀ z, Val (Q i) (algebraMap F L z) (ι (e i z))) ∧ (W' i).1.comap (algebraMap F L) = (W i).1) →
  {U : HPlace κ L' | ∃ R : Fin n → HPlace κ F, (∀ i, U.1.comap (e i).toRingHom = (R i).1) ∧ ∑ i, c i • df (R i) (W i) = 0}.Infinite → ∑ i, c i • df (Q i) (W' i) = 0
def B3 : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L], IsConstantFieldExtension₄ l κ F K L → ∀ (a : κ) ε (f n N : ℕ) (u u' : Fin n → _) (s : ConstantPreservingAut₃ K L), IsSupersingularParameter l ε a → 0 < f → IsDualBasisOfMaps (algebraMap κ K a) (Set.range (algebraMap κ K)) (Set.range (algebraMap F L)) u u' N →
  IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * f)) s → (∀ i, HasCoordsIn₂ {z | s.σ z = z} (u i) ∧ HasCoordsIn₂ {z | s.σ z = z} (u' i)) → ∃ c : Polynomial ℤ, c.eval (((ε : ℤ) * l) ^ f) ≠ 0 ∧
    ∀ x ∈ P0 K L, Polynomial.aeval ((Pic.push s).toIntLinearMap : Module.End ℤ _) c (N • x - ∑ i, pl _ (u i) (pu _ (u' i) x)) = 0
end PadicSections.G.LocalCurveModels
