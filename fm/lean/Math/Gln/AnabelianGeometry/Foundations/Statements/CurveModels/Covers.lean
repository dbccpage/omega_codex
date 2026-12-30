import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
structure Sv (r : ℕ) where
  D : PolarGapData r (IntegerSubring₃ k)
  K : Type
  nk : NormedCommRing K
  C : PolarGapLaurentChart D ℂ_[l] K
  md : Module ℚ_[l] (C.toCe.Z l)
  V : Cv P C
attribute [instance] Sv.nk Sv.md
variable {P} {r : ℕ}
abbrev Sv.Z (S : Sv P r) := S.C.toCe.Z l
abbrev Sv.at (S : Sv P r) (z : S.Z) (n : ℕ) := S.C.toCe.at z n
def NearOriginSubgroup {S : Type} [NormedField S] (a : S) (δ : ℝ) : AddSubgroup (Pt a) := AddSubgroup.closure {p | ∀ x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ ∧ ‖x‖ ≤ δ * ‖y‖}
def ReadsClassesAsPointsNearZero {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K) (a : S) (γ : C.toCe.Q → Pt a) : Prop :=
  Set.InjOn γ (C.toCe.G 1) ∧ (∀ g ∈ C.toCe.G 1, ∀ g' ∈ C.toCe.G 1, γ (g + g') = γ g + γ g') ∧ (∀ δ ≥ (0 : ℝ), γ '' C.toCe.G δ = NearOriginSubgroup a δ) ∧
  ∀ z ≠ 0, ‖z‖ < 1 → ∃ x y, HasAffineCoordinates₂ (γ (C.toCe.cl (C.pt 0 z))) x y ∧ x = -z * y
def IsWeierstrassGapData {O : Type} [NormedCommRing O] (D : PolarGapData 0 O) (a : O) : Prop := D.Γ = {(0, 0)} ∧ (∀ p i, D.a p 0 i ∈ Subring.closure {a}) ∧
  ∃ x : ℤ → O, (∀ i, ‖x i‖ ≤ 1) ∧ x (-2) = 1 ∧ (∀ i < -2, x i = 0) ∧ ∀ (S K : Type) [NormedCommRing S] [NormedCommRing K] (C : PolarGapLaurentChart D S K) (X Y : K),
    (∀ i, C.co X 0 i = C.ι (x i) ∧ C.co Y 0 i = -C.ι (x (i + 1))) → X ∈ C.A ∧ Y ∈ C.A ∧ Y ^ 2 = X * (X - 1) * (X - C.c (C.ι a))
variable {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
variable (P) in
structure El (a : κ) (ε : ℤˣ) extends Sv P 0 where
  la : IntegerSubring₃ k
  γ : C.toCe.Q → Pt la.1
  ok : l ≠ 2 ∧ IsSupersingularParameter l ε a ∧ la ^ l ^ 2 = la ∧ (∀ c : ℂ_[l], c ^ l ^ 2 = c → c ∈ k.1) ∧ (∃ c : b.O, b.j c = la ∧ b.r c = a) ∧ IsWeierstrassGapData D la ∧ ReadsClassesAsPointsNearZero C la.1 γ
structure NormedTilt (ρ : ℝ) (B : Type) [NormedField B] [Algebra κ B] (sh : B → ℂ_[l]) (fl : ℂ_[l] → B) : Prop where
  ul : IsCompleteUltrametricRing B ∧ IsAlgClosed B ∧ IsApproximateHom sh ρ ∧ IsApproximateHom fl ρ ∧ ∀ c : b.O, ‖sh (algebraMap κ B (b.r c)) - b.j c‖ < 1 ∧
    ∀ n : ℕ, c ^ (n + 2) = c → ¬ l ∣ n + 1 → sh (algebraMap κ B (b.r c)) = b.j c
  iv : (∀ x, ‖sh x‖ = ‖x‖ ∧ (‖x‖ ≤ 1 → ‖fl (sh x) - x‖ ≤ ρ)) ∧ ∀ z, sh (fl z) = z
variable {b} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) {a : κ} {ε : ℤˣ} (E : El P b a ε)
abbrev CoverHom (S : Sv P r) := S.Z →ₗ[ℚ_[l]] E.toSv.Z
def LiftsPointOnDiscs (i : Fin M.n) (u : PtL a (M.Fb i)) (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (δ : ℝ) : Prop := ρ ≤ δ ∧ δ < 1 ∧ ∃ x ∈ M.V i, ∃ y ∈ M.V i,
  HasAffineCoordinates₂ u (M.red i x) (M.red i y) ∧ ∀ j, ((X.w j).1 ≠ i → p j = 0) ∧ ((X.w j).1 = i → (∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) ∧
    ∀ z, ‖z‖ < 1 → ∃ x' y', HasAffineCoordinates₂ (p j z) x' y' ∧ ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ ∧ ‖y' - S.C.ev (X.ex y) j z‖ ≤ δ)
def Sv.dv (S : Sv P r) (s : Fin (r + 1) × ℂ_[l] →₀ ℤ) : S.C.toCe.Q := s.sum fun q m => m • S.C.toCe.cl (S.C.pt q.1 q.2)
def IsReadOnPointsBy (S : Sv P r) (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (J : CoverHom E S) : Prop := ∃ δ < (1 : ℝ), ∀ z n s, (∀ q ∈ s.support, ‖q.2‖ < 1) →
  S.at z n - S.dv s ∈ S.C.toCe.G ρ → E.γ (E.toSv.at (J z) n) - (s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) ∈ NearOriginSubgroup E.la.1 δ
def IsInducedByPoint (i : Fin M.n) (u : PtL a (M.Fb i)) (J : CoverHom E S) : Prop := ∀ c p δ, LiftsPointOnDiscs X E i (u + ct a c) p δ → IsReadOnPointsBy E S p J
def InducedHomLattice : AddSubgroup (CoverHom E S) := AddSubgroup.closure {J | ∃ i u, IsInducedByPoint X E i u J}
def ModelInDiscsAtInfinity.PicardSequenceMapsTo (y : ℕ → Pic Ω F) (z : S.Z) : Prop := ∀ n, ∃ h, S.at z n = X.io ⟨y n, h⟩
def IsModelMapWithOrders (S : Sv P r) (x y : S.K) (e : Fin (r + 1) → ℕ) : Prop := x ∈ S.C.A ∧ y ∈ S.C.A ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ y ^ 2 = x * (x - 1) * (x - S.C.c E.la.1) ∧
  ∀ j, (∀ n, S.C.co x j n ∈ k.1 ∧ S.C.co y j n ∈ k.1 ∧ (n < -(2 * e j : ℤ) → ‖S.C.co x j n‖ < 1) ∧ (n < -(3 * e j : ℤ) → ‖S.C.co y j n‖ < 1)) ∧
    (0 < e j → ‖S.C.co x j (-(2 * e j : ℤ))‖ = 1)
def IsAwayFromConstantTerms (S : Sv P r) (x : S.K) (e : Fin (r + 1) → ℕ) (x₀ : ℂ_[l]) : Prop := ‖x₀‖ ≤ 1 ∧ ∀ j, e j = 0 → ‖x₀ - S.C.co x j 0‖ = 1
def ep (S : Sv P r) (x y : S.K) (x₀ y₀ x₁ y₁ : ℂ_[l]) : S.K := 1 - S.C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + S.C.c y₀) * Ring.inverse (x - S.C.c x₀)
def Up (S : Sv P r) (x y : S.K) (e : Fin (r + 1) → ℕ) (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z) : Prop := ∀ δ < (1 : ℝ), ∃ δ' < (1 : ℝ), ∃ φ : Pt E.la.1 → S.C.toCe.Q,
  (∀ p ∈ NearOriginSubgroup E.la.1 1, φ p ∈ S.C.toCe.G 1 ∧ (p ∈ NearOriginSubgroup E.la.1 δ → φ p ∈ S.C.toCe.G δ') ∧ ∀ p' ∈ NearOriginSubgroup E.la.1 1, φ (p + p') - φ p - φ p' ∈ S.C.toCe.G δ') ∧
  (∀ z n, S.at (J' z) n - φ (E.γ (E.toSv.at z n)) ∈ S.C.toCe.G δ') ∧ ∀ p₀ p₁ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → IsAwayFromConstantTerms S x e x₀ → ‖y₀‖ = 1 →
    ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → φ (p₁ - p₀) + S.C.toCe.cl (ep S x y x₀ y₀ x₁ y₁) ∈ S.C.toCe.G δ'
def IsRationalDualBasisFamily (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) {n : Fin M.n → ℕ} (u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)) (N : ℕ) : Prop := ∀ i,
  IsDualBasisOfMaps a Set.univ Set.univ (u i) (u' i) N ∧ ∀ s, ∃ x : Fin 4 → F, x 0 ∈ IntegralOverChart b M.t ∧ x 1 ∈ IntegralOverChart b M.t ∧ (∀ σ, IsIsometryFixingField k σ → ∀ q, (τ σ).σ (x q) = x q) ∧
    HasAffineCoordinates₂ (u i s) (M.red i (x 0)) (M.red i (x 1)) ∧ HasAffineCoordinates₂ (u' i s) (M.red i (x 2)) (M.red i (x 3)) ∧ ∀ i' ≠ i, M.red i' (x 0) = 0 ∧ M.red i' (x 1) = 0
def IsInSaturation {H : Type} [AddCommGroup H] (L : AddSubgroup H) (x : H) : Prop := ∃ N : ℤ, N ≠ 0 ∧ N • x ∈ L
def tc {K : Type} [Field K] {a : K} (p : Pt a) : K := if h : ∃ q : K × K, HasAffineCoordinates₂ p q.1 q.2 then -h.choose.1 / h.choose.2 else 0
variable (B : Type) [NormedField B] [Algebra κ B]
structure TiltedEllipticCover where
  sh : B → ℂ_[l]
  fl : ℂ_[l] → B
  β : E.toSv.Z →+ ℕ → Pt (algebraMap κ B a)
  I' : Fin 2 → AddMonoid.End (Pt (algebraMap κ B a))
  I : Fin 2 → Module.End ℚ_[l] E.toSv.Z
  tt : NormedTilt b ρ B sh fl ∧ IsQuaternionPair _ (Set.range (algebraMap κ B)) (I' 0) (I' 1) ∧ ∀ s z n, β (I s z) n = I' s (β z n)
  be : Function.Injective β ∧ (∀ y, y ∈ β.range ↔ y ∈ CompatibleDivisionSequences l _ ∧ ∀ n, y n ∈ NearOriginSubgroup _ 1) ∧
    ∀ z n w, ‖w‖ < 1 → E.toSv.at z n = E.C.toCe.cl (E.C.pt 0 w) → ‖tc (β z n) - fl w‖ ≤ ρ
variable {E B} (Y : TiltedEllipticCover E B)
structure TiltedModelCover where
  L : Fin M.n → Type
  fi : ∀ i, Field (L i)
  a1 : ∀ i, Algebra B (L i)
  a2 : ∀ i, Algebra (M.Fb i) (L i)
  K : Type
  nk : NormedCommRing K
  C : PolarGapLaurentChart S.D B K
  ψ : S.Z →+ C.toCe.Z l
  Q : ∀ j, B → HPlace B (L (X.w j).1)
  m : C.toCe.G 1 →+ ∀ i, Pic B (L i)
  rd : ℂ_[l] → B
  xt : (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) ∧ (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) ∧ (∀ c, C.ι c = rd c.1) ∧ S.C.LiftsCoefficientMap C Y.fl ρ ψ ∧ Function.Bijective ψ
  pt : ∀ j z, ‖z‖ < 1 → (∀ h, m ⟨C.toCe.cl (C.pt j z), h⟩ = Pi.single (X.w j).1 (df (Q j z) (Q j 0))) ∧ ∀ x ∈ M.V (X.w j).1,
    (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) → Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)
attribute [instance] TiltedModelCover.fi TiltedModelCover.a1 TiltedModelCover.a2 TiltedModelCover.nk
variable {X Y} (U : TiltedModelCover X Y)
def TiltedModelCover.mu (z : S.Z) (n : ℕ) : ∀ i, Pic B (U.L i) := U.m ((U.ψ z).1 n)
def TiltedModelCover.up (i : Fin M.n) (u : PtL a (M.Fb i)) : PtL (algebraMap κ B a) (U.L i) := im _ (fun x x' => algebraMap _ (U.L i) x = x') u
def IsInverseFrobeniusPowerLift (k : FinitePadicSubfield l) (σ : Au l) (m : ℕ) : Prop := Iso σ ∧ (∀ c, σ c ∈ k.1 ↔ c ∈ k.1) ∧ ∀ c, ‖c‖ ≤ 1 → ‖σ c ^ l ^ m - c‖ < 1
def IsNearValues (b : ConstantFieldWithResidueMap l Ω κ) {la : ℂ_[l]} (Q : HPlace Ω F) (x y : F) (δ : ℝ) (p : Pt la) : Prop :=
  ∃ c c' : b.O, ∃ x' y', Val Q x c.1 ∧ Val Q y c'.1 ∧ HasAffineCoordinates₂ p x' y' ∧ ‖x' - b.j c‖ ≤ δ ∧ ‖y' - b.j c'‖ ≤ δ
def GaussModel.LiftsAffineCoordinates (M : GaussModel b F) (a : κ) (i : Fin M.n) (u : PtL a (M.Fb i)) (x y : F) : Prop := x ∈ M.V i ∧ y ∈ M.V i ∧ HasAffineCoordinates₂ u (M.red i x) (M.red i y)
def PreservesLinearIndependence (l : ℕ) [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] (L : AddSubgroup H) : Prop :=
  ∀ (n : ℕ) (x : Fin n → H), (∀ i, x i ∈ L) → LinearIndependent ℤ x → LinearIndependent ℚ_[l] x
end D
def G0 : Prop := ∀ (O : Type) [NormedCommRing O] (a : O), IsUltrametricDist O → ‖(1 : O)‖ ≤ 1 → ‖a‖ ≤ 1 → ∃ D : PolarGapData 0 O, IsWeierstrassGapData D a
def G1 : Prop := ∀ (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData 0 O) (C : PolarGapLaurentChart D S K) (a : O), IsWeierstrassGapData D a → IsAlgClosed S →
  ‖(2 : S)‖ = 1 → ‖C.ι a‖ = 1 → ‖C.ι a - 1‖ = 1 → (∃ γ, ReadsClassesAsPointsNearZero C (C.ι a) γ) ∧ ∀ δ < (1 : ℝ), ∀ (p p' : Pt (C.ι a)) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
    (p - p' ∈ NearOriginSubgroup (C.ι a) δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ)
def G2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ), ∃ (B : Type) (_ : NormedField B) (_ : Algebra κ B) (sh : _) (fl : _),
  ∀ ρ ≥ (l : ℝ)⁻¹, NormedTilt b ρ B sh fl
def G3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) a ε, l ≠ 2 → IsSupersingularParameter l ε a → ∃ k₀ : FinitePadicSubfield l,
  ∀ (k : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R), (k₀.1 ≤ k.1 → Nonempty (El P b a ε)) ∧
    ∀ E : El P b a ε, ∃ (B : Type) (_ : NormedField B) (_ : Algebra κ B), Nonempty (TiltedEllipticCover E B)
def G4 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B), E.C.LiftsCoefficientMap E.C (· ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id E.toSv.Z) ∧ LinearIndependent ℚ_[l] ![1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1] ∧
  (∀ c : Fin 4 → ℤ, c ≠ 0 → IsUnit (c 0 • 1 + c 1 • Y.I 0 + c 2 • Y.I 1 + c 3 • (Y.I 0 * Y.I 1))) ∧ (∀ σ s, IsIsometryFixingField k σ → Commute (E.V.g σ) (Y.I s)) ∧ ∀ σ m, IsInverseFrobeniusPowerLift k σ m →
    ∃ g : (Module.End ℚ_[l] E.toSv.Z)ˣ, E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ g.1.toAddMonoidHom ∧ ∀ s, Commute g.1 (Y.I s)
def Y0 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), Nonempty (TiltedModelCover X Y)
def Y1 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) → ∃ s : ∀ i, ConstantPreservingAut₃ B (U.L i),
  (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x))) ∧
  ∀ z, (∀ n i, U.mu z n i ∈ P0 B (U.L i) ∧ U.mu (S.V.π z) n i = Pic.push (s i) (U.mu z n i)) ∧ (U.mu z = 0 → S.V.π z = l ^ (2 * f) • z)
def U0 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u, (∃ c p δ, LiftsPointOnDiscs X E i (u + ct a c) p δ) ∧ (∃! J, IsInducedByPoint X E i u J) ∧
  ∀ J, IsInducedByPoint X E i u J → S.C.toCe.IsRadiusContinuous E.C.toCe J.toAddMonoidHom ∧ ∀ z n, Y.β (J z) n = pu _ (U.up i u) (U.mu z n i)
def U2 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∃ x' y' e J', ‖x' - X.ex x‖ ≤ ρ ∧ ‖y' - X.ex y‖ ≤ ρ ∧ IsModelMapWithOrders E S x' y' e ∧ Up E S x' y' e J' ∧
    ∀ z, S.V.π (J' z) = J' (E.V.π z) ∧ ∀ n, U.mu (J' z) n = Pi.single i (pl _ (U.up i u) (Y.β z n))
def X2 : Prop := ∀ (l : ℕ) (κ F K L : Type) [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] (a : κ) ε (n N : ℕ)
    (u u' : Fin n → PtL a F) (φ : PtL a F → PtL (algebraMap κ K a) L), IsConstantFieldExtension₄ l κ F K L → IsSupersingularParameter l ε a → (∀ v, φ v = im _ (fun x x' => algebraMap F L x = x') v) →
  IsDualBasisOfMaps a Set.univ Set.univ u u' N → IsDualBasisOfMaps _ (Set.range (algebraMap κ K)) (Set.range (algebraMap F L)) (φ ∘ u) (φ ∘ u') N
def U3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ (a : κ) ε (T : Set M.SpecialFibrePlace), Ac b.j k τ → IsSupersingularParameter l ε a → T.Finite → ∃ T' : Set M.SpecialFibrePlace, T'.Finite ∧ Disjoint T T' ∧
  ∀ t h, (∀ w ∈ T', M.red w.1 t ∉ w.2.1) → ∃ (n : Fin M.n → ℕ) (u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)) (N : ℕ) (k₀ : FinitePadicSubfield l),
    ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → IsRationalDualBasisFamily {M with t := t, ff := h} k' τ a u u' N
def U4 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C)
    (n : Fin M.n → ℕ) (u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)) (N : ℕ), IsRationalDualBasisFamily M k τ a u u' N → ∃ (x y : (Σ i, Fin (n i)) → S.K)
    (e : (Σ i, Fin (n i)) → Fin (r + 1) → ℕ) (J : (Σ i, Fin (n i)) → CoverHom E S) (J' : (Σ i, Fin (n i)) → E.toSv.Z →ₗ[ℚ_[l]] S.Z),
  (∀ s, IsModelMapWithOrders E S (x s) (y s) (e s) ∧ Up E S (x s) (y s) (e s) (J' s) ∧ IsInducedByPoint X E s.1 (u' s.1 s.2) (J s) ∧ (∀ s', J s ∘ₗ J' s' = if s = s' then N • LinearMap.id else 0) ∧
    ∀ j, e s j = 0 → ∃ c : b.O, ‖S.C.co (x s) j 0 - b.j c‖ < 1 ∧ (b.r c = 0 ∨ ∃ W y', M.red s.1 M.t ∉ W.1 ∧ HasAffineCoordinates₂ (vp a (u s.1 s.2) W) (b.r c) y')) ∧
  (∀ z, S.V.π z = ((ε : ℤ) * l) ^ f • z → N • z = ∑ s, J' s (J s z)) ∧ PreservesLinearIndependence l (InducedHomLattice X E) ∧ ∀ j ∈ InducedHomLattice X E, N • j = ∑ s, j ∘ₗ J' s ∘ₗ J s ∧ (∀ q, Y.I q ∘ₗ j ∈ InducedHomLattice X E) ∧
    (∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j) ∧ ∀ s, IsInSaturation (AddSubgroup.closure {1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1}) (j ∘ₗ J' s)
def K1 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), M.ActsWithinComponentClasses k τ → (∀ σ y z, IsIsometryFixingField k σ → X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push (τ σ) ∘ y) (S.V.g σ z)) ∧ (∀ y ∈ CompatibleDivisionSequences l _, (∀ n, y n ∈ M.SameDiscClasses) → ∃! z, X.PicardSequenceMapsTo y z) ∧
  ∀ j : CoverHom E S, S.C.toCe.IsRadiusContinuous E.C.toCe j.toAddMonoidHom → (∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j) → (∀ z, S.at z 0 = 0 → j z = 0) → j = 0
def U5 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) g σ (m : ℕ) (gE : Module.End ℚ_[l] E.toSv.Z), OnK s g → (∀ c, b.j (g c) = σ (b.j c)) → IsInverseFrobeniusPowerLift k σ m → s.σ M.t = M.t →
  E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ gE.toAddMonoidHom → ∃ s' : Module.End ℚ_[l] S.Z, (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) ∧
    S.C.toCe.IsRadiusContinuous S.C.toCe s'.toAddMonoidHom ∧ ∀ i u j, IsInducedByPoint X E i u j → ∃ i' u' j', IsInducedByPoint X E i' u' j' ∧ gE ∘ₗ j' = ((ε : ℤ) * l) ^ m • (j ∘ₗ s') ∧
      ∀ x ∈ M.V i, ∀ y ∈ M.V i, HasAffineCoordinates₂ u (M.red i x) (M.red i y) → HasAffineCoordinates₂ u' (M.red i' (s.σ.symm x) ^ l ^ m) (M.red i' (s.σ.symm y) ^ l ^ m) ∧ s.σ.symm x ∈ M.V i'
def SumsOfMapsOnDiscsStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (c : b.O) (n : ℕ) i (u : Fin n → PtL (b.r c) (M.Fb i)) (x y : Fin n → F) x' y', IsLegendreParameter (b.r c) → (∀ s, M.LiftsAffineCoordinates _ i (u s) (x s) (y s)) →
  M.LiftsAffineCoordinates _ i (∑ s, u s) x' y' → ∃ δ < (1 : ℝ), ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ →
    ∃ p : Fin n → Pt (b.j c), (∀ s, IsNearValues b Q (x s) (y s) δ (p s)) ∧ IsNearValues b Q x' y' δ (∑ s, p s)
def TraceAlongCurveMapStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (q : F →ₐ[Ω] F') (c : b.O) (ε : ℤˣ) (i : Fin M.n) (u' : ∀ i', PtL (b.r c) (M'.Fb i')) (x' y' : Fin M'.n → F'), IsSupersingularParameter l ε (b.r c) → M'.t = q M.t →
  (∀ i', M'.LiftsAffineCoordinates (b.r c) i' (u' i') (x' i') (y' i')) → ∃ (u : PtL (b.r c) (M.Fb i)) (x y : F) (m : ℕ) (p₀ : Pt (b.j c)), ∃ δ < (1 : ℝ), M.LiftsAffineCoordinates (b.r c) i u x y ∧ ∀ᶠ W in cofinite,
    ∀ Q E, M.PlaceReducesTo₂ Q ⟨i, W⟩ → ZarhinThetaJacobians.IsDivisorPullback₂ q (Finsupp.single Q 1) E → ∃ p : HPlace Ω F' → Pt (b.j c),
      (∀ Q' ∈ E.support, ∀ w, M'.PlaceReducesTo₂ Q' w → IsNearValues b Q' (x' w.1) (y' w.1) δ (p Q')) ∧ IsNearValues b Q x y δ (l ^ m • (E.sum fun Q' n => n • p Q') + p₀)
def GoodChartStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) ε (t₀ : F) a', Ac b.j k τ → IsSupersingularParameter l ε a → Transcendental Ω t₀ → ArtinSchreierPicard.Cor a' →
  ∃ (M : GaussModel b F) (k₀ : FinitePadicSubfield l), M.t ∈ Subfield.closure (insert t₀ (algebraMap Ω F '' {c | b.j c ∈ k.1})) ∧ k.1 ≤ k₀.1 ∧
    ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E : El P b a ε), k₀.1 ≤ k'.1 → M.ActsWithinComponentClasses k' τ ∧ (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k' τ a u u' N) ∧
      ∃ (r : ℕ) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), ∀ j ∈ InducedHomLattice X E, ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • j z'
def ChartEnlargementStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (f' r' : ℕ) (k' : FinitePadicSubfield l) (ρ' : ℝ) (R' : Type) [NormedCommRing R'] (P' : HeightTwoPeriodRing k' ρ' f' R') (E' : El P' b a ε)
    (M M' : GaussModel b F) τ (S : Sv P r) (S' : Sv P' r') (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ S'.C),
  (∀ s, ∃ s', M.V (X.w s).1 = M'.V (X'.w s').1 ∧ ∀ Q, M.PlaceReducesTo₂ Q (X.w s) ↔ M'.PlaceReducesTo₂ Q (X'.w s')) → M.SameDiscClasses ≤ M'.SameDiscClasses ∧ ∃ η : E.toSv.Z ≃ₗ[ℚ_[l]] E'.toSv.Z,
    (∀ z n, tc (E'.γ (E'.toSv.at (η z) n)) = tc (E.γ (E.toSv.at z n))) ∧ ∀ i i' u u' x y j j', M.V i = M'.V i' → M.LiftsAffineCoordinates a i u x y → M'.LiftsAffineCoordinates a i' u' x y →
      IsInducedByPoint X E i u j → IsInducedByPoint X' E' i' u' j' → ∀ v z z', X.PicardSequenceMapsTo v z → X'.PicardSequenceMapsTo v z' → η (j z) = j' z'
def D3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ), ¬ l ∣ p → ∀ x ∈ M.SameDiscClasses, ∃! y, y ∈ M.SameDiscClasses ∧ p • y = x
def AuxiliaryPrimeStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ (a : κ) ε (p : ℕ) (J : Finset F) (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i)), M.IsRationalAction k τ → IsSupersingularParameter l ε a → p.Prime → p ≠ l →
  (∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W')) →
  ∃ c : ℕ, ∀ (x : M.SameComponentClasses) (n : ℕ), p ^ n • x = 0 → (∀ i (u : PtL a (M.Fb i)), pu a u (φ x i) = 0) → p ^ c • x.1 ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J
def CoverLatticeStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (γ : Au l) (ζ : ConstantPreservingAut₃ Ω F) (e : Polynomial ℤ) (p : ℕ) (J : Finset F) (gE : (Module.End ℚ_[l] E.toSv.Z)ˣ) (s z : Module.End ℚ_[l] S.Z) n u u' N,
  Ac b.j k₀ τ → k₀.1 ≤ k.1 → IsInertiaElement₄ k₀ γ → IsInverseFrobeniusPowerLift k γ 0 → M.ActsWithinComponentClasses k τ → IsRationalDualBasisFamily (n := n) M k τ a u u' N → OnK ζ 1 → ζ.σ M.t = M.t → (τ γ).σ M.t = M.t → p.Prime → p ≠ l →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ) → E.C.LiftsCoefficientMap E.C γ ρ gE.1.toAddMonoidHom →
  (∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push (τ γ) ∘ y) (s x) ∧ X.PicardSequenceMapsTo (Pic.push ζ ∘ y) (z x)) →
  (∀ j ∈ InducedHomLattice X E, ∀ x, S.at x 0 = 0 → ∀ w : Module.End ℚ_[l] S.Z, w = Polynomial.aeval z e →
    j (w (s (s x))) - 2 • gE.1 (j (w (s x))) + gE.1 (gE.1 (j (w x))) = 0) →
  ∃ c : ℕ, ∀ x (m : ℕ), p ^ m • x = 0 → p ^ c • Polynomial.aeval ((Pic.push ζ).toIntLinearMap : Module.End ℤ _) e
    (((((Pic.push (τ γ)).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x) ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J
def BU : Prop := ∀ (F L : Type) [Field F] [CharZero F] [AddCommGroup L] [Module F L] [FiniteDimensional F L] (T : Fin 4 → (Module.End F L)ˣ) (m n : F),
  Module.finrank F L ≤ 4 → T 0 * T 1 = -(T 1 * T 0) → (T 0 ^ 2).1 = m • 1 → (T 1 ^ 2).1 = n • 1 → (∀ i < 2, ∀ j ≥ 2, Commute (T i) (T j)) →
  ((T 2 * T 3 * (T 2)⁻¹ * (T 3)⁻¹).1 - 1) ^ 2 ≠ 0 → Module.finrank F L = 4 ∧ Algebra.adjoin F (Set.range fun i => (T i).1) = ⊤
def DimensionCount₃ : Prop := ∀ (l d : ℕ) [Fact l.Prime] (E V W : Type) [AddCommGroup E] [AddCommGroup V] [AddCommGroup W] [Module ℚ_[l] E] [Module ℚ_[l] V] [Module ℚ_[l] W]
    (p : Polynomial ℤ) (a : Module.End ℚ_[l] V) (a' : Module.End ℚ_[l] W) (g : Fin 4 → (Module.End ℚ_[l] E)ˣ) (s : Fin 4 → (Module.End ℚ_[l] V)ˣ) (s' : Fin 4 → Module.End ℚ_[l] W)
    (L : AddSubgroup (V →ₗ[ℚ_[l]] E)) (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (m n : ℤ), Irreducible (p.map (Int.castRingHom ℚ_[l])) → Polynomial.aeval a p = 0 →
  (∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 a ∧ (j ∈ L → IsInSaturation L ((T i).1 j) ∧ IsInSaturation L (j ∘ₗ a))) → PreservesLinearIndependence l L →
  Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) ≤ 4 * p.natDegree → T 0 * T 1 = -(T 1 * T 0) → (T 0 ^ 2).1 = m → (T 1 ^ 2).1 = n →
  (∀ i < 2, ∀ j ≥ 2, Commute (T i) (T j)) → (∃ j ∈ L, (((T 2 * T 3 * (T 2)⁻¹ * (T 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E)) j ≠ 0) →
  Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) = 4 * p.natDegree ∧
  (∀ N ≤ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E)), (∀ j ∈ N, j ∘ₗ a ∈ N ∧ ∀ i, (T i).1 j ∈ N) → N = ⊥ ∨ N = Submodule.span ℚ_[l] (L : Set _)) ∧
  (∀ η : Module.End ℚ_[l] V, Commute η a → (∀ i, Commute η (s i).1) → (∀ j ∈ L, j ∘ₗ η ∈ Submodule.span ℚ_[l] (L : Set _)) →
    ∃ c : Polynomial ℚ_[l], ∀ j ∈ L, j ∘ₗ η = j ∘ₗ Polynomial.aeval a c) ∧
  ∀ (L' : AddSubgroup (W →ₗ[ℚ_[l]] E)) (φ : Fin d → V →ₗ[ℚ_[l]] W), PreservesLinearIndependence l L' → L' ≠ ⊥ → ⨆ i, LinearMap.range (φ i) = ⊤ →
    (∀ j ∈ L', IsInSaturation L' (j ∘ₗ a') ∧ ∀ i, IsInSaturation L' ((g i).1 ∘ₗ j ∘ₗ s' i)) →
    (∀ q, φ q ∘ₗ a = a' ∘ₗ φ q ∧ (∀ i, φ q ∘ₗ (s i).1 = s' i ∘ₗ φ q) ∧ ∀ j ∈ L', j ∘ₗ φ q ∈ Submodule.span ℚ_[l] (L : Set _)) →
    ∃ c : Fin d → Polynomial ℚ_[l], ∑ q, φ q ∘ₗ Polynomial.aeval a (c q) ≠ 0 ∧ ∀ j ∈ L', IsInSaturation L (j ∘ₗ ∑ q, φ q ∘ₗ Polynomial.aeval a (c q))
def IrreducibleMatrixSetStatement : Prop := ∀ (F : Type) [Field F] [CharZero F] (G : Set (Matrix (Fin 2) (Fin 2) F)), (∀ v ≠ 0, ∃ g ∈ G, ∀ c : F, g.mulVec v ≠ c • v) →
  (∀ η, (∀ g ∈ G, Commute η g) → ∃ c : F, η = c • 1) → Algebra.adjoin F G = ⊤
end PadicSections.G.LocalCurveModels
