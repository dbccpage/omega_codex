import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r) (S' : Sv P r')
def Sv.CoverSeriesCondition (x : S.K) : Prop := ‖x‖ ≤ 1 ∧ ∀ j n, S.C.co x j n ∈ k.1
def Un {K : Type} [NormedCommRing K] (T : Subring K) (x : K) : Prop := ∃ y ∈ T, x * y = 1 ∧ ‖y‖ ≤ 1
structure Tm where
  x : S'.K
  y : S'.K
  e : Fin (r' + 1) → ℕ
  p : Fin 3 → S.K × S.K
  m : S.K
  sh : IsModelMapWithOrders E S' x y e ∧ (p 0).1 ∈ S.C.A ∧ (p 0).2 ∈ S.C.A ∧ (p 1).1 ∈ S.C.B ∧ Un S.C.B (p 1).2 ∧ (p 1).2 ∈ S.C.B ∧ (p 2).1 ∈ S.C.c.range ∧ (p 2).2 ∈ S.C.c.range
  on : ∀ i, S.CoverSeriesCondition (p i).1 ∧ S.CoverSeriesCondition (p i).2 ∧ (p i).2 ^ 2 = (p i).1 * ((p i).1 - 1) * ((p i).1 - S.C.c E.la.1) ∧ Un ⊤ (p i).2 ∧
    ∀ j, e j = 0 → Un (if i = 0 then S.C.A else S.C.B) ((p i).1 - S.C.c (S'.C.co x j 0))
  ch : Un ⊤ ((p 1).1 - (p 2).1) ∧ m * ((p 1).1 - (p 2).1) = (p 1).2 - (p 2).2 ∧ ‖m ^ 2 + 1 + S.C.c E.la.1 - (p 1).1 - (p 2).1 - (p 0).1‖ ≤ ρ ∧
    ‖m * ((p 0).1 - (p 2).1) + (p 2).2 + (p 0).2‖ ≤ ρ
structure DoubleSeries where
  K : Type
  nk : NormedCommRing K
  C : PolarGapLaurentChart S'.D S.K K
  ψ : S'.K →+* K
  ok : C.ι = S.C.c.comp (IntegerSubring₃ k).subtype ∧ S'.C.Up C.toLr S.C.c ψ
attribute [instance] DoubleSeries.nk
variable {E S S'} (T : Tm E S S') (W : DoubleSeries S S')
def Tm.g (i : Fin 3) : W.K := (W.ψ T.y + W.C.c (T.p i).2) * Ring.inverse (W.ψ T.x - W.C.c (T.p i).1)
def Tm.ep (j : Fin (r + 1)) (z : ℂ_[l]) : S'.C.toCe.Q :=
  S'.C.toCe.cl (PadicSections.G.LocalCurveModels.ep S' T.x T.y (S.C.ev (T.p 1).1 j 0) (S.C.ev (T.p 1).2 j 0) (S.C.ev (T.p 1).1 j z) (S.C.ev (T.p 1).2 j z))
def Tm.ComparesIdealsNearOne (α w : W.K) : Prop := ‖w - 1‖ ≤ ρ ∧ (∀ j n, S.CoverSeriesCondition (W.C.co α j n) ∧ S.CoverSeriesCondition (W.C.co w j n)) ∧
  (∃ β ∈ W.C.B, Un W.C.B β ∧ ‖β‖ ≤ 1 ∧ α = W.C.of (fun j => Pi.single (T.e j : ℤ) 1) * β * w) ∧
  Submodule.span W.C.A {α, α * T.g W 0} = Submodule.span W.C.A {1, T.g W 1, T.g W 2, T.g W 1 * T.g W 2}
def DoubleSeries.la (w : W.K) (γ : PolarIndex r') : S.K := po (W.C.co (W.C.h (lo l w))) γ
variable (S) in
def CoverSeriesMapCondition (ω : S.Z → S.K) : Prop := ∀ z, S.at z 0 = 0 → ∀ (n : ℕ) u, ∀ x ∈ S.C.A, ∀ y ∈ S.C.B, U1 u → U1 x → U1 y → S.at z n = S.C.toCe.cl u → u ^ l ^ n = x * y →
  ‖S.C.de x * Ring.inverse x - ω z‖ ≤ ((l : ℝ) ^ n)⁻¹
def Tm.ComputesComposite (J : CoverHom E S) (J' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z) : Prop := Up E S' T.x T.y T.e J' ∧ ∃ p, IsReadOnPointsBy E S p J ∧
  ∀ j z, ‖z‖ < 1 → HasAffineCoordinates₂ (p j z) (S.C.ev (T.p 1).1 j z) (S.C.ev (T.p 1).2 j z)
variable {F F' : Type} [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
def IsCorrespondence₂ (φ : Pic Ω F →+ Pic Ω F') : Prop := ∃ (n : ℕ) (L : Fin n → Type) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra Ω (L i)), (∀ i, IsFunField Ω (L i)) ∧
  ∃ (p : ∀ i, F →ₐ[Ω] L i) (q : ∀ i, F' →ₐ[Ω] L i) (c : Fin n → ℤ), ∀ (D : HDiv Ω F) (D' : ∀ i, HDiv Ω (L i)) (D'' : Fin n → HDiv Ω F'),
    (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (p i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q i) (D' i) (D'' i)) → φ (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ i, c i • D'' i)
def IsBaseDivisor {n m : ℕ} (c : Fin n → Fin m → F) (g : Fin m → F') (Q : HPlace Ω F) (E : HDiv Ω F') : Prop := ∃ (v : Fin n → Fin m → Ω) (D : Fin n → HDiv Ω F'),
  (∀ i, (∀ q, Val Q (c i q) (v i q)) ∧ IsPrincipalDivisorOf (∑ q, v i q • g q) (D i)) ∧ ∀ V, IsLeast (Set.range fun i => D i V) (E V)
def GaussModel.IsModelMapAvoiding (M : GaussModel b F) (a : κ) (v : ∀ i, PtL a (M.Fb i)) (X : Set κ) : Prop := ∃ x ∈ IntegralOverChart b M.t, ∃ y ∈ IntegralOverChart b M.t,
  ∀ i, M.LiftsAffineCoordinates a i (v i) x y ∧ M.red i y ≠ 0 ∧ ∀ W, ∀ c ∈ X, M.red i M.t ∈ W.1 → ¬ Val W (M.red i x) c
end D
def O1 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r'), Nonempty (DoubleSeries S S') ∧ ∀ (T : Tm E S S') (W : DoubleSeries S S'), ∃ α w, T.ComparesIdealsNearOne W α w
def O2 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w (η : Fin 2 → PolarIndex r' → S.K), T.ComparesIdealsNearOne W α w →
  (∀ i γ, η i γ = -po (W.C.co (W.C.h (T.g W i.castSucc))) γ * S.C.de (T.p i.castSucc).1 * Ring.inverse (2 * (T.p i.castSucc).2)) →
  ∀ γ, η 0 γ = η 1 γ + S.C.de (W.la w γ) ∧ η 1 γ ∈ S.C.B ∧ (∀ x ∈ S.C.A, S.C.re (x * η 0 γ) = 0) ∧
    ∀ j z, ‖z‖ < 1 → po (S'.C.co (S'.V.L (T.ep j z))) γ = S.C.pi (η 1 γ) j z
def O3 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r'), ∃ ω, CoverSeriesMapCondition S ω ∧ ∀ z z', S.at z 0 = 0 → S.at z' 0 = 0 → ω (z + z') = ω z + ω z' ∧
  (∀ c : ℚ_[l], ‖c‖ ≤ 1 → ω (c • z) = S.C.c (algebraMap _ _ c) * ω z) ∧ ∀ x, S.C.re (x * ω z) = S.C.re (S.C.h x * ω z)
def O4 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w ω J J', T.ComparesIdealsNearOne W α w → CoverSeriesMapCondition S ω → T.ComputesComposite J J' → ∀ z γ, S.at z 0 = 0 →
  po (S'.C.co (S'.V.L (S'.at (J' (J z)) 0))) γ = S.C.re (W.la w γ * ω z)
def O5 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') α w J J', T.ComparesIdealsNearOne W α w → T.ComputesComposite J J' → ∃ (T' : Tm E S S') (α' w' : _), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (-J) J' ∧ ∀ γ, S.C.h (W.la w γ + W.la w' γ) = 0
def AutomorphismActsOnCover {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (ζ : S.K ≃+* S.K) (s : Module.End ℚ_[l] S.Z) : Prop :=
  S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom ∧ S.C.toCe.IsContractingMorphism S.C.toCe ζ.symm.toRingHom ∧ (∀ c, ζ (S.C.c c) = S.C.c c) ∧ (∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ x)) ∧
  ∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s z) n = S.C.toCe.cl (ζ u)
def O6 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F), OnK s 1 → s.σ M.t = M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → ∃ ζ s', AutomorphismActsOnCover S ζ s' ∧ (∀ x, X.ex (s.σ x) = ζ (X.ex x)) ∧
  (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) ∧ ∀ (T : Tm E S S') (W : DoubleSeries S S') α w J J', T.ComparesIdealsNearOne W α w → T.ComputesComposite J J' →
    ∃ (T' : Tm E S S') (α' w' : _), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (J ∘ₗ s') J' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ)
def M3x : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ m : ℕ, ∀ t, (∀ U, LiesOverGaussPoint₂ b t U ↔ ∃ i, M.V i = U) → ∀ g : ∀ i, M.Fb i,
  (∀ w : M.SpecialFibrePlace, M.red w.1 t ∈ w.2.1 → g w.1 ∈ w.2.1 ∧ (¬ M.Gd w → ∀ s, IsUnif w.2 s → w.2.1.valuation (g w.1) ≤ w.2.1.valuation s ^ m)) → ∃ x ∈ IntegralOverChart b t, ∀ i, M.red i x = g i
def U6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (a : κ) ε (v : ∀ i, PtL a (M.Fb i)) (X : Set κ) (T : Set M.SpecialFibrePlace), IsSupersingularParameter l ε a → X.Finite → T.Finite → ∃ N ≠ (0 : ℤ), ∃ (c : Pt a) (T' : Set M.SpecialFibrePlace),
  T'.Finite ∧ Disjoint T T' ∧ ∀ t h, (∀ w ∈ T', M.red w.1 t ∉ w.2.1) → GaussModel.IsModelMapAvoiding {M with t := t, ff := h} a (fun i => N • v i + ct a c) X
def U7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k₀ : FinitePadicSubfield l) τ (a : κ) ε v (Xs : Set κ), Ac b.j k₀ τ → Xs.Finite → M.IsModelMapAvoiding a v Xs → ∃ k₁ : FinitePadicSubfield l, ∀ (k : FinitePadicSubfield l) (ρ : ℝ) (f r r' : ℕ) (R : Type) [NormedCommRing R]
    (P : HeightTwoPeriodRing k ρ f R) (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (X : ModelInDiscsAtInfinity M τ S.C) x y e (J : Fin M.n → CoverHom E S) J', k₁.1 ≤ k.1 → IsModelMapWithOrders E S' x y e → Up E S' x y e J' →
  (∀ j, e j = 0 → ∃ c : b.O, ‖S'.C.co x j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xs) → (∀ i, IsInducedByPoint X E i (v i) (J i)) → ∃ T : Tm E S S', T.ComputesComposite (∑ i, J i) J'
def U8 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r'), ∃ x y, IsModelMapWithOrders E E.toSv x y 1 ∧ Up E E.toSv x y 1 LinearMap.id
def H1 : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) ζ s (V : Submodule ℚ_[l] S.Z) (g : ℕ) (w : Fin (2 * g) → V →+ R) (gV : Au l → V →ₗ[ℚ_[l]] V), M.ActsWithinComponentClasses k τ → AutomorphismActsOnCover S ζ s →
  (∀ z, S.at z 0 = 0 → s z - z ∈ V) → (∀ z ∈ V, S.V.L (S.at z 0) = 0) → FiniteDimensional ℚ_[l] V → Module.finrank ℚ_[l] V = 2 * g →
  (∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g) → (∀ i, P.IsPeriod₂ gV (w i)) → P.PeriodsIndependent w →
  ∀ x : Fin (g + 1) → S.K, ¬ LinearIndependent ℂ_[l] fun i => S.C.co (S.C.h (ζ (x i) - x i))
def Patching₃ : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∃ (m m' : ℕ) (c : Fin (m + 1) → Fin m' → F) (g : Fin m' → F') (N : ℤ), N ≠ 0 ∧
    ∃ Z : Set Ω, Z.Finite ∧ ∀ j, ∃ D : Ω → HDiv Ω F', ∀ z ∉ Z, ∀ z' ∉ Z, ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → IsBaseDivisor c g (X.Q j z) (D z) ∧
      ∃ h, X'.io ⟨QuotientAddGroup.mk (D z - D z'), h⟩ - N • ∑ i, ((T i).ep j (b.j z) - (T i).ep j (b.j z')) ∈ S'.C.toCe.G ρ
def CorrespondenceStatementB : Prop := ∀ (Ω F F' : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] (n m : ℕ) (c : Fin (n + 1) → Fin m → F)
    (g : Fin m → F'), IsFunField Ω F → IsFunField Ω F' → ∃ (φ : Pic Ω F →+ Pic Ω F') (x₀ : Pic Ω F'), IsCorrespondence₂ φ ∧ ∀ᶠ Q : HPlace Ω F in cofinite, ∀ E : HDiv Ω F', IsBaseDivisor c g Q E →
      QuotientAddGroup.mk E = φ (QuotientAddGroup.mk (Finsupp.single Q 1)) + x₀
def CorrespondenceStatementC : Prop := ∀ (Ω F F' : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] (φ : Pic Ω F →+ Pic Ω F'),
  IsFunField Ω F → IsFunField Ω F' → IsCorrespondence₂ φ → ∃ (J : Finset F) (J' : Finset F'), ∀ g s s', OnK s g → OnK s' g → Fx J s → Fx J' s' → ∀ x, φ (Pic.push s x) = Pic.push s' (φ x)
def TorsionMapIsCorrespondence : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z)
    (g n : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S) (J : Fin n → CoverHom E S) (J' : Fin n → E.toSv.Z →ₗ[ℚ_[l]] S'.Z), M.ActsWithinComponentClasses k τ → OnK s 1 → s.σ M.t = M.t →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) → V = Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z} →
  FiniteDimensional ℚ_[l] V → Module.finrank ℚ_[l] V = 2 * g → (∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g) →
  (∀ i, (∃ T : Tm E S E.toSv, T.ComputesComposite (j i) LinearMap.id) ∧ ∀ σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) → (LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) →
  (∀ i, ∃ T : Tm E S S', T.ComputesComposite (J i) (J' i)) → (∀ z ∈ V, S'.V.L (S'.at (∑ i, J' i (J i z)) 0) = 0) →
  ∃ φ : Pic Ω F →+ Pic Ω F', ∃ N ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → X'.PicardSequenceMapsTo (φ ∘ y) (N • ∑ i, J' i (J i (s' z - z)))
section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (T : PicardTorsionBasis l Ω F)
def mq (φ : Pic Ω F →+ Pic Ω F) : Module.End ℚ_[l] (Fin T.w → ℚ_[l]) := toLin' (epsilon fun N : Matrix _ _ ℚ_[l] => ∀ v, φ (T.b v) = T.b (N *ᵥ v))
def Vp (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : Submodule ℚ_[l] (Fin T.w → ℚ_[l]) := LinearMap.ker (Polynomial.aeval (mq T φ) (minpoly ℚ_[l] θ))
def CoverInclusionCondition {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : V →ₗ[ℚ_[l]] S.Z) : Prop := ∀ v : V, X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) (ι v)
def MapSubgroupAlongEmbedding {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (ι : V →ₗ[ℚ_[l]] S.Z) : AddSubgroup (V →ₗ[ℚ_[l]] E.toSv.Z) := AddSubgroup.closure {j | ∃ j' ∈ InducedHomLattice X E, j = j' ∘ₗ ι}
def FieldPairCondition (k₀ k : FinitePadicSubfield l) : Prop := k₀.1 ≤ k.1 ∧ ∀ σ, IsIsometryFixingField k₀ σ → ∀ c, σ c ∈ k.1 ↔ c ∈ k.1
def GoodChartCondition (M : GaussModel b F) (k₀ k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) : Prop := Ac b.j k₀ τ ∧ FieldPairCondition k₀ k ∧ (∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ M.t = M.t) ∧ M.ActsWithinComponentClasses k τ ∧
  ∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N
def IsActionFamily (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (g : Option (Au l) → Module.End ℚ_[l] (Vp T φ θ)) : Prop :=
  ∀ v, (g none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g (some σ) v).1 = mq T (Pic.push (τ σ)) v
def ActionFamilyCondition {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (k₀ : FinitePadicSubfield l) (g : Option (Au l) → Module.End ℚ_[l] V) (d : ℕ) : Prop := Module.finrank ℚ_[l] V = 2 * d ∧
  Module.finrank ℚ_[l] (Algebra.adjoin ℚ_[l] (insert (g none) {x | ∃ σ, IsIsometryFixingField k₀ σ ∧ x = g (some σ)})) = 4 * d
def IsSourceData (M : GaussModel b F) (k₀ k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (ζ ζ' : ConstantPreservingAut₃ Ω F) : Prop := ArtinSchreierPicard.Lo b.j k₀ τ T φ θ ∧ OnK ζ 1 ∧ OnK ζ' 1 ∧
  ζ.σ M.t = M.t ∧ (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ) ∧
  (∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ ∨ ζ.σ * (τ σ).σ * ζ.σ = (τ σ).σ) ∧ ∃ (m : ℕ) (q : Polynomial ℤ), ζ'.σ = ζ.σ ^ l ^ m ∧ ζ'.σ ^ l = 1 ∧
    (φ.toIntLinearMap : Module.End ℤ _) = Polynomial.aeval ((Pic.push ζ).toIntLinearMap : Module.End ℤ _) q ∧ ∀ p : Polynomial ℤ,
      p.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ → Polynomial.cyclotomic (l ^ (m + 1)) ℤ ∣ p.comp q ∧
        IsCoprime ((p.comp q).map (Int.castRingHom ℚ)) (Polynomial.X ^ l ^ m - 1)
end G
def LA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F F' : Type) [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] (k : FinitePadicSubfield l) τ τ' (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F') φ φ'
    (θ : ℂ_[l]) (N d : ℕ) (A : ArtinSchreierPicard.PicardTorsionPairMatrix T) (B : Fin d → ArtinSchreierPicard.PicardTorsionPairMatrix T') (ρ : Au l → ArtinSchreierPicard.M2 l) g g', IsIntegral ℚ_[l] θ → N ≠ 0 → A ≠ 0 → T.mt φ * A = θ • A → ArtinSchreierPicard.ColumnsSpanEigenspace T' φ' (N * θ) B →
  (∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T.m (τ σ) * T.mt φ = T.mt φ * T.m (τ σ) ∧ ∀ n, T'.m (τ' σ) * B n = B n * ρ σ) →
  IsActionFamily T k τ φ θ g → IsActionFamily T' k τ' φ' (N * θ) g' → ActionFamilyCondition k g (minpoly ℚ_[l] θ).natDegree →
  (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g (some σ))) = chi σ ^ (minpoly ℚ_[l] θ).natDegree) ∧
  (∃ (n : ℕ) (ψ : Fin n → Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)), ⨆ i, LinearMap.range (ψ i) = ⊤ ∧
    ∀ i, N • (ψ i ∘ₗ g none) = g' none ∘ₗ ψ i ∧ ∀ σ, IsIsometryFixingField k σ → ψ i ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ i) ∧
  ∀ (ψ : Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)) (Ψ : Matrix (Fin T'.w) (Fin T.w) ℚ_[l]), ψ ≠ 0 → (∀ v, (ψ v).1 = Ψ *ᵥ v.1) → N • (ψ ∘ₗ g none) = g' none ∘ₗ ψ →
    (∀ σ, IsIsometryFixingField k σ → ψ ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ) → (∃ c : Fin d → ℂ_[l], Ψ.map (algebraMap _ _) * A = ∑ n, c n • B n) ∧
      ∀ v, T.mt φ *ᵥ v = θ • v → Ψ.map (algebraMap _ _) *ᵥ v = 0 → v = 0
def SourceDataMember : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k₀ : FinitePadicSubfield l) τ (T : PicardTorsionBasis l Ω F) φ θ, ArtinSchreierPicard.Lo b.j k₀ τ T φ θ → ArtinSchreierPicard.IsTwistedFamilyMember k₀ τ φ θ → Vp T φ θ ≠ ⊥ → ∃ (t : F) (ζ ζ' : ConstantPreservingAut₃ Ω F) (J : Finset F) (k₁ : FinitePadicSubfield l),
  Transcendental Ω t ∧ ζ.σ t = t ∧ (∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ t = t) ∧
  (∀ s : ConstantPreservingAut₃ Ω F, Fx J s → s.σ * ζ.σ = ζ.σ * s.σ) ∧ ∀ (M : GaussModel b F) (k : FinitePadicSubfield l), ζ.σ M.t = M.t → k₁.1 ≤ k.1 → IsSourceData T M k₀ k τ φ θ ζ ζ'
def EquivariantMapCountStatement₂ : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∃ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι ∧
  ActionFamilyCondition k₀ g (minpoly ℚ_[l] θ).natDegree ∧ Vp T φ θ = LinearMap.range (mq T (Pic.push ζ') - 1) ∧
  Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E ι : Set (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z))) = 4 * (minpoly ℚ_[l] θ).natDegree ∧
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T' : PicardTorsionBasis l Ω F') φ' (N n : ℕ) g'
    (ψ : Fin n → Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)), GoodChartCondition M' k₀ k τ' a → N ≠ 0 → IsActionFamily T' k₀ τ' φ' (N * θ) g' → Vp T' φ' (N * θ) ≠ ⊥ →
    Disjoint (Vp T' φ' (N * θ)) (LinearMap.range (Polynomial.aeval (mq T' φ') (minpoly ℚ_[l] (N * θ)))) → (∀ σ, IsIsometryFixingField k₀ σ → Commute (mq T' (Pic.push (τ' σ))) (mq T' φ')) →
    ⨆ i, LinearMap.range (ψ i) = ⊤ → (∀ i, N • (ψ i ∘ₗ g none) = g' none ∘ₗ ψ i ∧ ∀ σ, IsIsometryFixingField k₀ σ → ψ i ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ i) →
    (∀ j ∈ InducedHomLattice X' E, ∃ j' ∈ InducedHomLattice X' E, ∃ N' ≠ (0 : ℤ), ∀ y z z', X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (φ' ∘ y) z' → j' z = N' • j z') →
    ∃ (ι' : Vp T' φ' (N * θ) →ₗ[ℚ_[l]] S'.Z) (c : Fin n → Polynomial ℚ_[l]), CoverInclusionCondition X' T' ι' ∧ (∀ v, S'.V.π (ι' v) = ((ε : ℤ) * l) ^ f • ι' v) ∧
      ∑ q, ψ q ∘ₗ Polynomial.aeval (g none) (c q) ≠ 0 ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (MapSubgroupAlongEmbedding X E ι) (j ∘ₗ ι' ∘ₗ ∑ q, ψ q ∘ₗ Polynomial.aeval (g none) (c q))
def CoverMainStatement : Prop := NoDefect₂ → SR → ArtinSchreierPicard.LocalMapsFromCorrespondences
end PadicSections.G.LocalCurveModels
