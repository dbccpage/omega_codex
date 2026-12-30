import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingParts
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Tails
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module

section LinearAlgebra
open ProPGrothendieck.AbsoluteGenusZero.N (Cy RationalSubfieldOfPadics IndependenceExtendsToPadics)
variable {p : ℕ} [Fact p.Prime] {G E X : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  [AddCommGroup X] [Module ℚ_[p] X]

def PartsBounded (A : End ℚ_[p] X) (N n : ℕ) : Prop :=
  ∀ M, M ∣ N → ¬ M ∣ N / p → finrank ℚ_[p] (cyclotomicPart A M) ≤ n * M.totient

def ToldApart (S : Set G) (d : G) (q n : ℕ) (R : G → Prop) : Prop :=
  ∃ γ : Fin n → S, ∀ i k, i ≠ k → ∃ σ ∈ S, ∃ a : Fin n → ℕ,
    ¬ a i ≡ a k [MOD q] ∧ ∀ s, R (d ^ a s * (γ s * σ * (γ s).1⁻¹))

def IsSimple (g : G →* End ℚ_[p] X) (d : G) : Prop :=
  (∀ W : Submodule ℚ_[p] X, (∀ γ, ∀ v ∈ W, g γ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ f, (∀ γ, Commute f (g γ)) → f ∈ Algebra.adjoin ℚ_[p] {g d}

structure IsLattice (C : Cy p G E) (ρ : G → End ℚ_[p] X) {U : Submodule ℚ_[p] X}
    (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) : Prop where
  independent : IndependenceExtendsToPadics L
  quaternion : ∀ j ∈ L, ∀ i, C.q i ∘ₗ j ∈ L
  equivariant : ∀ γ ∈ C.H, ∃ g : End ℚ_[p] U, (∀ v, (g v).1 = ρ γ v) ∧ ∀ j ∈ L, j ∘ₗ g = C.t γ ∘ₗ j
  inertia : ∀ γ ∈ C.I, ∃ g : End ℚ_[p] U, (∀ v, (g v).1 = ρ γ v) ∧ ∀ j ∈ L, C.t γ⁻¹ ∘ₗ j ∘ₗ g ∈ L

def IsFull {U V : Submodule ℚ_[p] X} (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (le : V ≤ U) : Prop :=
  ∃ j : Fin (2 * finrank ℚ_[p] V) → L,
    LinearIndependent ℚ_[p] fun i => (j i).1 ∘ₗ Submodule.inclusion le

def HasRationalMaps (C : Cy p G E) (g : G → End ℚ_[p] X) (L : Set (X →ₗ[ℚ_[p]] E)) (S : Set G)
    (d : G) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℚ_[p] U] [FiniteDimensional ℚ_[p] U] (r : ℕ)
    (L' : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (Ψ : Submodule ℚ_[p] (X →ₗ[ℚ_[p]] Fin r → U)),
    IndependenceExtendsToPadics L' → (∀ j ∈ L', ∀ i, C.q i ∘ₗ j ∈ L') → Ψ ≠ ⊥ →
    (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ i, (∀ v, (∀ j ∈ L', j (ψ v i) = 0) → ψ v i = 0) ∧
      ∀ j ∈ L', j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ C.EquivariantMaps₂ g) →
    (∀ γ ∈ insert 1 S, ∃ B : Fin r → Fin r → End ℚ_[p] U,
      (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ B i k ∈ L') ∧
      (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ k, B i k (ψ v k)) ∧
      ∀ y k, (fun i => B i k y) ∈ ⨆ ψ ∈ Ψ, ψ.range) →
    ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', ∀ i, j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ L

def DimensionCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G E X : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E]
    [AddCommGroup X] [Module ℚ_[p] X] [FiniteDimensional ℚ_[p] X] (C : Cy p G E)
    (ρ : G →* End ℚ_[p] X) (U V : Submodule ℚ_[p] X) (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E))
    (g : G →* End ℚ_[p] V) (S : Set G) (d : G) (N n : ℕ), IsLattice C ρ L → S ⊆ C.I → d ∈ S →
    C.t d = 1 → IsOfFinOrder (ρ d) → (∀ γ, Commute (ρ γ) (ρ d)) →
    Irreducible (Polynomial.cyclotomic N ℚ_[p]) → V = cyclotomicPart (ρ d) N →
    (∀ γ v, (g γ v).1 = ρ γ v) → finrank ℚ_[p] V ≤ n * N.totient →
    ∀ j ∈ L, (∃ v : U, v.1 ∈ V ∧ j v ≠ 0) →
    ToldApart S d N n (fun δ => δ ∈ C.I → ∀ v v' : U, v'.1 = ρ δ v → j v' = C.t δ (j v)) →
    ∃ le : V ≤ U, finrank ℚ_[p] V = n * N.totient ∧ IsFull L le ∧ C.AttainsHomBound g ∧ IsSimple g d ∧
      HasRationalMaps C g ((· ∘ₗ Submodule.inclusion le) '' L) S d

end LinearAlgebra

section TateModule
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open ProPGrothendieck.CurveTowers.L (AutomorphismPlaceCondition)
variable {p : ℕ} [Fact p.Prime] {Ω κ F G E : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [Group G] [AddCommGroup E] [Module ℚ_[p] E] (b : ConstantFieldWithResidueMap p Ω κ)

structure IsTail (d : RingAut F) (N : ℕ) (x w : F) (P : ValuationSubring F) : Prop where
  dvd : p ∣ N
  gauss : LiesOverGaussPoint₂ b x P
  mem : w ∈ P
  equation : P.valuation (w ^ p - w - x ^ 2) < 1
  fixes : d x = x
  shifts : P.valuation ((d ^ (N / p)) w - w - 1) < 1
  keeps : ∀ a ∈ P, (d ^ (N / p)) a ∈ P
  stabiliser : ∀ a : ℕ, (∀ z ∈ P, (d ^ a) z ∈ P) → N / p ∣ a

def HasTailMap (C : Cy p (Au p) E) {T : PicardTorsionBasis p Ω F} {U : Submodule ℚ_[p] (Fin T.w → ℚ_[p])}
    (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (t : F) (d : ConstantPreservingAut₃ Ω F) (N : ℕ)
    (P : ValuationSubring F) : Prop :=
  ∃ j ∈ L, (∀ M, M ∣ N → ¬ M ∣ N / p → ∃ v : U, v.1 ∈ cyclotomicPart (ms T d) M ∧ j v ≠ 0) ∧
    ∀ σ ∈ C.I, ∀ s, AutLiesOver b s σ → s.σ t = t → AutomorphismPlaceCondition s P →
      ∀ v v' : U, v'.1 = ms T s v → j v' = C.t σ (j v)

def LatticesExist : Prop := ForAllCurveActions fun p _ Ω _ F _ _ _ _ b _ _ k₁ τ T =>
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis p Ω F') (k₀ : FinitePadicSubfield p) (t x w : F)
    (d z : ConstantPreservingAut₃ Ω F) (N : ℕ) P (t' : F') (n : ℕ) (a : Fin n → _),
    Ac b.j k₁ τ' → Transcendental Ω t → Transcendental Ω t' → IsCommutingOrderPrimeAut τ t k₁ z → OnK d 1 → d.σ t = t →
    N ≠ 0 → z.σ = d.σ ^ (N / p) → IsTail b d.σ N x w P → (∀ i, Cor (a i)) →
    ∃ (k : FinitePadicSubfield p) (E : Type) (_ : AddCommGroup E) (_ : Module ℚ_[p] E) (C : Cy p (Au p) E)
      (U : Submodule ℚ_[p] (Fin T.w → ℚ_[p])) (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E))
      (U' : Submodule ℚ_[p] (Fin T'.w → ℚ_[p])) (L' : Submodule (RationalSubfieldOfPadics p) (U' →ₗ[ℚ_[p]] E)),
      k₁.1 ≤ k.1 ∧ (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) ∧ IsStableMapLattice b C τ L t ∧
      HasTailMap b C L t d N P ∧ IsStableMapLattice b C τ' L' t' ∧ DetectsFullImages C τ' L' ∧ (∀ i, IsCorrespondenceStable L' (a i)) ∧
      LatticeMapsAreCorrespondences τ L τ' L' k z

structure IsCurveAction (k : FinitePadicSubfield p) (τ : Au p → ConstantPreservingAut₃ Ω F) (t : F) (π : G →* Au p) (s : G → ConstantPreservingAut₃ Ω F)
    (d : G) (N : ℕ) : Prop where
  transcendental : Transcendental Ω t
  liesOver : ∀ γ, AutLiesOver b (s γ) (π γ)
  fixes : ∀ γ, (s γ).σ t = t
  map_mul : ∀ γ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ
  commute : ∀ γ, Commute (s γ).σ (s d).σ
  deck : π d = 1
  pow_eq_one : (s d).σ ^ N = 1
  lifts : ∀ σ, IsIsometryFixingField k σ → ∃ γ, π γ = σ ∧ s γ = τ σ

def ActsByCorrespondences {V : Type} [AddCommGroup V] [Module ℚ_[p] V] (T : PicardTorsionBasis p Ω F) (t : F)
    {r : ℕ} (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → Fin T.w → ℚ_[p])) (σ : Au p)
    (f : End ℚ_[p] V) : Prop :=
  ∃ (s : ConstantPreservingAut₃ Ω F) (A : Fin r → Fin r → End ℚ_[p] (Fin T.w → ℚ_[p])), AutLiesOver b s σ ∧ s.σ t = t ∧
    (∀ i j, IsRationalCorrespondence₂ T (A i j)) ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (f v) i = ∑ j, ms T s (A i j (ψ v j))) ∧
    ∀ y j, (fun i => ms T s (A i j y)) ∈ ⨆ ψ ∈ Ψ, ψ.range

def TateRigidity : Prop := ForAllCurveActions fun p _ Ω _ F _ _ _ _ b _ _ k₁ τ T =>
  ∀ (G : Type) [Group G] (π : G →* Au p) (s : G → ConstantPreservingAut₃ Ω F) (k₀ : FinitePadicSubfield p) (d : G) (N n : ℕ)
    (t x w : F) P (V : Submodule ℚ_[p] (Fin T.w → ℚ_[p])) (g : G →* End ℚ_[p] V),
    IsCurveAction b k₁ τ t π s d N → Irreducible (Polynomial.cyclotomic N ℚ_[p]) →
    V = cyclotomicPart (ms T (s d)) N → (∀ γ v, (g γ v).1 = ms T (s γ) v) →
    PartsBounded (ms T (s d)) N n → IsTail b (s d).σ N x w P →
    ToldApart {γ | PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π γ)} d (p ^ N.factorization p) n (fun δ => AutomorphismPlaceCondition (s δ) P) →
    IsSimple g d ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis p Ω F') (t' : F') (r : ℕ)
      (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → Fin T'.w → ℚ_[p])),
      Ac b.j k₁ τ' → Transcendental Ω t' → Ψ ≠ ⊥ → (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ) →
      (∀ ψ ∈ Ψ, ∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i)) →
      (∀ γ, ActsByCorrespondences b T' t' Ψ (π γ) (g γ)) →
      ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ i, ∃ φ, ∃ m ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (m • ψ v i)

end TateModule

section Cohomology
open ProPGrothendieck.AbsoluteGenusZero.N (PadicH1OfSubfield CarriesFunctionTo)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

structure IsCyclicCover {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {L : Subfield F} (C : IntermediateField (PadicAlgCl p) F) (π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p)
    (d : F ≃ₐ[L] F) (N : ℕ) : Prop where
  ne_zero : N ≠ 0
  form : ∃ B, L = padicSubfield p B
  curve : ProPGrothendieck.Cv C ∅
  root : ∃ y, C = IntermediateField.adjoin _ (insert y L) ∧ y ^ N ∈ L
  map_constant : ∀ (γ : F ≃ₐ[L] F) c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)
  map_mem : ∀ γ : F ≃ₐ[L] F, ∀ z ∈ C, γ z ∈ C
  deck : π d = 1
  commute : ∀ γ : F ≃ₐ[L] F, ∀ z ∈ C, γ (d z) = d (γ z)
  pow_apply : ∀ z ∈ C, (d ^ N) z = z

def CohomologyRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
    (L : Subfield F) (C : IntermediateField (PadicAlgCl p) F) (π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p)
    (d : F ≃ₐ[L] F) (N n : ℕ) (D : End ℚ_[p] (PadicH1OfSubfield p C)), p ≠ 2 → IsCyclicCover C π d N →
    Irreducible (Polynomial.cyclotomic N ℚ_[p]) → (∀ l, CarriesFunctionTo d l.1 (D l).1) → PartsBounded D N n →
    Tails (inertialOver p L) C d.toRingEquiv N n →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] (ι : V →ₗ[ℚ_[p]] ProPGrothendieck.Ge C → ℚ_[p])
      (g : (F ≃ₐ[L] F) →* End ℚ_[p] V), Function.Injective ι →
      ι.range = (cyclotomicPart D N).map (PadicH1OfSubfield p C).subtype →
      (∀ (γ : F ≃ₐ[L] F) v, CarriesFunctionTo γ (ι v) (ι (g γ v))) → IsSimple g d ∧ ProPGrothendieck.CurveTowers.N.CyclicCoveringThirdCondition π d ι g

end Cohomology

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
