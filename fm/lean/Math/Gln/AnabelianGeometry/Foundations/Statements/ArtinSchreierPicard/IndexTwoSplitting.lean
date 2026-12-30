import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ProLSectionsOverRationals PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] {E : PruferCharEmbedding l} {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]} {e : PruferGroup l → SectionDatumSenTheory.Qb}
abbrev nd (j : ℕ) (y : PruferGroup l) : PruferNode l 3 := pl (mb j y)
abbrev LadicAlgClosure₂ (l : ℕ) [Fact l.Prime] := PadicAlgCl l
abbrev jl (l : ℕ) [Fact l.Prime] : LadicAlgClosure₂ l →+* ℂ_[l] := algebraMap _ _
structure GenericFamilyMember (X : F4 E e) (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] where
  z : F
  w : F
  T : PicardTorsionBasis l RatFuncAlgebraicClosure₄ F
  i : F →+* MarkedLineTower l a4
  μ : MarkedLineGaloisGroup l a4 → Fin T.w → ℚ_[l]
  A : PicardTorsionPairMatrix T
  c : ℕ
  cv : Cv l j m xO z w ∧ IsTowerLayer₂ (fun u => cO (e u)) i ∧ i z = tM l a4 ∧ IsKummerPairingPicardTorsion (fun u => cO (e u)) i T μ
  rt : ¬ l ∣ c ∧ ∃ u, fr u * (l : ℝ) ^ m = 1 ∧ y = c • u ∧ i w = X.ρ (nd j u)
  dA : ∀ g ∈ EmbeddingFixingSet i, X.d g (nd j y) = qc (μ g) ᵥ* A
def ExtendsTowerAut (g : RatFuncAlgebraicClosure₄ ≃+* RatFuncAlgebraicClosure₄) (π : TripodTowerAut l) : Prop := ∀ z : MarkedLineTower l a3, g z = π z
def ActsOnRootsOfUnityBySign {K : Type} [Field K] (n : ℕ) (h : K → K) (ε : ℤˣ) : Prop := ∀ ζ : K, ζ ^ n = 1 → h ζ = ζ ^ (ε : ℤ)
def IsInvolutionCommutingAction {k F : Type} [Field k] [Field F] [Algebra k F] (l j : ℕ) (y ϱ : k) (z w : F) (s : ConstantPreservingAut₃ k F) (g : k ≃+* k) (ε : ℤˣ) : Prop :=
  if ε = 1 then FixesBaseScalesFibre z w s g ((g ϱ / ϱ) ^ ((l ^ j + 1) / 2)) else ActsByTwistedInvolution y z w s g ((g ϱ * ϱ) ^ ((l ^ j + 1) / 2))
def Inj {n : Type} (A : Matrix n (Fin 2) ℂ_[l]) : Prop := ∀ v, A *ᵥ v = 0 → v = 0
variable {X : F4 E e} {j m : ℕ} {y : PruferGroup l} {F : Type} [Field F] [Algebra RatFuncAlgebraicClosure₄ F]
def IsNormalizedRankTwoRep (G : GenericFamilyMember X j m y F) (U : TripodTowerAut l → NodeMatrixFamily l 3) (ϱ : MarkedLineTower l a3) (R : TripodTowerAut l → M2 l) (c : MarkedLineTower l a3 → ℂ_[l]) : Prop :=
  ϱ ^ l ^ m = tM l a3 ∧ c ϱ = 1 ∧ ∀ π (h : AbsoluteGaloisGroupRat₃) ε, ActsOnConstantsAs π h → ActsOnRootsOfUnityBySign (l ^ m) h ε →
    (∀ g s, ExtendsTowerAut g π → IsInvolutionCommutingAction l j xO (ϱ : RatFuncAlgebraicClosure₄) G.z G.w s g ε → G.T.m s * G.A = G.A * R π) ∧ (∀ a b, R π a b ∈ PadicCyclotomicLayer l m) ∧
    (R π).det = jl l (PadicProModularity.cy l h) ∧ (∀ π' (h' : AbsoluteGaloisGroupRat₃) ε', ActsOnConstantsAs π' h' → ActsOnRootsOfUnityBySign (l ^ m) h' ε' → R (π * π') = R π * R π') ∧
    (ε = 1 → R π * (U π (nd j y))ᵀ = c (π ϱ) • 1 ∧ c (π ϱ) ^ l ^ m = 1)
def Dn' {k' F' : Type} [Field k'] [Field F'] [Algebra k' F'] (G : GenericFamilyMember X j m y F) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* k') (z' w' : F')
    (T' : PicardTorsionBasis l k' F') (A' : PicardTorsionPairMatrix T') : Prop := ∀ s s' (M : M2 l), AutReducesTo₂ O r G.z G.w z' w' s s' → (∀ (ζ : ConstantPreservingAut₃ k' F') ξ, FixesBaseScalesFibre z' w' ζ 1 ξ → s'.σ * ζ.σ = ζ.σ * s'.σ) →
  G.T.m s * G.A = G.A * M → T'.m s' * A' = A' * M
def Tr (l m q : ℕ) [Fact l.Prime] (θ t : ℂ_[l]) : Prop := IsIntegral ℤ t ∧ ∃ Q : Polynomial ℚ, t = Polynomial.aeval (θ + θ⁻¹) Q ∧
  ∀ θ' : ℂ, IsPrimitiveRoot θ' (l ^ m) → ‖Polynomial.aeval (θ' + θ'⁻¹) Q‖ ≤ 2 * √q
structure ProlongedPlaceData (P : Pc ι) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* LadicAlgClosure₂ l) (x : O) (y : ℚ_[l]) (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) : Prop where
  rd : IsReductionOfClosedFields O r ∧ x.1 = xO ∧ r x = algebraMap _ _ y ∧ y ≠ 1 ∧ (jl l).comp i = ι
  liesOverProlonged : (∀ z : MarkedLineTower l a3, (z : RatFuncAlgebraicClosure₄) ∈ O ↔ z ∈ P.W) ∧ ∀ (z : P.W) (c : O), c.1 = (z.1 : RatFuncAlgebraicClosure₄) → jl l (r c) = P.f z
structure SpecialCurveData (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (Y : M2 l) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* LadicAlgClosure₂ l) (x : O) (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) (j m : ℕ) (y : PruferGroup l)
    {F' : Type} [Field F'] [Algebra (LadicAlgClosure₂ l) F'] (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T) : Prop where
  cv : Cv l j m (r x) z w ∧ addOrderOf y = l ^ m ∧ A ≠ 0 ∧ Y.det = 1 ∧ ∃ (ζ : ConstantPreservingAut₃ (LadicAlgClosure₂ l) F') (ξ : LadicAlgClosure₂ l) (θ : ℂ_[l]), FixesBaseScalesFibre z w ζ 1 ξ ∧ IsPrimitiveRoot ξ (l ^ m) ∧ θ ≠ 1 ∧ T.m ζ * A = θ • A
  pt : ∀ π (h : AbsoluteGaloisGroupRat₃) g g' t, ActsOnConstantsAs π h → ActsOnRootsOfUnityBySign (l ^ m) h 1 → ExtendsTowerAut g π → IsCompatibleWithReduction O r g g' → FixesBaseScalesFibre z w t g' 1 → T.m t * (A * Yᵀ) * (U π (nd j y))ᵀ = A * Yᵀ
  gl : ∃ (J : Finset F') (W : Subgroup AbsoluteGaloisGroupRat₃), IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧ ∀ g', ∀ h ∈ W, ∀ t, IsAutOverGaloisElement i g' h → OnK t g' → Fx J t → T.m t * A * (U (sg s h) (nd j y))ᵀ = A
end D
def G1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l), 1 ≤ j → j < m → addOrderOf y = l ^ m → ∃ (F : Type) (_ : Field F) (_ : Algebra RatFuncAlgebraicClosure₄ F), Nonempty (GenericFamilyMember X j m y F)
def G2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  (∀ v, (∀ g ∈ EmbeddingFixingSet G.i, X.d g (nd j y) ⬝ᵥ v = 0) → v = 0) ∧ ∀ D : Subgroup (MarkedLineGaloisGroup l a4),
    ((∀ g : MarkedLineGaloisGroup l a4, ∃ d ∈ D, ∀ (b : Fin 2) (ρ : MarkedLineTower l a4), ρ ^ l = tM l a4 - (b : ℕ) → d ρ = g ρ) → ∃ g ∈ EmbeddingFixingSet G.i, g ∈ D ∧ X.d g (nd j y) ≠ 0)
def G3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  Inj G.A ∧ (∀ a b, G.A a b ∈ PadicCyclotomicLayer l m) ∧ (∀ s u, FixesBaseScalesFibre G.z G.w s 1 (cO (e u)) → G.T.m s * G.A = E.1 (G.c • u) • G.A) ∧
  ∀ π (h : AbsoluteGaloisGroupRat₃), ActsOnConstantsAs π h → (∃ g, ExtendsTowerAut g π) ∧ ∀ g s, ActsOnRootsOfUnityBySign (l ^ m) h 1 → ExtendsTowerAut g π → FixesBaseScalesFibre G.z G.w s g 1 → G.T.m s * G.A * (U π (nd j y))ᵀ = G.A
def N1 : Prop := ∀ (l j m : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (y ϱ : k) (z w : F), Cv l j m y z w → y ≠ 0 → ϱ ^ l ^ m = y →
  ∀ (g : k ≃+* k) ε, g y = y → (∃ s, IsInvolutionCommutingAction l j y ϱ z w s g ε) ∧ ∀ s, IsInvolutionCommutingAction l j y ϱ z w s g ε →
    (∀ s' g' ε' t, IsInvolutionCommutingAction l j y ϱ z w s' g' ε' → t.σ = s.σ * s'.σ → IsInvolutionCommutingAction l j y ϱ z w t (g * g') (ε * ε')) ∧
    ∀ (ζ : ConstantPreservingAut₃ k F) ξ, FixesBaseScalesFibre z w ζ 1 ξ → (ActsOnRootsOfUnityBySign (l ^ m) g ε → s.σ * ζ.σ = ζ.σ * s.σ) ∧ (ActsOnRootsOfUnityBySign (l ^ m) g (-ε) → ζ.σ * s.σ * ζ.σ = s.σ)
def L4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w n : ℕ) (J Z I : Matrix (Fin w) (Fin w) K) (A : Matrix (Fin w) (Fin 2) K) (θ : K), 0 < n →
  Jᵀ = -J → J.det ≠ 0 → Z ^ n = 1 → I * I = 1 → Z * I * Z = I → Zᵀ * J * Z = J → Iᵀ * J * I = J → Z * A = θ • A → (∀ v, A *ᵥ v = 0 → v = 0) →
  Module.finrank K (Module.End.eigenspace (Matrix.toLin' Z) θ) ≤ 2 → ∀ (M : Matrix (Fin w) (Fin w) K) c, M * Z = Z * M →
    ∃ R : Matrix (Fin 2) (Fin 2) K, M * A = A * R ∧ (M * I = I * M → Mᵀ * J * M = c • J → R.det = c)
def R2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  ∀ ϱ : MarkedLineTower l a3, ϱ ^ l ^ m = tM l a3 → ∃ R c, IsNormalizedRankTwoRep G U ϱ R c
def CurveReductionProperty : Prop := ∀ (l j m : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring k)
    (r : O →+* k') (y β : O) (z w : F) (z' w' : F') s s' g g', Cv l j m y.1 z w → Cv l j m (r y) z' w' → IsCompatibleWithReduction O r g g' →
  (FixesBaseScalesFibre z w s g β ∧ FixesBaseScalesFibre z' w' s' g' (r β)) ∨ (ActsByTwistedInvolution y.1 z w s g β ∧ ActsByTwistedInvolution (r y) z' w' s' g' (r β)) → AutReducesTo₂ O r z w z' w' s s'
def D1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* k') (x : O) (z' w' : F'), IsReductionOfClosedFields O r → x.1 = xO →
    Cv l j m (r x) z' w' → ∃ D : Subgroup (MarkedLineGaloisGroup l a4), IsClosed (D : Set (MarkedLineGaloisGroup l a4)) ∧
      (∀ g : MarkedLineGaloisGroup l a4, ∃ d ∈ D, ∀ c (ρ : MarkedLineTower l a4), some c ∈ Set.range a4 → ρ ^ l = tM l a4 - cM l a4 c → (c = xO → r x ≠ 0) → d ρ = g ρ) ∧
      ∀ g ∈ EmbeddingFixingSet G.i, g ∈ D → ∀ f f' N ρ, HasGaussResidue O r G.z G.w z' w' f (f' ^ l ^ N) → ρ ^ l ^ N = G.i f → g ρ = ρ
def D2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* k') (x : O) (z' w' : F') (T' : PicardTorsionBasis l k' F'), IsReductionOfClosedFields O r →
    x.1 = xO → Cv l j m (r x) z' w' → ∃ A', Dn' G O r z' w' T' A' ∧ A' ≠ 0 ∧ (r x ≠ 0 → Inj A')
def L5 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Γ : Subgroup (GL (Fin 2) ℂ_[l])), l ≠ 2 → Finite Γ → (∀ g ∈ Γ, ∀ a b, ‖(g.1 - 1) a b‖ < 1) →
  ∀ g ∈ Γ, ∀ h ∈ Γ, g * h = h * g
def GeometricActionNotVirtuallyTrivial : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j : ℕ) (y : PruferGroup l) (J : Finset RatFuncAlgebraicClosure₄), 1 ≤ j → l ^ j • y ≠ 0 → ∃ π g, ActsOnConstantsAs π 1 ∧ ExtendsTowerAut g π ∧ (∀ c ∈ J, g c = c) ∧ U π (nd j y) ≠ 1
def L6 : Prop := ∀ (l m w q : ℕ) [Fact l.Prime] (M Z : Matrix (Fin w) (Fin w) ℂ_[l]) (A : Matrix (Fin w) (Fin 2) ℂ_[l]) (R : M2 l) (θ : ℂ_[l]),
  IsPrimitiveRoot θ (l ^ m) → Z ^ l ^ m = 1 → Z * A = θ • A → Inj A → Module.finrank ℂ_[l] (Module.End.eigenspace (Matrix.toLin' Z) θ) ≤ 2 →
  M * A = A * R → R.det = q → (∀ i : ℕ, ∃ a : ℤ, (M * Z ^ i).trace = a) →
  (∃ Q : Polynomial ℤ, M.charpoly = Q.map (Int.castRingHom _) ∧ ∀ α : ℂ, Polynomial.aeval α Q = 0 → ‖α‖ ^ 2 = q) → Tr l m q θ R.trace
def TowerRepresentationProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  ∀ ϱ R c S s (θ : ℂ_[l]) (p f : ℕ) (g : AbsoluteGaloisGroupRat₃) u ε, IsNormalizedRankTwoRep G U ϱ R c → IsUnramifiedWithFrobeniusPoints S s → IsPrimitiveRoot θ (l ^ m) → p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g u f →
    ActsOnRootsOfUnityBySign (l ^ m) g ε → Tr l m (p ^ f) θ (R (sg s g)).trace
def R3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  ∀ ϱ R c S s (b : ℕ), IsNormalizedRankTwoRep G U ϱ R c → IsUnramifiedWithFrobeniusPoints S s → ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)), (∀ g, g ∈ W ↔ ∃ ε, ActsOnRootsOfUnityBySign (l ^ m) g ε) ∧
    (∀ (g : AbsoluteGaloisGroupRat₃) ε, ActsOnRootsOfUnityBySign (l ^ m) g ε → rc r g = ((ε : ℤ) ^ b) • R (sg s g)) ∧ PadicProModularity.IsEisensteinTraceRep l W S r
def R4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F),
  PrimeExponentGaloisCohomology.M2 l → ∀ ϱ R c S s (b : ℕ) (θ : ℂ_[l]), IsNormalizedRankTwoRep G U ϱ R c → IsUnramifiedWithFrobeniusPoints S s → NoOpenCommonEigenvector U s (nd j y) → IsPrimitiveRoot θ (l ^ m) →
    ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)), (∀ (g : AbsoluteGaloisGroupRat₃) ε, ActsOnRootsOfUnityBySign (l ^ m) g ε → g ∈ W ∧ rc r g = ((ε : ℤ) ^ b) • R (sg s g)) ∧
      Gd W S r θ ∧ Gd W S r (θ + θ⁻¹) ∧ IsPotentiallyModular W r
def ProlongedPlaceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (P : Pc ι) (s₀ : Au l → TripodTowerAut l), IsStableAlgClosedEmbedding (jl l) ∧
  (tM l a3 ∈ P.W → SenCyclotomicExtensions.pv P (tM l a3) ≠ 1 → (∀ σ, Iso σ → FixesLineCoordinate l a3 (s₀ σ) ∧ Kq P P (s₀ σ) σ) → ∃ O r x y i, ProlongedPlaceData P O r x y i) ∧
  ∀ O r x y i, ProlongedPlaceData P O r x y i → (∀ π σ g', Kq P P π σ → (∀ c, jl l (g' c) = σ (jl l c)) → ∃ g, ExtendsTowerAut g π ∧ IsCompatibleWithReduction O r g g') ∧
    (P.W = ⊤ → O = ⊤) ∧ (P.W ≠ ⊤ → ∀ π h g', ActsOnConstantsAs π h → Kw P π → IsAutOverGaloisElement i g' h → ∃ g, ExtendsTowerAut g π ∧ IsCompatibleWithReduction O r g g')
def FiniteSubsetDescentAlgClosed : Prop := ∀ (K k : Type) [Field K] [IsAlgClosed K] [Field k] [IsAlgClosed k] (i : K →+* k) (J : Finset k), ∃ J₀ : Finset K,
  ∀ g : K ≃+* K, (∀ c ∈ J₀, g c = c) → ∃ g' : k ≃+* k, (∀ c, g' (i c) = i (g c)) ∧ ∀ c ∈ J, g' c = c
def LocalFamilyMember : Prop := ∀ (l : ℕ) [Fact l.Prime] (y : ℚ_[l]) (g : Au l → LadicAlgClosure₂ l ≃+* LadicAlgClosure₂ l) (ξ : Au l → ℕ → LadicAlgClosure₂ l), l ≠ 2 → y ≠ 1 →
  (∀ σ, Iso σ → (∀ c, jl l (g σ c) = σ (jl l c)) ∧ ∀ m, ξ σ 0 = 1 ∧ ξ σ (m + 1) ^ l = ξ σ m ∧ ∀ σ', Iso σ' → ξ (σ * σ') m = ξ σ m * g σ (ξ σ' m)) →
  (∀ m, (HoldsOnOpenSubgroup₂ fun σ => ξ σ m = 1) ∧ (y ≠ 0 → ∃ ϱ, ϱ ^ l ^ m = algebraMap _ (LadicAlgClosure₂ l) y ∧ ∀ σ, Iso σ → g σ ϱ = ξ σ m * ϱ)) →
  ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ (F : Type) [Field F] [Algebra (LadicAlgClosure₂ l) F] (z w : F) (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F) ζ η (θ : ℂ_[l]),
    Cv l j m (algebraMap _ (LadicAlgClosure₂ l) y) z w → FixesBaseScalesFibre z w ζ 1 η → IsPrimitiveRoot η (l ^ m) → IsPrimitiveRoot θ (l ^ m) →
    ∃ k τ a θ', (∀ σ, IsIsometryFixingField k σ ↔ Iso σ ∧ ∃ ε, ActsOnRootsOfUnityBySign (l ^ m) σ ε) ∧ Lo (jl l) k τ T a θ' ∧ IsTwistedFamilyMember k τ a θ' ∧ (θ' = θ ∨ θ' = θ + θ⁻¹) ∧
      (∀ A : PicardTorsionPairMatrix T, T.m ζ * A = θ • A → T.mt a * A = θ' • A) ∧
      ∀ σ, Iso σ → ActsOnRootsOfUnityBySign (l ^ m) σ 1 → FixesBaseScalesFibre z w (τ σ) (g σ) (ξ σ m ^ ((l ^ j + 1) / 2))
def G6 : Prop := ModularLocalMapConsequence → ∀ (l n : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra (LadicAlgClosure₂ l) F] (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) k τ (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F) a θ (A : PicardTorsionPairMatrix T)
    (R : AbsoluteGaloisGroupRat₃ → M2 l) S, l ≠ 2 → 2 < n → (∀ σ, IsIsometryFixingField k σ → ∃ ε, ActsOnRootsOfUnityBySign n σ ε) → Lo (jl l) k τ T a θ → IsTwistedFamilyMember k τ a θ → T.mt a * A = θ • A →
  (∀ b : ℕ, ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)), (∀ (g : AbsoluteGaloisGroupRat₃) ε, ActsOnRootsOfUnityBySign n g ε → g ∈ W ∧ rc r g = ((ε : ℤ) ^ b) • R g) ∧ Gd W S r θ ∧ IsPotentiallyModular W r) →
  (∀ σ, IsIsometryFixingField k σ → ActsOnRootsOfUnityBySign n σ 1 → T.m (τ σ) * A = A * R (rs ((jl l).comp i) σ)) →
  ∃ J : Finset F, ∀ g (h : AbsoluteGaloisGroupRat₃) s, ActsOnRootsOfUnityBySign n h 1 → IsAutOverGaloisElement i g h → OnK s g → Fx J s → T.m s * A = A * R h
def E1 : Prop := ModularLocalMapConsequence → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  PrimeExponentGaloisCohomology.M2 l → ∀ S s P s₀ Y O r x y₀ i, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y → ProlongedPlaceData P O r x y₀ i → ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ y, addOrderOf y = l ^ m →
    NoOpenCommonEigenvector U s (nd j y) → ∃ (F' : Type) (_ : Field F') (_ : Algebra (LadicAlgClosure₂ l) F') (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T), SpecialCurveData U s (Y (nd j y)) O r x i j m y z w T A
def E2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ S s P Y O r x y₀ i j m y (F' : Type) [Field F'] [Algebra (LadicAlgClosure₂ l) F'] (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T), IsUnramifiedWithFrobeniusPoints S s → ProlongedPlaceData (ι := ι) P O r x y₀ i →
    SpecialCurveData U s Y O r x i j m y z w T A → NoOpenCommonEigenvector U s (nd j y) → IsProperNonvanishing P ∧ ∃ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧
      ∀ g ∈ W, ∀ π, ActsOnConstantsAs π g → Kw P π → Y * U (sg s g) (nd j y) = U π (nd j y) * Y
end PadicSections.G.ArtinSchreierPicard
