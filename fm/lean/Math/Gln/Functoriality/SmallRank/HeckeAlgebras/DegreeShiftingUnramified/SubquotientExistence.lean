import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.SatakePolynomialIdentity
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.FiniteLocalHeckeRing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.NumberFields.CMFields.LargeDecompositionPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.SubquotientExistence
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open NumberField MvPolynomial Matrix IsLocalRing
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (IsLevelPGL Level PGa Small SiegelHeckeSystem coh rationalToAdelicPGL)
section pgl
variable {F : Type} [Field F] [NumberField F]
end pgl
def FiniteAndVanishingAboveDim : Prop := ∀ (l : ℕ) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (S T : Type) [CommRing S] [CommRing T] [Algebra S T]
  (L : Level S (PGa F)) (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ), l.Prime → LargeUnramifiedPrimes.Lrg 5 l F →
  IsLevelPGL L.K → Finite N → (∃ r, ∀ x : N, l ^ r • x = 0) →
  Finite (coh a N (rationalToAdelicPGL F) j) ∧ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) < j → Subsingleton (coh a N (rationalToAdelicPGL F) j))
def LevelCoefficientDescent : Prop := ∀ (l : ℕ) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (S Λ Λ' κ : Type) [CommRing S] [CommRing Λ]
  [CommRing Λ'] [Field κ] [Algebra S Λ] [Algebra Λ Λ'] (D : Finset (Pl F)) c I ϖ (J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2))
  (Z : DerivedPatching.PGL2IwahoriSystem S D c I ϖ) (Z' : SiegelHeckeSystem Λ' D (fun w y => algebraMap Λ Λ' (algebraMap S Λ (c w y))) I ϖ J) (e : Λ' →+* κ) (a : I → S)
  (𝔪 𝔞 : Ideal (MvPolynomial I S)), l.Prime → LargeUnramifiedPrimes.Lrg 5 l F → DerivedPatching.Tm D c ϖ → Finite Λ' → (∃ r, (l : Λ) ^ r = 0) →
  (∃ p : Λ' →ₗ[Λ] Λ, ∀ x, p (algebraMap Λ Λ' x) = x) → (∀ x, e x = 0 → IsNilpotent x) → Small D I J → Small D I J₁ → (∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn D w) →
  (∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn D w)) →
  𝔪 = RingHom.ker (eval₂Hom (e.comp ((algebraMap Λ Λ').comp (algebraMap S Λ)))
    fun w => e (algebraMap Λ Λ' (algebraMap S Λ (a w)))) →
  (∀ f ∈ 𝔞, ∀ q ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom e
      fun w => e (algebraMap Λ Λ' (algebraMap S Λ (a w))))) (coh Z'.a Λ' (rationalToAdelicPGL F) q),
    MvPolynomial.map ((algebraMap Λ Λ').comp (algebraMap S Λ)) f • x = 0) →
  ∀ j, ∀ f ∈ 𝔞 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1), ∀ x ∈ DerivedPatching.PrimaryPart 𝔪 (Z.H Λ j), f • x = 0
section uu
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
end uu
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco CongruentIntModPow IsDet1 IsIwahoriCongruenceSubgroup IsLev UnitaryCohomologyData SiegelHeckeSystem iwahoriFourCharacter groupRingToCoefficients seqAt)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
structure PGLTwoLevelData (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type) [CommRing Λ]
    [Algebra (Aco E q N m) Λ] where
  Y : Finset (Pl F)
  Yu : Finset (Pl F)
  Xs : Finset (Pl F)
  Rs : Finset (Pl F)
  B : Finset (Pl F)
  Js : Finset (Pl F)
  w₀ : Pl F
  c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N
  ϖ : ∀ w : Pl F, (Fv w)ˣ
  J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)
  Z : SiegelHeckeSystem Λ Y (fun w y => groupRingToCoefficients E q N m Λ (c w y)) (LocalGlobalTorsion.opI Yu B) ϖ J
  ψ : LocalGlobalTorsion.RC F Λ
  θ : LocalGlobalTorsion.RC F (OE E)
  res : MvPolynomial (LocalGlobalTorsion.opI Yu B) Λ →+* kl l
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
def PGLTwoLevelData.eta (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) (y : Fv w) : Λˣ :=
  U.ψ.loc w y * Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom (U.θ.loc w y)
def PGLTwoLevelData.var (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ :=
  if h : w ∈ LocalGlobalTorsion.opI U.Yu U.B then X ⟨w, h⟩ else 0
def PGLTwoLevelData.ch (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : Fin 2 → Fv w → Aco E q N m := fun i y =>
  AdjoinRoot.of _ (algebraMap _ _ (U.θ.loc w y : OE E) * ![U.c w y, U.c w y⁻¹] i)
structure PGLTwoLevelData.Ok (U : PGLTwoLevelData F E q N m Λ) : Prop where
  pos : 0 < m ∧ 5 ≤ l
  spl : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w
  root : algebraMap (Aco E q N m) Λ (AdjoinRoot.root _) = 1
  onto : Function.Surjective (groupRingToCoefficients E q N m Λ)
  sub : U.Yu ⊆ U.Y ∧ U.Y ⊆ U.B ∧ UnitaryTraceFormula.ovP F l ⊆ U.B ∧ Disjoint U.Xs U.B ∧ Disjoint U.Xs U.Rs
  cj : ∀ s ∈ ({U.Y, U.Xs, U.Rs} : Set (Finset (Pl F))), ∀ w ∈ s, cP (E := F) w ∈ s ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l
  cjB : ∀ w ∈ U.B, cP (E := F) w ∈ U.B
  tm : DerivedPatching.Tm U.Y U.c U.ϖ
  w0 : U.w₀ ∈ UnitaryTraceFormula.ovP F l ∧ IsIwahoriCongruenceSubgroup U.w₀ m (U.J U.w₀) ∧ IsIwahoriCongruenceSubgroup (cP (E := F) U.w₀) m (U.J (cP (E := F) U.w₀))
  lev : IsLev U.J ∧ (∀ w ∈ U.Xs, IsDet1 w (U.J w)) ∧
    ∀ w ∉ U.Xs, w ≠ U.w₀ → w ≠ cP (E := F) U.w₀ → U.J w = DerivedPatching.IwahoriLevelOn U.Y w
  js : ∀ w ∈ U.Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ U.Js ∧ w ≠ U.w₀
  psi : (∀ w ∉ U.Xs, w ∉ U.Js → U.ψ.Unr w) ∧ (∀ w ∈ U.Xs, ∀ y, Valued.v (y - 1) < 1 → U.ψ.loc w y = 1) ∧
    ∀ w ∈ U.Js, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w m y n → (U.ψ.loc w y : Λ) = (n : Λ) ^ 2
  the : (∀ w y, Valued.v (y - 1) < 1 → U.θ.loc w y = 1) ∧ ∀ w ∉ U.Rs, U.θ.Unr w
  one : ∀ w ∈ U.Y, ∀ y, Valued.v y = 1 → U.res (C (groupRingToCoefficients E q N m Λ (U.c w y))) = 1
  frm : ∀ w ∈ UnitaryTraceFormula.ovP F l, HasFrm l w m Λ
structure PGLTwoLevelData.Run (U : PGLTwoLevelData F E q N m Λ) (R : UnitaryCohomologyData F E q N m) (σ : R.T →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) : Prop where
  eqs : R.D.Y = U.Y ∧ R.D.Z = (U.Rs \ U.Y) ∪ U.Xs ∪ {U.w₀, cP (E := F) U.w₀} ∧ R.B = U.B ∪ U.Xs ∪ U.Rs ∧ R.D.ϖ = U.ϖ ∧
    R.w₀ = U.w₀ ∧ R.res = U.res.comp σ
  ok : (∀ s, R.res (R.cS s) = rs E (PolarisedDeformation.aug E q N s)) →
    (∀ B : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∉ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F p, w ∉ R.B ∧ ∃ α : Fin 4 → kl l, LocalGlobalTorsion.IsGenericQuadruple (p : kl l) α ∧
        (R.hp w).map R.res = ∏ j, (Polynomial.X - Polynomial.C (α j))) →
    (∀ (V : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (Pl F)), IsOpen (V : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ R.B ∪ Z,
      cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (R.D.ϖ w)).2 ∈ V) ∧ LocalGlobalTorsion.qw w ≡ 1 [MOD l] ∧
      ((R.hp w).map R.res).eval 1 ≠ 0) → R.Ok
  con : ∀ s, σ (C s) = C (algebraMap _ Λ s)
  sph : ∀ w ∉ R.B, cP (E := F) w ≠ w → ∀ η' : ∀ w : Pl F, Fv w → (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ,
    (∀ v, v = w ∨ v = cP (E := F) w → (η' v (U.ϖ v)).val = C ((LocalGlobalTorsion.qw v : Λ) ^ 2 * U.eta v (U.ϖ v))) →
    (R.hp w).map σ = LocalGlobalTorsion.P4 U.ϖ U.var η' w
  chi : ∀ w ∈ U.Y, ∀ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4, R.Y.L.chi (R.D.j w g) = ∏ i, iwahoriFourCharacter U.ch w i (g.val i i)
  u₁ : ∀ w ∈ U.Yu, (w, 1) ∈ R.D.I ∧ σ (seqAt (D := R.D) X w 1) = C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * U.eta w (U.ϖ w)) * U.var w
  u₂ : ∀ w ∈ U.Yu, cP (E := F) w ∈ U.Yu → U.θ.Unr w → U.θ.Unr (cP (E := F) w) →
    (∀ i, 1 ≤ i → i ≤ 4 → (w, i) ∈ R.D.I) ∧
    R.res (seqAt (D := R.D) X w 2) = U.res (C ((LocalGlobalTorsion.qw w : Λ) ^ 4 * U.eta w (U.ϖ w) ^ 2)) ∧
    R.res (seqAt (D := R.D) X w 3) = U.res (C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * U.eta w (U.ϖ w) ^ 2 *
      ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ)) * U.var (cP (E := F) w)) ∧
    R.res (seqAt (D := R.D) X w 4) = U.res (C ((U.eta w (U.ϖ w) : Λ) ^ 2 * ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) ^ 2))
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco IsTrivialAbovePrime CongruentIntModPow FSPair GLa IsLev IsLocLev IsXLev Level Shape SiegelLeviProjection₃ IsTorsionSubquotient UnitaryHeckeSystem localComponentGL unitaryComponent coh iwahoriFourCharacter prodGL unitaryProductLevel₃ rationalToAdelicPGL unitaryRationalToAdelic groupRingToCoefficients sgP siegel transl)
export _root_.ArithmeticGroupCohomology (detTwistFunction ulB)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
def PGLTwoLevelData.ShapePlacesUnramified (U : PGLTwoLevelData F E q N m Λ) : Finset (Pl F) := (U.Rs \ U.Y) ∪ U.Xs ∪ {U.w₀, cP (E := F) U.w₀}
def PGLTwoLevelData.B4 (U : PGLTwoLevelData F E q N m Λ) : Finset (Pl F) := U.B ∪ U.Xs ∪ U.Rs
def PGLTwoLevelData.I4 (U : PGLTwoLevelData F E q N m Λ) : Set (Pl F × ℕ) := {x | (x.1 ∉ U.B4 ∧ cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4) ∨
  (x.1 ∈ U.Yu ∧ (x.2 = 1 ∨ (cP (E := F) x.1 ∈ U.Yu ∧ U.θ.Unr x.1 ∧ U.θ.Unr (cP (E := F) x.1) ∧ 1 ≤ x.2 ∧ x.2 ≤ 4)))}
structure PGLTwoLevelData.Lev (U : PGLTwoLevelData F E q N m Λ) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) : Prop where
  w0 : ∃ lam, FintzenShinPairUnramified U.w₀ l m (J U.w₀) lam
  c0 : J (cP (E := F) U.w₀) = TameTaylorWilesSystems.Kx _ 4
  y : ∀ w ∈ U.Y, J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 4
  r : ∀ w ∈ U.Rs \ U.Y, J w = sgP w
  x : ∀ w ∈ U.Xs, IsXLev w (J w)
  o : ∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, J w = TameTaylorWilesSystems.Kx w 4
structure PGLTwoLevelData.Kap (U : PGLTwoLevelData F E q N m Λ) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J U.w₀ →* Multiplicative (ZMod (l ^ m)))
    (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m) : Prop where
  w0 : ∀ u : J U.w₀, κ U.w₀ u = AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam u)).val
  c0 : κ (cP (E := F) U.w₀) = 1
  y : ∀ w ∈ U.Y, ∀ g, κ w g = U.ch w 0 (g.val 0 0) * U.ch w 1 (g.val 1 1)
  r : ∀ w ∈ U.Rs \ U.Y, ∀ g, κ w g = AdjoinRoot.of _ (algebraMap _ _ (U.θ.loc w (ulB g.val).det : OE E))
  x : ∀ w ∈ U.Xs, κ w = 1
def ShapeEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLTwoLevelData F E q N m Λ), U.Ok →
  ∃ (D : Shape F) (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
    (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))), D.Ok ∧ D.Y = U.Y ∧ D.Z = U.ShapePlacesUnramified ∧ D.ϖ = U.ϖ ∧ D.I = U.I4 ∧
    U.Lev D.J ∧ U.Kap D.J lam κ ∧ FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam ∧ FSPair U.w₀ (l ^ m) (D.J U.w₀) lam ∧
    (∀ k ∈ D.J U.w₀, ∀ i j, Valued.v (k.val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv U.w₀)) i j) < 1) ∧
    (∃ J', IsLev J' ∧ (∀ w ∉ D.Y ∪ D.Z, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧ ∀ k : Y.L.K, k.1 ∈ unitaryProductLevel₃ J' → Y.L.χ k = 1) ∧
    (∀ w ∈ U.Y, ∀ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4, Y.L.chi (D.j w g) = ∏ i, iwahoriFourCharacter U.ch w i (g.val i i)) ∧
    (∀ w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧ IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter U.ch w) ∧
      ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h))
def PGLTwoLevelData.satakeImage (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) (i : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, if a + b = i then
    C ((LocalGlobalTorsion.qw w : Λ) ^ (a * (2 - b))) * ![1, C (U.eta w (U.ϖ w) : Λ) * U.var w, C ((U.eta w (U.ϖ w) : Λ) ^ 2)] (Fin.ofNat 3 a) *
      ![1, C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) * U.var (cP (E := F) w),
        C ((((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) ^ 2)] (Fin.ofNat 3 b) else 0
def SatAlg : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLTwoLevelData F E q N m Λ) (w : Pl F)
  (η' : ∀ w : Pl F, Fv w → (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ),
  (∀ v, v = w ∨ v = cP (E := F) w → (η' v (U.ϖ v)).val = C ((LocalGlobalTorsion.qw v : Λ) ^ 2 * U.eta v (U.ϖ v))) →
  LocalGlobalTorsion.qw (cP (E := F) w) = LocalGlobalTorsion.qw w →
  UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (fun i => if i = 0 then 1 else U.satakeImage w i) = LocalGlobalTorsion.P4 U.ϖ U.var η' w
structure PGLTwoLevelData.Ops (U : PGLTwoLevelData F E q N m Λ) {D : Shape F} {κ} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (LM : Level (Aco E q N m) (GLa F 2)) (χ₀ : LM.K →* (PolarisedDeformation.DiamondGroupRing E q N)ˣ)
    (aM : LM.Act (MvPolynomial D.I (Aco E q N m))) (o : D.I → MonoidAlgebra (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
    (sat : D.I → MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) : Prop where
  rat : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1
  lvM : LM.K = prodGL U.J
  chr : ∀ (g : LM.K) (n : Pl F → ℤ), (∀ w ∈ U.Js, IsNormCongruent l w m (localComponentGL w g.1).val.det (n w)) →
    algebraMap _ Λ (LM.χ g : Aco E q N m) =
      algebraMap (Aco E q N m) Λ (AdjoinRoot.of _ (χ₀ g : PolarisedDeformation.DiamondGroupRing E q N)) * ∏ w ∈ U.Js, (n w : Λ) ^ 2
  lk : ∀ k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), k.1 ∈ Y.L.K → Sa.pr k ∈ LM.K
  ls : ∀ g ∈ LM.K, (Sa.sec g).1 ∈ Y.L.K
  ch₀ : ∀ (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (h : unitaryComponent U.w₀ k.1 ∈ D.J U.w₀) (h' : Sa.pr k ∈ LM.K) (lam), FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam →
    k.1 ∈ Y.L.K → Y.L.chi k.1 = AdjoinRoot.of _ (χ₀ ⟨_, h'⟩ : PolarisedDeformation.DiamondGroupRing E q N) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h⟩)).val
  twistAux₂ : ∀ g ∈ LM.K, algebraMap (Aco E q N m) Λ (LM.chi g) =
    U.Z.L.chi (ProjGenLinGroup.mk g) * (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)) (GeneralLinearGroup.det g)
  opU : ∀ x : D.I, Y.a.op (X x) - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o x) ∈ Y.L.ideal
  supportTrivialAbovePrime : ∀ x, ∀ h ∈ (o x).coeff.support, IsTrivialAbovePrime l h.1
  opM : ∀ x, aM.op (X x) - MonoidAlgebra.mapDomain Sa.pr (o x) ∈ LM.ideal
  twX : ∀ x, ∀ f ∈ U.Z.L.sub Λ, transl Λ (aM.op (X x)) (detTwistFunction (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)) f) =
    detTwistFunction (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η))
      (transl Λ (U.Z.a.op (sat x)) f)
  sph : ∀ x : D.I, x.1.1 ∉ U.B4 → sat x = U.satakeImage x.1.1 x.1.2
  u₁ : ∀ (x : D.I), x.1.1 ∈ U.Yu → x.1.2 = 1 → sat x = C ((LocalGlobalTorsion.qw x.1.1 : Λ) ^ 2 * U.eta x.1.1 (U.ϖ x.1.1)) * U.var x.1.1
  u₂ : ∀ (x : D.I), x.1.1 ∈ U.Yu → cP (E := F) x.1.1 ∈ U.Yu → U.θ.Unr x.1.1 → U.θ.Unr (cP (E := F) x.1.1) →
    (x.1.2 = 2 → U.res (sat x) = U.res (C ((LocalGlobalTorsion.qw x.1.1 : Λ) ^ 4 * U.eta x.1.1 (U.ϖ x.1.1) ^ 2))) ∧
    (x.1.2 = 3 → U.res (sat x) = U.res (C ((LocalGlobalTorsion.qw x.1.1 : Λ) ^ 2 * U.eta x.1.1 (U.ϖ x.1.1) ^ 2 *
      ((U.eta (cP (E := F) x.1.1) (U.ϖ (cP (E := F) x.1.1)))⁻¹ : Λˣ)) * U.var (cP (E := F) x.1.1))) ∧
    (x.1.2 = 4 → U.res (sat x) = U.res (C ((U.eta x.1.1 (U.ϖ x.1.1) : Λ) ^ 2 *
      ((U.eta (cP (E := F) x.1.1) (U.ϖ (cP (E := F) x.1.1)))⁻¹ : Λˣ) ^ 2)))
def SubEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLTwoLevelData F E q N m Λ) (D : Shape F) (κ) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
  (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))) Sa ιP LM χ₀ aM o sat (b n : ℕ)
  (σ : MvPolynomial D.I (Aco E q N m) →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ), U.Ok → D.Ok → U.Lev D.J → FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam →
  U.Ops Y Sa ιP LM χ₀ aM o sat → (∀ s, σ (C s) = C (algebraMap _ Λ s)) → (∀ x, σ (X x) = sat x) → b < 4 * commonResidueDegree F l →
  2 * commonResidueDegree F l * U.Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) →
  letI : Module (MvPolynomial D.I (Aco E q N m)) (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
  IsTorsionSubquotient (MvPolynomial D.I (Aco E q N m)) (l : MvPolynomial D.I (Aco E q N m)) (coh U.Z.a Λ (rationalToAdelicPGL F) n)
    (coh Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
      (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco Coef CongruentIntModPow IsDet1 IsIwahoriCongruenceSubgroup IsLev RunEx UnitaryCohomologyData IsTorsionSubquotient SiegelHeckeSystem coh rationalToAdelicPGL unitaryRationalToAdelic groupRingToCoefficients siegel)
attribute [instance] Coef.cr Coef.aA Coef.aL
def PieceEx : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E E' : Cf l)
  (q N m : ℕ) (Y Yu B X : Finset (Pl F)) (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N) ϖ (a : LocalGlobalTorsion.opI Yu B → OE E) (u : Pl F → OE E)
  (ρb : Pl F → kl l) (w₀ : Pl F) (C : Coef E E' q N m) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2))
  (Z' : SiegelHeckeSystem C.L Y (fun w y => groupRingToCoefficients E' q N m C.L (C.g (c w y))) (LocalGlobalTorsion.opI Yu B) ϖ J) (ψ cyc : LocalGlobalTorsion.RC F C.L) (n b : ℕ) (Js : Finset (Pl F)),
  ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → LargeUnramifiedPrimes.Lrg C₀ l F → 5 ≤ l → (∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w) →
  (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u).Ok → (∀ w : LocalGlobalTorsion.opI Yu B, if w.1 ∈ Yu then a w = u w else rs E (a w) = ρb w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, HasFrm l w m C.L) →
  E ≤ E' → FiniteDimensional ℚ_[l] E' → 0 < m → C.Ok → w₀ ∈ UnitaryTraceFormula.ovP F l →
  (∀ w ∈ X, cP (E := F) w ∈ X ∧ cP (E := F) w ≠ w ∧ w ∉ B) →
  IsLev J ∧ (∀ w ∈ X, IsDet1 w (J w)) ∧ (∀ w ∉ X, w ≠ w₀ → w ≠ cP (E := F) w₀ → J w = DerivedPatching.IwahoriLevelOn Y w) →
  IsIwahoriCongruenceSubgroup w₀ m (J w₀) → IsIwahoriCongruenceSubgroup (cP (E := F) w₀) m (J (cP (E := F) w₀)) →
  (∀ a, ∃ o : OE E', (ψ.η a : C.L) = groupRingToCoefficients E' q N m C.L (algebraMap _ _ o)) →
  (∀ a, ∃ o : OE E', (cyc.η a : C.L) = groupRingToCoefficients E' q N m C.L (algebraMap _ _ o)) →
  (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ ∀ ϖ', TameTaylorWilesSystems.Unif ϖ' → (cyc.loc w ϖ'.val : C.L) = LocalGlobalTorsion.qw w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w m y n → (cyc.loc w y : C.L) * n = 1) →
  (∀ w ∉ X, (w ∉ UnitaryTraceFormula.ovP F l ∨ w ∈ Js) → ψ.Unr w) → (∀ w ∈ X, ∀ y, Valued.v (y - 1) < 1 → ψ.loc w y = 1) →
  (∀ w ∈ UnitaryTraceFormula.ovP F l, w ∉ Js → ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w m y n → (ψ.loc w y : C.L) * n ^ 2 = 1) →
  b < 4 * commonResidueDegree F l → 2 * commonResidueDegree F l * Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) → (∀ w ∈ Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀) →
  Finite (coh Z'.a C.L (rationalToAdelicPGL F) n) →
  DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w))))))
    (coh Z'.a C.L (rationalToAdelicPGL F) n) ≠ ⊥ →
  ∃ pc : LocalGlobalTorsion.Pc (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u) E', pc.IsUnramifiedTwistPiece ρb w₀ X ∧
    (∀ θ R, LocalGlobalTorsion.Adm pc X θ R → LocalGlobalTorsion.IsLimitOfGL4CuspForms ι pc w₀ X θ R) ∧
    ∀ f ∈ RingHom.ker pc.ev, ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e
      fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g)
        (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B)) f) :
        MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) • x = 0
def RunEx2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLTwoLevelData F E q N m Λ) (b n : ℕ), U.Ok → b < 4 * commonResidueDegree F l →
  2 * commonResidueDegree F l * U.Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) → ∃ (R : UnitaryCohomologyData F E q N m) (σ : R.T →+* _), U.Run R σ ∧
    (∀ S₀ : Subring (kl l), (∀ s, U.res (C s) ∈ S₀) → (∀ w, U.res (U.var w) ∈ S₀) → ∀ z, R.res (X z) ∈ S₀) ∧
    letI : Module R.T (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
    IsTorsionSubquotient R.T (l : R.T) (coh U.Z.a Λ (rationalToAdelicPGL F) n) (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ))
      ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.DegreeShiftingLevels
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.DegreeShiftingLevels
export _root_.ArithmeticGroupCohomology.DegreeShiftingLevels (coef_red lam_pow matrix_eq_algebraMap_groupRing)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E E' : Cf l} {q N m : ℕ}
theorem desc (hD : LevelCoefficientDescent) (hL : LargeUnramifiedPrimes.Lrg 5 l F) {Y : Finset (Pl F)} {I : Set (Pl F)} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ}
    (a : I → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c I ϖ) (C : Coef E E' q N m) (hC : C.Ok)
    (J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hT : DerivedPatching.Tm Y c ϖ) (hs : Small Y I J) (hs₁ : Small Y I J₁)
    (h₁ : ∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn Y w)
    (h₂ : ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn Y w))
    (cc : ∀ w : Pl F, Fv w → C.L) (hcc : cc = fun w y => algebraMap (GroupRingModPower E q N m) C.L
      (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m) (c w y))) (Z' : SiegelHeckeSystem C.L Y cc I ϖ J)
    (𝔞 : Ideal (MvPolynomial I (PolarisedDeformation.DiamondGroupRing E q N)))
    (h : ∀ f ∈ 𝔞, ∀ n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w =>
      C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g) f : MvPolynomial I C.L) • x = 0) :
    ∀ j, ∀ f ∈ 𝔞 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1),
      ∀ x ∈ DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E) a) (Z.H (GroupRingModPower E q N m) j), f • x = 0 := by
  subst hcc
  have e1 : (algebraMap (GroupRingModPower E q N m) C.L).comp (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m)) =
      (groupRingToCoefficients E' q N m C.L).comp C.g := RingHom.ext (coef_red hC)
  have e2 : (fun w => C.e (algebraMap (GroupRingModPower E q N m) C.L (algebraMap (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m)
      (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (a w))))) = fun w => C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))) :=
    funext fun w => by rw [coef_red hC]
  refine hD l F (PolarisedDeformation.DiamondGroupRing E q N) (GroupRingModPower E q N m) C.L (kl l) Y c I ϖ J J₁ Z Z' C.e (fun w => algebraMap _ _ (a w)) _ 𝔞 Fact.out hL hT
    hC.fin ⟨m, lam_pow hC⟩ hC.retr hC.nil hs hs₁ h₁ h₂ (matrix_eq_algebraMap_groupRing hC a) fun f hf n hn x hx => ?_
  rw [e1]
  refine h f hf n hn x ?_
  rw [← e2]
  exact hx
theorem ann_of (hD : LevelCoefficientDescent) (hL : LargeUnramifiedPrimes.Lrg 5 l F) {Y Yu B : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ}
    (a : LocalGlobalTorsion.opI Yu B → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (LocalGlobalTorsion.opI Yu B) ϖ) (C : Coef E E' q N m) (hC : C.Ok)
    (J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hT : DerivedPatching.Tm Y c ϖ) (hs : Small Y (LocalGlobalTorsion.opI Yu B) J)
    (hs₁ : Small Y (LocalGlobalTorsion.opI Yu B) J₁) (h₁ : ∀ w ∈ LocalGlobalTorsion.opI Yu B, J₁ w = DerivedPatching.IwahoriLevelOn Y w)
    (h₂ : ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn Y w))
    (Z' : SiegelHeckeSystem C.L Y (fun w y => groupRingToCoefficients E' q N m C.L (C.g (c w y))) (LocalGlobalTorsion.opI Yu B) ϖ J)
    (𝔠 : Ideal (MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} (PolarisedDeformation.DiamondGroupRing E q N)))
    (h : ∀ f ∈ 𝔠, ∀ n ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w =>
      C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n),
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g)
        (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B)) f) :
        MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) • x = 0) :
    𝔠 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1) ≤
      LocalGlobalTorsion.primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) := by
  let ρ : MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} (PolarisedDeformation.DiamondGroupRing E q N) →+* MvPolynomial (LocalGlobalTorsion.opI Yu B) (PolarisedDeformation.DiamondGroupRing E q N) :=
    (rename (Set.inclusion (Set.subset_union_left : {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ⊆ LocalGlobalTorsion.opI Yu B))).toRingHom
  let 𝔟 : Ideal (MvPolynomial (LocalGlobalTorsion.opI Yu B) (PolarisedDeformation.DiamondGroupRing E q N)) := ⨅ n : Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1),
    (Module.annihilator (MvPolynomial (LocalGlobalTorsion.opI Yu B) C.L) (DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom C.e fun w =>
      C.e (groupRingToCoefficients E' q N m C.L (C.g (algebraMap _ _ (a w)))))) (coh Z'.a C.L (rationalToAdelicPGL F) n))).comap
      (MvPolynomial.map ((groupRingToCoefficients E' q N m C.L).comp C.g))
  have hb : 𝔠.map ρ ≤ 𝔟 := Ideal.map_le_iff_le_comap.2 fun f hf => by
    refine Ideal.mem_comap.2 (Ideal.mem_iInf.2 fun n => Ideal.mem_comap.2 (Module.mem_annihilator.2 fun x => ?_))
    exact Subtype.ext (h f hf n (Nat.lt_succ_iff.1 n.2) x.1 x.2)
  have hd := desc hD hL a Z C hC J J₁ hT hs hs₁ h₁ h₂ _ (funext fun w => funext fun y => (coef_red hC _).symm) Z' 𝔟
    fun f hf n hn x hx => by
      have := Module.mem_annihilator.1 (Ideal.mem_comap.1 ((Ideal.mem_iInf.1 hf) ⟨n, Nat.lt_succ_iff.2 hn⟩)) ⟨x, hx⟩
      exact congrArg Subtype.val this
  intro f hf
  have hρ : ρ f ∈ 𝔟 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1) :=
    Ideal.pow_right_mono hb _ (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hf)
  refine Ideal.mem_iInf.2 fun j => Ideal.mem_comap.2 (Module.mem_annihilator.2 fun x => ?_)
  exact Subtype.ext (hd j _ hρ x.1 x.2)
end VH.DegreeShiftingLevels

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VA.SatakePolynomialIdentity
open _root_.ModularityOverCMFields
open _root_.ModularityOverCMFields.SatakePolynomialIdentity


end VA.SatakePolynomialIdentity

open MvPolynomial in
theorem VH.satAlg : VH.SatAlg := by
  intro l _ F _ _ E q N m Λ _ _ U w η' hη hq
  have v0 : Fin.ofNat 3 0 = 0 := rfl
  have v1 : Fin.ofNat 3 1 = 1 := rfl
  have v2 : Fin.ofNat 3 2 = 2 := rfl
  have hw : (η' w (U.ϖ w)).val = ((LocalGlobalTorsion.qw w : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) ^ 2 * C (U.eta w (U.ϖ w) : Λ) := by
    rw [hη w (Or.inl rfl)]; simp
  have hc := hη (cP (E := F) w) (Or.inr rfl)
  have hu : ((LocalGlobalTorsion.qw w : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) ^ 2 *
      (((η' (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) =
      C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) := by
    have h1 := (η' (cP (E := F) w) (U.ϖ (cP (E := F) w))).mul_inv
    rw [hc, hq] at h1
    have h2 : C ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)) : Λ)) *
        C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) = (1 : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) := by
      rw [← C_mul, Units.mul_inv, C_1]
    simp only [C_mul, C_pow, map_natCast] at h1
    linear_combination (C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ)) * h1 -
      ((LocalGlobalTorsion.qw w : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) ^ 2 *
      (((η' (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) * h2
  rw [ModularityOverCMFields.SatakePolynomialIdentity.core (LocalGlobalTorsion.qw w) (U.satakeImage w) (C (U.eta w (U.ϖ w) : Λ))
    (C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ)) (U.var w) (U.var (cP (E := F) w)) _ hu]
  · simp only [LocalGlobalTorsion.P4, Units.val_pow_eq_pow_val, hw]
  all_goals
    simp only [VH.PGLTwoLevelData.satakeImage, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2]
    simp
    try ring


end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco IsLocLev OpsEx Shape UnitaryHeckeSystem iwahoriFourCharacter)
def OpsEx' : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLTwoLevelData F E q N m Λ) (D : Shape F) (κ) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
  (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))), U.Ok → D.Ok → D.Y = U.Y → D.Z = U.ShapePlacesUnramified → D.ϖ = U.ϖ → D.I = U.I4 → U.Lev D.J →
  U.Kap D.J lam κ → FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam →
  (∀ w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧ IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter U.ch w) ∧
    ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h)) →
  ∃ Sa ιP LM χ₀ aM o sat, U.Ops Y Sa ιP LM χ₀ aM o sat
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco seqAt)
namespace UnitaryHeckeDataExistence
open _root_.ArithmeticGroupCohomology.UnitaryHeckeDataExistence
export _root_.ArithmeticGroupCohomology.UnitaryHeckeDataExistence (hpoly_congr hpoly_map)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
theorem union_subset_nonspherical_places (U : PGLTwoLevelData F E q N m Λ) (hU : U.Ok) : U.Y ∪ U.ShapePlacesUnramified ⊆ U.B4 := by
  intro w hw
  have h0 := hU.sub.2.2.1 hU.w0.1
  have h1 := hU.cjB _ h0
  simp only [PGLTwoLevelData.ShapePlacesUnramified, PGLTwoLevelData.B4, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at *
  rcases hw with h | ((⟨h, -⟩ | h) | h | h)
  · exact Or.inl (Or.inl (hU.sub.2.1 h))
  · exact Or.inr h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl (h ▸ h0))
  · exact Or.inl (Or.inl (h ▸ h1))
theorem conj_place_of_mem_nonspherical (U : PGLTwoLevelData F E q N m Λ) (hU : U.Ok) (w : Pl F) (hw : w ∈ U.B4) : cP (E := F) w ∈ U.B4 := by
  simp only [PGLTwoLevelData.B4, Finset.mem_union] at *
  rcases hw with (h | h) | h
  · exact Or.inl (Or.inl (hU.cjB _ h))
  · exact Or.inl (Or.inr (hU.cj U.Xs (by simp) w h).1)
  · exact Or.inr (hU.cj U.Rs (by simp) w h).1
theorem res_satakeImage_mem (U : PGLTwoLevelData F E q N m Λ) (S₀ : Subring (kl l)) (hc : ∀ s, U.res (C s) ∈ S₀) (hv : ∀ w, U.res (U.var w) ∈ S₀)
    (w : Pl F) (i : ℕ) : U.res (U.satakeImage w i) ∈ S₀ := by
  have hvec : ∀ x y z : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ, U.res x ∈ S₀ → U.res y ∈ S₀ → U.res z ∈ S₀ →
      ∀ j : Fin 3, U.res (![x, y, z] j) ∈ S₀ := by
    intro x y z hx hy hz j
    fin_cases j
    · simpa using hx
    · simpa using hy
    · simpa using hz
  have h1 : U.res 1 ∈ S₀ := by simpa using S₀.one_mem
  have hm : ∀ a b, U.res (C a * U.var b) ∈ S₀ := fun a b => by
    rw [map_mul]; exact S₀.mul_mem (hc _) (hv _)
  unfold PGLTwoLevelData.satakeImage
  rw [map_sum]
  refine S₀.sum_mem fun a _ => ?_
  rw [map_sum]
  refine S₀.sum_mem fun b _ => ?_
  split_ifs
  · rw [map_mul, map_mul]
    exact S₀.mul_mem (S₀.mul_mem (hc _) (hvec _ _ _ h1 (hm _ _) (hc _) _)) (hvec _ _ _ h1 (hm _ _) (hc _) _)
  · simp
theorem runEx2_main (hA : ShapeEx) (hB : OpsEx') (hC : SubEx) (hS : SatAlg) : RunEx2 := by
  intro l _ F _ _ E q N m Λ _ _ U b n hU hb hd
  obtain ⟨D, κ, Y, lam, hDok, hDY, hDZ, hDϖ, hDI, hLev, hKap, hFSX, hFSP, hyp454, hker, hchi, hloc⟩ := hA l F E q N m Λ U hU
  obtain ⟨Sa, ιP, LM, χ₀, aM, o, sat, hO⟩ := hB l F E q N m Λ U D κ Y lam hU hDok hDY hDZ hDϖ hDI hLev hKap hFSX hloc
  let σ : MvPolynomial D.I (Aco E q N m) →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ :=
    eval₂Hom (C.comp (algebraMap _ Λ)) sat
  have hσC : ∀ s, σ (C s) = C (algebraMap _ Λ s) := fun s => by simp [σ]
  have hσX : ∀ x, σ (X x) = sat x := fun x => by simp [σ]
  have hIm : ∀ x, x ∈ D.I ↔ x ∈ U.I4 := fun x => by rw [hDI]
  have hseq : ∀ w i (h : (w, i) ∈ D.I), σ (seqAt (D := D) X w i) = sat ⟨(w, i), h⟩ := fun w i h => by
    rw [seqAt, dif_pos h, hσX]
  have hsub := union_subset_nonspherical_places U hU
  refine ⟨⟨D, κ, Y, U.w₀, lam, U.B4, U.res.comp σ⟩, σ, ⟨⟨hDY, hDZ, rfl, hDϖ, rfl, rfl⟩, ?_, hσC, ?_, hchi, ?_, ?_⟩, ?_, ?_⟩
  · intro hs hg hn
    refine { ok := hDok, pos := hU.pos.1, fs := ⟨hFSP, ?_, hU.w0.1⟩, neat := hyp454, at₀ := hKap.w0,
             atc := ⟨hLev.c0, hKap.c0⟩, ker := hker, sub := ⟨?_, ?_, conj_place_of_mem_nonspherical U hU⟩, full := ⟨?_, ?_⟩, resS := hs, resT := ?_, gen := hg, auxiliaryCondition₂ := hn }
    · show U.w₀ ∈ D.Z
      rw [hDZ]; simp [PGLTwoLevelData.ShapePlacesUnramified]
    · show D.Y ∪ D.Z ⊆ U.B4
      rw [hDY, hDZ]; exact hsub
    · exact hU.sub.2.2.1.trans fun w h => Finset.mem_coe.2 (by
        simp only [PGLTwoLevelData.B4, Finset.mem_union]; exact Or.inl (Or.inl (Finset.mem_coe.1 h)))
    · exact fun w hw hc i h1 h4 => (hIm _).2 (Or.inl ⟨hw, hc, h1, h4⟩)
    · intro x hx
      rcases (hIm x).1 hx with h | h
      · exact Or.inl h.1
      · exact Or.inr (by show x.1 ∈ D.Y; rw [hDY]; exact hU.sub.1 h.1)
    · show U.res (σ (C (AdjoinRoot.root _))) = 1
      rw [hσC, hU.root, map_one, map_one]
  · intro w hw hc η' hη
    show (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (seqAt (D := D) X w)).map σ = _
    rw [hpoly_map, ← hS l F E q N m Λ U w η' hη (LatticeHeightProductFormula.absNorm_cPl w)]
    refine hpoly_congr _ _ _ _ fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h0 : (w, 0) ∉ D.I := fun h => by have := (hDok.idx _ h).2.2.1; simp at this
      simp [seqAt, h0]
    · have hm : (w, j) ∈ D.I := (hIm _).2 (Or.inl ⟨hw, hc, hj0, hj⟩)
      rw [hseq w j hm, if_neg (by omega)]
      exact hO.sph ⟨(w, j), hm⟩ hw
  · intro w hw
    have h : (w, 1) ∈ D.I := (hIm _).2 (Or.inr ⟨hw, Or.inl rfl⟩)
    exact ⟨h, (hseq w 1 h).trans (hO.u₁ ⟨(w, 1), h⟩ hw rfl)⟩
  · intro w hw hc h1 h2
    have hi : ∀ i, 1 ≤ i → i ≤ 4 → (w, i) ∈ D.I := fun i a b => (hIm _).2 (Or.inr ⟨hw, Or.inr ⟨hc, h1, h2, a, b⟩⟩)
    refine ⟨hi, ?_, ?_, ?_⟩
    · show U.res (σ _) = _
      rw [hseq w 2 (hi 2 (by norm_num) (by norm_num))]
      exact (hO.u₂ ⟨(w, 2), _⟩ hw hc h1 h2).1 rfl
    · show U.res (σ _) = _
      rw [hseq w 3 (hi 3 (by norm_num) (by norm_num))]
      exact (hO.u₂ ⟨(w, 3), _⟩ hw hc h1 h2).2.1 rfl
    · show U.res (σ _) = _
      rw [hseq w 4 (hi 4 (by norm_num) (by norm_num))]
      exact (hO.u₂ ⟨(w, 4), _⟩ hw hc h1 h2).2.2 rfl
  · intro S₀ hc hv z
    show U.res (σ (X z)) ∈ S₀
    rw [hσX]
    obtain ⟨⟨w, i⟩, hz⟩ := z
    have hm : ∀ a b, U.res (C a * U.var b) ∈ S₀ := fun a b => by
      rw [map_mul]; exact S₀.mul_mem (hc _) (hv _)
    rcases (hIm _).1 hz with h | ⟨hw, h⟩
    · rw [hO.sph ⟨(w, i), hz⟩ h.1]
      exact res_satakeImage_mem U S₀ hc hv _ _
    · by_cases hi : i = 1
      · subst hi
        rw [hO.u₁ ⟨(w, 1), hz⟩ hw rfl]
        exact hm _ _
      · obtain ⟨hcw, h1, h2, a, b⟩ := h.resolve_left hi
        have hu := hO.u₂ ⟨(w, i), hz⟩ hw hcw h1 h2
        have : i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl
        · rw [hu.1 rfl]; exact hc _
        · rw [hu.2.1 rfl]; exact hm _ _
        · rw [hu.2.2 rfl]; exact hc _
  · exact hC l F E q N m Λ U D κ Y lam Sa ιP LM χ₀ aM o sat b n σ hU hDok hLev hFSX hO hσC hσX hb hd
end UnitaryHeckeDataExistence
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
namespace VH
open _root_.ArithmeticGroupCohomology
theorem runEx2_of (hA : ShapeEx) (hB : OpsEx') (hC : SubEx) (hS : SatAlg) : RunEx2 :=
  UnitaryHeckeDataExistence.runEx2_main hA hB hC hS
end VH

end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (residue_congr_of_coe_eq)
structure SubquotientData (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] : Type 1 where
  E : Cf l
  E' : Cf l
  q : ℕ
  N : ℕ
  m : ℕ
  Y : Finset (Pl F)
  Yu : Finset (Pl F)
  B : Finset (Pl F)
  X : Finset (Pl F)
  Js : Finset (Pl F)
  c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N
  ϖ : ∀ w : Pl F, (Fv w)ˣ
  a : LocalGlobalTorsion.opI Yu B → OE E
  u : Pl F → OE E
  ρb : Pl F → kl l
  w₀ : Pl F
  C : Coef E E' q N m
  J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)
  Z' : SiegelHeckeSystem C.L Y (fun w y => groupRingToCoefficients E' q N m C.L (C.g (c w y))) (LocalGlobalTorsion.opI Yu B) ϖ J
  ψ : LocalGlobalTorsion.RC F C.L
  cyc : LocalGlobalTorsion.RC F C.L
  n : ℕ
  b : ℕ
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]
abbrev SubquotientData.D (P : SubquotientData l F) : LocalGlobalTorsion.PGL2HeckeData F P.E := LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug P.E P.q P.N) P.Y P.Yu P.B P.c P.ϖ P.u
abbrev SubquotientData.TT (P : SubquotientData l F) : Type := MvPolynomial (LocalGlobalTorsion.opI P.Yu P.B) P.C.L
abbrev SubquotientData.rd (P : SubquotientData l F) : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N →+* P.C.L := groupRingToCoefficients P.E' P.q P.N P.m P.C.L
abbrev SubquotientData.res (P : SubquotientData l F) : P.TT →+* kl l :=
  eval₂Hom P.C.e fun w => P.C.e (groupRingToCoefficients P.E' P.q P.N P.m P.C.L (P.C.g (algebraMap _ _ (P.a w))))
abbrev SubquotientData.H (P : SubquotientData l F) : ModuleCat P.TT := coh P.Z'.a P.C.L (rationalToAdelicPGL F) P.n
abbrev SubquotientData.ResidualPrimaryPartUnramified (P : SubquotientData l F) : Submodule P.TT P.H := DerivedPatching.PrimaryPart (RingHom.ker P.res) P.H
abbrev SubquotientData.G₀ (P : SubquotientData l F) : Set (Pl F) := {w : Pl F | w ∉ P.B ∧ cP (E := F) w ≠ w}
abbrev SubquotientData.T' (P : SubquotientData l F) : Type := MvPolynomial P.G₀ (PolarisedDeformation.DiamondGroupRing P.E' P.q P.N)
def SubquotientData.inc (P : SubquotientData l F) : P.G₀ → LocalGlobalTorsion.opI P.Yu P.B := Set.inclusion Set.subset_union_left
def SubquotientData.i (P : SubquotientData l F) : P.T' →+* P.TT := (MvPolynomial.map P.rd).comp (rename P.inc).toRingHom
structure SubquotientData.Ok (P : SubquotientData l F) : Prop where
  l5 : 5 ≤ l
  spl : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w
  dok : P.D.Ok
  aw : ∀ w : LocalGlobalTorsion.opI P.Yu P.B, if w.1 ∈ P.Yu then P.a w = P.u w else rs P.E (P.a w) = P.ρb w.1
  frm : ∀ w ∈ UnitaryTraceFormula.ovP F l, HasFrm l w P.m P.C.L
  le : P.E ≤ P.E'
  fd : FiniteDimensional ℚ_[l] P.E'
  pos : 0 < P.m
  coefficientSubquotientHypotheses : P.C.Ok
  w0 : P.w₀ ∈ UnitaryTraceFormula.ovP F l
  xs : ∀ w ∈ P.X, cP (E := F) w ∈ P.X ∧ cP (E := F) w ≠ w ∧ w ∉ P.B
  lev : IsLev P.J ∧ (∀ w ∈ P.X, IsDet1 w (P.J w)) ∧
    (∀ w ∉ P.X, w ≠ P.w₀ → w ≠ cP (E := F) P.w₀ → P.J w = DerivedPatching.IwahoriLevelOn P.Y w)
  j0 : IsIwahoriCongruenceSubgroup P.w₀ P.m (P.J P.w₀)
  j1 : IsIwahoriCongruenceSubgroup (cP (E := F) P.w₀) P.m (P.J (cP (E := F) P.w₀))
  subquotientCharValueIntegral : ∀ a, ∃ o : OE P.E', (P.ψ.η a : P.C.L) = P.rd (algebraMap _ _ o)
  cyclotomicValueIntegral : ∀ a, ∃ o : OE P.E', (P.cyc.η a : P.C.L) = P.rd (algebraMap _ _ o)
  cu : ∀ w ∉ UnitaryTraceFormula.ovP F l, P.cyc.Unr w ∧ ∀ ϖ', TameTaylorWilesSystems.Unif ϖ' → (P.cyc.loc w ϖ'.val : P.C.L) = LocalGlobalTorsion.qw w
  cl : ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w P.m y n → (P.cyc.loc w y : P.C.L) * n = 1
  pu : ∀ w ∉ P.X, (w ∉ UnitaryTraceFormula.ovP F l ∨ w ∈ P.Js) → P.ψ.Unr w
  px : ∀ w ∈ P.X, ∀ y, Valued.v (y - 1) < 1 → P.ψ.loc w y = 1
  pl : ∀ w ∈ UnitaryTraceFormula.ovP F l, w ∉ P.Js → ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w P.m y n → (P.ψ.loc w y : P.C.L) * n ^ 2 = 1
  js : ∀ w ∈ P.Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ P.Js ∧ w ≠ P.w₀
  fin : Finite P.H
  ne : P.ResidualPrimaryPartUnramified ≠ ⊥
variable {P : SubquotientData l F}
theorem i_C (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) : P.i (C s) = C (P.rd s) := by simp [SubquotientData.i]
theorem i_X (w : P.G₀) : P.i (X w) = X (P.inc w) := by simp [SubquotientData.i]
theorem res_C (x : P.C.L) : P.res (C x) = P.C.e x := by simp
theorem embed_reduction_eq_residue_aug (hP : P.Ok) (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) : P.C.e (P.rd s) = rs P.E' (PolarisedDeformation.aug P.E' P.q P.N s) := hP.coefficientSubquotientHypotheses.res s
theorem e_reduce_g_eq_residue_aug (hP : P.Ok) (s : PolarisedDeformation.DiamondGroupRing P.E P.q P.N) : P.C.e (P.rd (P.C.g s)) = rs P.E (PolarisedDeformation.aug P.E P.q P.N s) := by
  rw [embed_reduction_eq_residue_aug hP]
  exact (residue_congr_of_coe_eq (hP.coefficientSubquotientHypotheses.aug s).symm).symm
theorem e_reduce_g_algebraMap (hP : P.Ok) (o : OE P.E) : P.C.e (P.rd (P.C.g (algebraMap _ _ o))) = rs P.E o := by
  rw [e_reduce_g_eq_residue_aug hP, AlgHom.commutes]; rfl
theorem res_X (hP : P.Ok) (w : LocalGlobalTorsion.opI P.Yu P.B) : P.res (X w) = rs P.E (P.a w) := by
  simpa using e_reduce_g_algebraMap hP (P.a w)
theorem res_i (hP : P.Ok) : P.res.comp P.i = (rs P.E').comp (eval₂Hom (PolarisedDeformation.aug P.E' P.q P.N).toRingHom
    fun w => PolarisedDeformation.aug P.E' P.q P.N (P.C.g (algebraMap _ _ (P.a (P.inc w))))) := by
  refine MvPolynomial.ringHom_ext (fun s => ?_) fun w => ?_
  · simp only [RingHom.comp_apply, i_C, res_C, embed_reduction_eq_residue_aug hP, eval₂Hom_C]; rfl
  · simp only [RingHom.comp_apply, i_X, eval₂Hom_X']
    simp only [← embed_reduction_eq_residue_aug hP]
end VH.IwahoriHeckeIsoLemmas

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (exists_pow_smul_primary_eq_zero rcMap rcMap_loc rsd_iff_residue_eq)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]
structure Tq (P : SubquotientData l F) : Type 1 where
  A : CompleteNoetherianLocalAlgebra P.E'
  ev : P.T' →ₐ[OE P.E'] A.R
  ρ : A.R →+* AddMonoid.End P.ResidualPrimaryPartUnramified
  φ : P.C.L →+* A.R
structure Tq.Ok {P : SubquotientData l F} (Q : Tq P) : Prop where
  fin : Finite Q.A.R
  sur : Function.Surjective Q.ev
  inj : Function.Injective Q.ρ
  act : ∀ t y, Q.ρ (Q.ev t) y = P.i t • y
  residueDatum : ∀ t, LocalGlobalTorsion.Rsd Q.A (Q.ev t) (P.res (P.i t))
  φr : ∀ s, Q.φ (P.rd s) = Q.ev (C s)
variable {P : SubquotientData l F}
theorem exists_res_eq_residue (hP : P.Ok) (t : P.T') : ∃ o, P.res (P.i t) = rs P.E' o :=
  ⟨_, RingHom.congr_fun (res_i hP) t⟩
theorem exists_pow_smul_eq_zero_of_res_eq_zero (hfin : Finite P.ResidualPrimaryPartUnramified) (t : P.TT) (ht : P.res t = 0) : ∃ k : ℕ, ∀ y : P.ResidualPrimaryPartUnramified, t ^ k • y = 0 :=
  exists_pow_smul_primary_eq_zero (H := P.H) (𝔪 := RingHom.ker P.res) (RingHom.mem_ker.2 ht)
theorem finite_module_of_ok (hP : P.Ok) : Finite P.ResidualPrimaryPartUnramified := by
  have := hP.fin
  exact Subtype.finite
theorem exists_finite_faithful_quotient_ring (hT : LocalHeckeRingExists) (hP : P.Ok) (M : Type) [AddCommGroup M] [Module P.TT M] (h1 : Finite M) (h2 : Nontrivial M)
    (h3 : ∀ t : P.TT, P.res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) :
    ∃ (A : CompleteNoetherianLocalAlgebra P.E') (ev : P.T' →ₐ[OE P.E'] A.R) (ρ : A.R →+* AddMonoid.End M),
    Finite A.R ∧ Function.Surjective ev ∧ Function.Injective ρ ∧ (∀ t y, ρ (ev t) y = P.i t • y) ∧
      ∀ t, LocalGlobalTorsion.Rsd A (ev t) (P.res (P.i t)) := by
  have a1 := hT l P.E' P.T' P.TT M P.i P.res h1 h2 (fun o => ?_) (fun t => ?_) h3
  rotate_left
  · rw [MvPolynomial.algebraMap_apply, i_C, res_C, embed_reduction_eq_residue_aug hP, AlgHom.commutes]; rfl
  · exact exists_res_eq_residue hP t
  obtain ⟨A, ev, ρ, x1, x2, x3, x4, x5⟩ := a1
  exact ⟨A, ev, ρ, x1, x2, x3, x4, x5⟩
theorem exists_finite_faithful_hecke_quotient (hT : LocalHeckeRingExists) (hP : P.Ok) : ∃ (A : CompleteNoetherianLocalAlgebra P.E') (ev : P.T' →ₐ[OE P.E'] A.R) (ρ : A.R →+* AddMonoid.End P.ResidualPrimaryPartUnramified),
    Finite A.R ∧ Function.Surjective ev ∧ Function.Injective ρ ∧ (∀ t y, ρ (ev t) y = P.i t • y) ∧
      ∀ t, LocalGlobalTorsion.Rsd A (ev t) (P.res (P.i t)) := by
  have h1 := finite_module_of_ok hP
  have h2 : Nontrivial P.ResidualPrimaryPartUnramified := Submodule.nontrivial_iff_ne_bot.2 hP.ne
  exact exists_finite_faithful_quotient_ring hT hP P.ResidualPrimaryPartUnramified h1 h2 (exists_pow_smul_eq_zero_of_res_eq_zero h1)
theorem exists_hecke_quotient_ok (hT : LocalHeckeRingExists) (hP : P.Ok) : ∃ Q : Tq P, Q.Ok := by
  obtain ⟨A, ev, ρ, f1, f2, f3, f4, f5⟩ := exists_finite_faithful_hecke_quotient hT hP
  have hs : Function.Surjective P.rd := hP.coefficientSubquotientHypotheses.onto
  have hk : RingHom.ker P.rd ≤ RingHom.ker (ev.toRingHom.comp (C : _ →+* P.T')) := fun s hs' => by
    have h0 : P.rd s = 0 := hs'
    show ev (C s) = 0
    apply f3
    rw [map_zero]
    refine AddMonoidHom.ext fun y => ?_
    have h1 := f4 (C s) y
    rw [i_C, h0, C_0, zero_smul] at h1
    exact h1
  exact ⟨⟨A, ev, ρ, RingHom.liftOfSurjective P.rd hs ⟨_, hk⟩⟩, f1, f2, f3, f4, f5, fun s =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
variable {Q : Tq P}
theorem φ_act (hP : P.Ok) (hQ : Q.Ok) (x : P.C.L) (y : P.ResidualPrimaryPartUnramified) : Q.ρ (Q.φ x) y = (C x : P.TT) • y := by
  obtain ⟨s, rfl⟩ := hP.coefficientSubquotientHypotheses.onto x
  show Q.ρ (Q.φ (P.rd s)) y = (C (P.rd s) : P.TT) • y
  rw [hQ.φr, hQ.act, i_C]
theorem φ_alg (hQ : Q.Ok) (o : OE P.E') : Q.φ (P.rd (algebraMap _ _ o)) = algebraMap _ Q.A.R o := by
  rw [hQ.φr, ← MvPolynomial.algebraMap_apply, AlgHom.commutes]
theorem φ_res (hP : P.Ok) (hQ : Q.Ok) (x : P.C.L) : LocalLiftingRing.A.rr Q.A (Q.φ x) = P.C.e x := by
  obtain ⟨s, rfl⟩ := hP.coefficientSubquotientHypotheses.onto x
  show LocalLiftingRing.A.rr Q.A (Q.φ (P.rd s)) = P.C.e (P.rd s)
  rw [hQ.φr, rsd_iff_residue_eq.1 (hQ.residueDatum (C s)), i_C, res_C]
def Tq.pc (Q : Tq P) : LocalGlobalTorsion.Pc P.D P.E' := ⟨Q.A, Q.ev.toRingHom.comp (MvPolynomial.map P.C.g), rcMap Q.φ P.ψ⟩
theorem t_eq (w : Pl F) (h : w ∉ P.B ∧ cP (E := F) w ≠ w) : P.D.t w = (X ⟨w, h⟩ : MvPolynomial _ _) := dif_pos h
theorem piece_heckeOperator_eq (w : Pl F) (h : w ∉ P.B ∧ cP (E := F) w ≠ w) : Q.pc.ev (P.D.t w) = Q.ev (X ⟨w, h⟩) := by
  rw [t_eq w h]
  show Q.ev (MvPolynomial.map P.C.g (X _)) = _
  rw [map_X]
theorem piece_eval_C (z : PolarisedDeformation.DiamondGroupRing P.E P.q P.N) : Q.pc.ev (C z : MvPolynomial _ _) = Q.ev (C (P.C.g z)) := by
  show Q.ev (MvPolynomial.map P.C.g (C z)) = _
  rw [map_C]
theorem piece_eval_algebraMap (hP : P.Ok) (o : OE P.E) (o' : OE P.E') (h : (o : Ql l) = o') :
    Q.pc.ev (algebraMap _ _ o) = algebraMap _ _ o' := by
  have e : (algebraMap (OE P.E) P.D.T₀ o) = (C (algebraMap _ _ o) : MvPolynomial _ _) := rfl
  rw [e, piece_eval_C, hP.coefficientSubquotientHypotheses.oo o o' h, ← MvPolynomial.algebraMap_apply, AlgHom.commutes]
  rfl
theorem sq_of_nrm {A : Type} [CommRing A] {a b n : A} (h1 : a * n = 1) (h2 : b * n ^ 2 = 1) : b = a ^ 2 := by
  linear_combination (-(b * (a * n + 1))) * h1 + a ^ 2 * h2
theorem exists_loc_eq_cyc_pow_on_units (hP : P.Ok) (hRm : ResMap) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) :
    ∃ k ≤ 2, ∀ y, Valued.v y = 1 → (rcMap Q.φ P.ψ).loc w y = (rcMap Q.φ P.cyc).loc w y ^ k := by
  have hl : Nat.Prime l := Fact.out
  have hX : w ∉ P.X := fun h => (hP.xs w h).2.2 (hP.dok.sub.2.2 hw)
  by_cases hJ : w ∈ P.Js
  · refine ⟨0, by norm_num, fun y hy => ?_⟩
    rw [rcMap_loc, hP.pu w hX (Or.inr hJ) y hy, map_one, pow_zero]
  · refine ⟨2, le_rfl, fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := (hRm F w l P.m hl (hP.spl w hw).1).2.2.2.1 y (le_of_eq hy)
    have key := sq_of_nrm (hP.cl w hw y n hy hn) (hP.pl w hw hJ y n hy hn)
    rw [rcMap_loc, rcMap_loc, ← map_pow]
    exact congrArg _ (Units.ext (by simpa using key))
theorem piece_ok_of_resMap (hP : P.Ok) (hQ : Q.Ok) (hRm : ResMap) : Q.pc.IsUnramifiedTwistPiece P.ρb P.w₀ P.X := by
  have hdk := hP.dok
  refine ⟨hQ.fin, piece_eval_algebraMap hP, ?_, ?_, ?_, ?_, rcMap Q.φ P.cyc, fun a => ?_, fun w hw => ⟨fun y hy => ?_, ?_⟩,
    fun w hw _ _ => exists_loc_eq_cyc_pow_on_units hP hRm hw⟩
  · intro w hw hc
    have hB : w ∉ P.B := hw
    rw [piece_heckeOperator_eq w ⟨hB, hc⟩]
    have h1 := hQ.residueDatum (X ⟨w, hB, hc⟩)
    rw [i_X, res_X hP] at h1
    have hY : (P.inc ⟨w, hB, hc⟩).1 ∉ P.Yu := fun h => hB (hdk.sub.2.1 (hdk.sub.1 h))
    have h2 := hP.aw (P.inc ⟨w, hB, hc⟩)
    rw [if_neg hY] at h2
    rw [h2] at h1
    exact h1
  · intro (z : PolarisedDeformation.DiamondGroupRing P.E P.q P.N)
    have h1 := hQ.residueDatum (C (P.C.g z))
    rw [i_C, res_C, e_reduce_g_eq_residue_aug hP] at h1
    show LocalGlobalTorsion.Rsd Q.A (Q.ev (MvPolynomial.map P.C.g (C z))) (rs P.E (PolarisedDeformation.aug P.E P.q P.N z))
    rw [map_C]
    exact h1
  · intro a
    obtain ⟨o, ho⟩ := hP.subquotientCharValueIntegral a
    refine ⟨o, ?_⟩
    show Q.φ (P.ψ.η a : P.C.L) = _
    rw [ho, φ_alg hQ]
    rfl
  · intro w hX hl y hy
    show (rcMap Q.φ P.ψ).loc w y = 1
    rw [rcMap_loc, hP.pu w hX (Or.inl hl) y hy, map_one]
  · obtain ⟨o, ho⟩ := hP.cyclotomicValueIntegral a
    refine ⟨o, ?_⟩
    show Q.φ (P.cyc.η a : P.C.L) = _
    rw [ho, φ_alg hQ]
    rfl
  · show (rcMap Q.φ P.cyc).loc w y = 1
    rw [rcMap_loc, (hP.cu w hw).1 y hy, map_one]
  · have e : (((rcMap Q.φ P.cyc).loc w (P.ϖ w) : Q.A.Rˣ) : Q.A.R) = Q.φ (P.cyc.loc w (P.ϖ w) : P.C.L) :=
      congrArg Units.val (rcMap_loc Q.φ P.cyc w _)
    refine e.trans ?_
    rw [(hP.cu w hw).2 (P.ϖ w) (hdk.unif w), map_natCast]
    rfl
theorem smul_eq_zero_of_piece_eval_eq_zero (hQ : Q.Ok) (f : MvPolynomial P.G₀ (PolarisedDeformation.DiamondGroupRing P.E P.q P.N)) (hf : Q.pc.ev f = 0) (x : P.H) (hx : x ∈ P.ResidualPrimaryPartUnramified) :
    (MvPolynomial.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp P.C.g) (rename P.inc f) : P.TT) • x = 0 := by
  have h1 : Q.ev (MvPolynomial.map P.C.g f) = 0 := hf
  have h2 := hQ.act (MvPolynomial.map P.C.g f) ⟨x, hx⟩
  rw [h1, map_zero] at h2
  have h3 : P.i (MvPolynomial.map P.C.g f) = MvPolynomial.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp P.C.g) (rename P.inc f) := by
    show MvPolynomial.map P.rd (rename P.inc (MvPolynomial.map P.C.g f)) = _
    rw [← MvPolynomial.map_rename, MvPolynomial.map_map]
  rw [h3] at h2
  have h4 : (MvPolynomial.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp P.C.g) (rename P.inc f) : P.TT) • (⟨x, hx⟩ : P.ResidualPrimaryPartUnramified) = 0 := h2.symm
  exact congrArg Subtype.val h4
end VH.IwahoriHeckeIsoLemmas

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (inv_sq_aux rcMap rcMap_loc rcT rcT_loc_eq_mul_inv_sq tame_g v_one_close)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
def SubquotientData.U (P : SubquotientData l F) (θ : LocalGlobalTorsion.RC F (OE P.E')) (R : Finset (Pl F)) : PGLTwoLevelData F P.E' P.q P.N P.m P.C.L where
  Y := P.Y
  Yu := P.Yu
  Xs := P.X
  Rs := R
  B := P.B
  Js := P.Js
  w₀ := P.w₀
  c := fun w y => P.C.g (P.c w y)
  ϖ := P.ϖ
  J := P.J
  Z := P.Z'
  ψ := rcT P.ψ P.cyc
  θ := θ
  res := P.res
theorem d0 {w : Pl F} (hw : w ∈ P.Y) : P.D.d w 0 = P.c w := by
  show (if w ∈ P.Y then ![P.c w, fun y => P.c w y⁻¹] else 1) 0 = _
  rw [if_pos hw]; rfl
theorem d1 {w : Pl F} (hw : w ∈ P.Y) : P.D.d w 1 = fun y => P.c w y⁻¹ := by
  show (if w ∈ P.Y then ![P.c w, fun y => P.c w y⁻¹] else 1) 1 = _
  rw [if_pos hw]; rfl
theorem u_psi (hP : P.Ok) (hRm : ResMap) {θ R} : (∀ w ∉ P.X, w ∉ P.Js → (P.U θ R).ψ.Unr w) ∧
    (∀ w ∈ P.X, ∀ y, Valued.v (y - 1) < 1 → (P.U θ R).ψ.loc w y = 1) ∧
    ∀ w ∈ P.Js, ∀ y (n : ℤ), Valued.v y = 1 → IsNormCongruent l w P.m y n → ((P.U θ R).ψ.loc w y : P.C.L) = (n : P.C.L) ^ 2 := by
  have hsub := hP.dok.sub
  have hl : Nat.Prime l := Fact.out
  refine ⟨fun w hX hJ y hy => ?_, fun w hX y hy => ?_, fun w hJ y n hy hc => ?_⟩
  · show (rcT P.ψ P.cyc).loc w y = 1
    rw [rcT_loc_eq_mul_inv_sq]
    by_cases ho : w ∈ UnitaryTraceFormula.ovP F l
    · obtain ⟨n, hn⟩ := (hRm F w l P.m hl (hP.spl w ho).1).2.2.2.1 y (le_of_eq hy)
      apply Units.ext
      rw [Units.val_mul, inv_sq_aux _ _ (hP.cl w ho y n hy hn)]
      simpa using hP.pl w ho hJ y n hy hn
    · rw [hP.pu w hX (Or.inl ho) y hy, (hP.cu w ho).1 y hy]
      simp
  · show (rcT P.ψ P.cyc).loc w y = 1
    have ho : w ∉ UnitaryTraceFormula.ovP F l := fun h => (hP.xs w hX).2.2 (hsub.2.2 h)
    rw [rcT_loc_eq_mul_inv_sq, hP.px w hX y hy, (hP.cu w ho).1 y (v_one_close hy)]
    simp
  · show (((rcT P.ψ P.cyc).loc w y : (P.C.L)ˣ) : P.C.L) = _
    have ho := (hP.js w hJ).1
    have hX : w ∉ P.X := fun h => (hP.xs w h).2.2 (hsub.2.2 ho)
    rw [rcT_loc_eq_mul_inv_sq, hP.pu w hX (Or.inr hJ) y hy, one_mul, inv_sq_aux _ _ (hP.cl w ho y n hy hc)]
theorem ok_of_admissible (hP : P.Ok) (hRm : ResMap) {c : LocalGlobalTorsion.Pc P.D P.E'} {θ R} (hA : LocalGlobalTorsion.Adm c P.X θ R) : (P.U θ R).Ok := by
  have hd := hP.dok
  refine ⟨⟨hP.pos, hP.l5⟩, hP.spl, hP.coefficientSubquotientHypotheses.root, hP.coefficientSubquotientHypotheses.onto, ⟨hd.sub.1, hd.sub.2.1, hd.sub.2.2, ?_, ?_⟩, ?_, hd.cj.1,
    ⟨fun w hw => ?_, hd.unif⟩, ⟨hP.w0, hP.j0, hP.j1⟩, hP.lev, hP.js, u_psi hP hRm, ⟨hA.tame, hA.unr⟩, ?_, hP.frm⟩
  · exact Finset.disjoint_left.2 fun w h => (hP.xs w h).2.2
  · exact Finset.disjoint_left.2 fun w h h' => (hA.cj w h').2.2.2 h
  · intro s hs w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact hd.cj.2 w hw
    · exact ⟨(hP.xs w hw).1, (hP.xs w hw).2.1, fun h => (hP.xs w hw).2.2 (hd.sub.2.2 h)⟩
    · exact ⟨(hA.cj w hw).1, (hA.cj w hw).2.1, (hA.cj w hw).2.2.1⟩
  · have h : TameTaylorWilesSystems.IsTameChar w (P.c w) := by
      have h0 := hd.tame w 0
      rw [d0 hw] at h0
      exact h0
    exact tame_g P.C.g h
  · intro w hw y hy
    show P.res (C (P.rd (P.C.g (P.c w y)))) = 1
    rw [res_C, e_reduce_g_eq_residue_aug hP]
    have h := hd.one w 0 y hy
    rw [d0 hw] at h
    exact h
def SubquotientData.eL (P : SubquotientData l F) (θ : LocalGlobalTorsion.RC F (OE P.E')) (v : Pl F) (y : Fv v) : (P.C.L)ˣ :=
  P.ψ.loc v y * Units.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp (algebraMap (OE P.E') _)).toMonoidHom (θ.loc v y)
theorem eta_q (hP : P.Ok) {θ R} {v : Pl F} (hv : v ∉ UnitaryTraceFormula.ovP F l) :
    (LocalGlobalTorsion.qw v : P.C.L) ^ 2 * ((P.U θ R).eta v (P.ϖ v) : (P.C.L)ˣ) = P.eL θ v (P.ϖ v) := by
  have hq := (hP.cu v hv).2 (P.ϖ v) (hP.dok.unif v)
  have h2 : (LocalGlobalTorsion.qw v : P.C.L) ^ 2 * (((P.cyc.loc v (P.ϖ v) ^ 2)⁻¹ : (P.C.L)ˣ) : P.C.L) = 1 := by
    rw [← hq, ← Units.val_pow_eq_pow_val, Units.mul_inv]
  show (LocalGlobalTorsion.qw v : P.C.L) ^ 2 * (((rcT P.ψ P.cyc).loc v (P.ϖ v) * Units.map _ (θ.loc v (P.ϖ v)) : (P.C.L)ˣ) : P.C.L) = _
  rw [rcT_loc_eq_mul_inv_sq]
  simp only [SubquotientData.eL, Units.val_mul]
  linear_combination ((P.ψ.loc v (P.ϖ v) : (P.C.L)ˣ) : P.C.L) * (Units.map ((groupRingToCoefficients P.E' P.q P.N P.m P.C.L).comp (algebraMap (OE P.E') _)).toMonoidHom (θ.loc v (P.ϖ v)) : (P.C.L)ˣ) * h2
theorem piece_eta_eq_map (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (v : Pl F) (y : Fv v) :
    Q.pc.eta θ v y = Units.map Q.φ.toMonoidHom (P.eL θ v y) := by
  apply Units.ext
  show (((rcMap Q.φ P.ψ).loc v y * Units.map (algebraMap (OE P.E') Q.A.R).toMonoidHom (θ.loc v y) : Q.A.Rˣ) : Q.A.R) = _
  rw [rcMap_loc]
  show Q.φ (P.ψ.loc v y : P.C.L) * algebraMap _ Q.A.R (θ.loc v y : OE P.E') =
    Q.φ ((P.ψ.loc v y : P.C.L) * P.rd (algebraMap _ _ (θ.loc v y : OE P.E')))
  rw [map_mul, φ_alg hQ]
end VH.IwahoriHeckeIsoLemmas

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (CompatiblePairsSubring cc p4_map rsd_iff_residue_eq)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
def Tq.iS (Q : Tq P) (hP : P.Ok) (hQ : Q.Ok) : P.C.L →+* CompatiblePairsSubring Q.ρ P.res :=
  (Q.φ.prod (C : P.C.L →+* P.TT)).codRestrict _ fun x => ⟨fun y => φ_act hP hQ x y, by
    show LocalLiftingRing.A.rr Q.A (Q.φ x) = P.res (C x)
    rw [φ_res hP hQ, res_C]⟩
def Tq.aS (Q : Tq P) (hQ : Q.Ok) (v : Pl F) : CompatiblePairsSubring Q.ρ P.res :=
  if h : v ∉ P.B ∧ cP (E := F) v ≠ v then ⟨(Q.ev (X ⟨v, h⟩), X (P.inc ⟨v, h⟩)), fun y => by
    show Q.ρ (Q.ev (X ⟨v, h⟩)) y = _
    rw [hQ.act, i_X], by
    show LocalLiftingRing.A.rr Q.A (Q.ev (X ⟨v, h⟩)) = _
    rw [rsd_iff_residue_eq.1 (hQ.residueDatum _), i_X]⟩ else 0
abbrev Tq.fS (Q : Tq P) : CompatiblePairsSubring Q.ρ P.res →+* Q.A.R := (RingHom.fst _ _).comp (CompatiblePairsSubring Q.ρ P.res).subtype
abbrev Tq.sS (Q : Tq P) : CompatiblePairsSubring Q.ρ P.res →+* P.TT := (RingHom.snd _ _).comp (CompatiblePairsSubring Q.ρ P.res).subtype
def Tq.PS (Q : Tq P) (hP : P.Ok) (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (w : Pl F) : Polynomial (CompatiblePairsSubring Q.ρ P.res) :=
  LocalGlobalTorsion.P4 P.ϖ (Q.aS hQ) (fun v y => Units.map (Q.iS hP hQ).toMonoidHom (P.eL θ v y)) w
theorem ps_fst (hP : P.Ok) (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (w : Pl F) :
    (Q.PS hP hQ θ w).map Q.fS = Q.pc.P4 θ w := by
  rw [Tq.PS, p4_map]
  have h1 : (fun v => Q.fS (Q.aS hQ v)) = fun v => Q.pc.ev (P.D.t v) := by
    funext v
    by_cases h : v ∉ P.B ∧ cP (E := F) v ≠ v
    · rw [piece_heckeOperator_eq v h, Tq.aS, dif_pos h]; rfl
    · have e : P.D.t v = 0 := dif_neg h
      rw [e, map_zero, Tq.aS, dif_neg h, map_zero]
      rfl
  have h2 : (fun (v : Pl F) (y : Fv v) => Units.map Q.fS.toMonoidHom (Units.map (Q.iS hP hQ).toMonoidHom (P.eL θ v y))) =
      Q.pc.eta θ := by
    funext v y
    rw [piece_eta_eq_map hQ]
    apply Units.ext
    rfl
  rw [h1, h2]
  rfl
theorem ps_snd (hP : P.Ok) (hQ : Q.Ok) (θ : LocalGlobalTorsion.RC F (OE P.E')) (R : Finset (Pl F)) (w : Pl F)
    (h : w ∉ P.B ∧ cP (E := F) w ≠ w) (h' : cP (E := F) w ∉ P.B ∧ cP (E := F) (cP (E := F) w) ≠ cP (E := F) w) :
    (Q.PS hP hQ θ w).map Q.sS = LocalGlobalTorsion.P4 P.ϖ (P.U θ R).var (fun v y => Units.map (C : P.C.L →+* P.TT).toMonoidHom (P.eL θ v y)) w := by
  have e : ∀ v (hv : v ∉ P.B ∧ cP (E := F) v ≠ v), Q.sS (Q.aS hQ v) = (P.U θ R).var v := fun v hv => by
    have hm : v ∈ LocalGlobalTorsion.opI (P.U θ R).Yu (P.U θ R).B := Or.inl hv
    have e1 : (P.U θ R).var v = X ⟨v, hm⟩ := dif_pos hm
    rw [e1, Tq.aS, dif_pos hv]
    rfl
  rw [Tq.PS, p4_map]
  simp only [LocalGlobalTorsion.P4, e w h, e _ h']
  rfl
theorem coeff_map_mem_closedPair (p : Polynomial (CompatiblePairsSubring Q.ρ P.res)) (k : ℕ) :
    ((p.map Q.fS).coeff k, (p.map Q.sS).coeff k) ∈ CompatiblePairsSubring Q.ρ P.res := by
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact (p.coeff k).2
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
theorem good (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) {w : Pl F} (hw : w ∉ Rn.B) :
    w ∉ P.B ∧ cP (E := F) w ∉ P.B ∧ w ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∉ UnitaryTraceFormula.ovP F l := by
  have h1 : w ∉ P.B := fun h => hw (by
    rw [hRun.eqs.2.2.1]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have h2 : cP (E := F) w ∉ P.B := fun h => h1 (by
    have := hP.dok.cj.1 _ h
    rwa [cc] at this)
  exact ⟨h1, h2, fun h => h1 (hP.dok.sub.2.2 h), fun h => h2 (hP.dok.sub.2.2 h)⟩
theorem pair (hP : P.Ok) (hQ : Q.Ok) (hRun : (P.U θ R).Run Rn σ) {w : Pl F} (hw : w ∉ Rn.B) (hc : cP (E := F) w ≠ w) (k : ℕ) :
    (∀ y, Q.ρ ((Q.pc.P4 θ w).coeff k) y = ((Rn.hp w).map σ).coeff k • y) ∧
      LocalLiftingRing.A.rr Q.A ((Q.pc.P4 θ w).coeff k) = P.res (((Rn.hp w).map σ).coeff k) := by
  obtain ⟨h1, h2, h3, h4⟩ := good hP hRun hw
  have hs := hRun.sph w hw hc (fun v y => Units.map (C : P.C.L →+* P.TT).toMonoidHom (P.eL θ v y)) (fun v hv => by
    have hvo : v ∉ UnitaryTraceFormula.ovP F l := by rcases hv with rfl | rfl <;> assumption
    show C (P.eL θ v (P.ϖ v) : P.C.L) = _
    rw [← eta_q hP hvo]
    rfl)
  have hcc : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by
    rw [cc]; exact hc.symm
  have e2 : (Rn.hp w).map σ = (Q.PS hP hQ θ w).map Q.sS := hs.trans (ps_snd hP hQ θ R w ⟨h1, hc⟩ ⟨h2, hcc⟩).symm
  have e3 : (Q.pc.P4 θ w).coeff k = ((Q.PS hP hQ θ w).map Q.fS).coeff k :=
    congrArg (fun p => Polynomial.coeff p k) (ps_fst hP hQ θ w).symm
  have h := coeff_map_mem_closedPair (Q := Q) (Q.PS hP hQ θ w) k
  rw [e2]
  exact ⟨fun y => (congrArg (fun a => Q.ρ a y) e3).trans (h.1 y), (congrArg (LocalLiftingRing.A.rr Q.A) e3).trans h.2⟩
theorem residual_heckePolynomial (hP : P.Ok) (hQ : Q.Ok) (hRun : (P.U θ R).Run Rn σ) {w : Pl F} (hw : w ∉ Rn.B) (hc : cP (E := F) w ≠ w) (k : ℕ) :
    LocalLiftingRing.A.rr Q.A ((Q.pc.P4 θ w).coeff k) = ((Rn.hp w).map Rn.res).coeff k := by
  have h := (pair hP hQ hRun hw hc k).2
  rw [Polynomial.coeff_map] at h ⊢
  rw [hRun.eqs.2.2.2.2.2]
  exact h
end VH.IwahoriHeckeIsoLemmas

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (emb exists_pow_smul_primary_eq_zero residue_congr_of_coe_eq rsd_iff_residue_eq subquotient_relation_submodule)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
theorem res_sig (hRun : (P.U θ R).Run Rn σ) (t : Rn.T) : Rn.res t = P.res (σ t) := by
  rw [hRun.eqs.2.2.2.2.2]
  rfl
theorem sig_cS (hRun : (P.U θ R).Run Rn σ) (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) : σ (Rn.cS s) = C (P.rd s) :=
  hRun.con _
theorem res_cS (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) :
    Rn.res (Rn.cS s) = rs P.E' (PolarisedDeformation.aug P.E' P.q P.N s) := by
  rw [res_sig hRun, sig_cS hRun, res_C, embed_reduction_eq_residue_aug hP]
theorem cohomologyData_admissible (hP : P.Ok) (hQ : Q.Ok) (hA : LocalGlobalTorsion.Adm Q.pc P.X θ R) (hRun : (P.U θ R).Run Rn σ) : Rn.Ok := by
  have hB : Rn.B = P.B ∪ P.X ∪ R := hRun.eqs.2.2.1
  have hϖ : Rn.D.ϖ = P.ϖ := hRun.eqs.2.2.2.1
  refine hRun.ok (res_cS hP hRun) (fun Bn => ?_) (fun V Z hV => ?_)
  · obtain ⟨p, hp, hpB, hD, hw⟩ := hA.gen Bn
    refine ⟨p, hp, hpB, hD, fun w hwo => ?_⟩
    obtain ⟨h1, α, hg, h2⟩ := hw w hwo
    have h1' : w ∉ Rn.B := by rw [hB]; exact h1
    have hc : cP (E := F) w ≠ w := (_root_.ArithmeticGroupCohomology.lrgSplit 0 p F hp ⟨hp.pos, hD⟩ w hwo).2
    refine ⟨h1', α, hg, Polynomial.ext fun i => ?_⟩
    rw [← residual_heckePolynomial hP hQ hRun h1' hc i]
    exact rsd_iff_residue_eq.1 (h2 i)
  · obtain ⟨w, h1, hc, ha, hq, H, hH, hne⟩ := hA.auxiliaryCondition₂ V Z hV
    have h1' : w ∉ Rn.B ∪ Z := by rw [hB]; exact h1
    have hnb : w ∉ Rn.B := fun h => h1' (Finset.mem_union_left _ h)
    have e : (Rn.hp w).map Rn.res = H := Polynomial.ext fun i => by
      rw [← residual_heckePolynomial hP hQ hRun hnb hc i]
      exact rsd_iff_residue_eq.1 (hH i)
    refine ⟨w, h1', hc, ?_, hq, by rw [e]; exact hne⟩
    rw [hϖ]
    exact ha
theorem res_var (hP : P.Ok) (hS₀ : ∀ S₀ : Subring (kl l), (∀ s, (P.U θ R).res (C s) ∈ S₀) →
    (∀ w, (P.U θ R).res ((P.U θ R).var w) ∈ S₀) → ∀ z, Rn.res (X z) ∈ S₀) (z : Rn.D.I) :
    ∃ o : OE P.E', Rn.res (X z) = rs P.E' o := by
  have h1 : ∀ s, (P.U θ R).res (C s) ∈ (rs P.E').range := fun s => by
    obtain ⟨t, rfl⟩ := hP.coefficientSubquotientHypotheses.onto s
    exact ⟨PolarisedDeformation.aug P.E' P.q P.N t, ((res_C _).trans (embed_reduction_eq_residue_aug hP t)).symm⟩
  have h2 : ∀ w, (P.U θ R).res ((P.U θ R).var w) ∈ (rs P.E').range := fun w => by
    by_cases h : w ∈ LocalGlobalTorsion.opI P.Yu P.B
    · obtain ⟨o', ho'⟩ := emb hP.le (P.a ⟨w, h⟩)
      refine ⟨o', ?_⟩
      have e : (P.U θ R).var w = X ⟨w, h⟩ := dif_pos h
      rw [e]
      exact ((res_X hP ⟨w, h⟩).trans (residue_congr_of_coe_eq ho')).symm
    · have e : (P.U θ R).var w = 0 := dif_neg h
      rw [e, map_zero]
      exact zero_mem _
  obtain ⟨o, ho⟩ := hS₀ (rs P.E').range h1 h2 z
  exact ⟨o, ho.symm⟩
abbrev xx (Q : Tq P) (θ : LocalGlobalTorsion.RC F (OE P.E')) (Rn : UnitaryCohomologyData F P.E' P.q P.N P.m) :
    ({w : Pl F // w ∉ Rn.B ∧ cP (E := F) w ≠ w} × ℕ) ⊕ PolarisedDeformation.DiamondGroupRing P.E' P.q P.N → Q.A.R :=
  Sum.elim (fun x => (Q.pc.P4 θ x.1.1).coeff x.2) fun s => Q.ev (C s)
theorem mid (hM : _root_.LocallySymmetricDeRham.MiddleDegreeUnitary3) (ι : Ql l ≃+* ℂ) (b1 : ModularityOverCMFields.IsAdmissibleCMField F) (b2 : UnitaryTraceFormula.IsLargeCMField F 5) (hL : LargeUnramifiedPrimes.Lrg hM.choose l F) (hP : P.Ok) (hQ : Q.Ok)
    (hok : Rn.Ok) (hres : ∀ z : Rn.D.I, ∃ o : OE P.E', Rn.res (X z) = rs P.E' o) (hRun : (P.U θ R).Run Rn σ)
    (hsub : letI : Module Rn.T P.H := Module.compHom _ σ
      IsTorsionSubquotient Rn.T (l : Rn.T) P.H (coh Rn.Y.a
        (RingHom.ker (algebraMap (Aco P.E' P.q P.N P.m) P.C.L)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
        (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))) :
    ∃ (J : Type) (_ : Finite J) (θ' : J → Rn.T →+* Ol l) (Pi : J → AutomorphicRepresentationsGL.Cusp F (Fin 4)), (∀ j, Rn.Form ι (θ' j) (Pi j)) ∧
      LocalGlobalTorsion.SatisfiesPointRelations Q.A (xx Q θ Rn) fun j i => θ' j (Rn.relationCoordinates i) := by
  letI : Module Rn.T P.ResidualPrimaryPartUnramified := Module.compHom _ σ
  have hs : ∀ (t : Rn.T) (y : P.ResidualPrimaryPartUnramified), t • y = σ t • y := fun _ _ => rfl
  have hfin := finite_module_of_ok hP
  refine hM.choose_spec l F ι P.E' P.q P.N P.m Rn P.C.L P.ResidualPrimaryPartUnramified Q.A Q.ρ (xx Q θ Rn) b1 b2 ⟨hL.1, (LargeUnramifiedPrimes.large_iff_largeUnramifiedSplitPrime.1 hL).unr⟩ hP.fd hok hres hP.coefficientSubquotientHypotheses.fin ?_ hfin
    (subquotient_relation_submodule σ (l : Rn.T) (H := P.H) P.ResidualPrimaryPartUnramified hsub) ?_ hQ.inj ?_ ?_
  · intro x
    obtain ⟨s, rfl⟩ := hP.coefficientSubquotientHypotheses.onto x
    exact ⟨AdjoinRoot.of _ s, rfl⟩
  · intro t ht
    rw [res_sig hRun] at ht
    obtain ⟨k, hk⟩ := exists_pow_smul_primary_eq_zero (H := P.H) (𝔪 := RingHom.ker P.res) (RingHom.mem_ker.2 ht)
    refine ⟨k, fun y => ?_⟩
    rw [hs, map_pow]
    exact hk y
  · intro o y
    rw [hs, sig_cS hRun, ← i_C, ← hQ.act, ← MvPolynomial.algebraMap_apply, AlgHom.commutes]
  · rintro (⟨⟨w, hw, hc⟩, k⟩ | s) y
    · have h := (pair hP hQ hRun hw hc k).1 y
      rw [Polynomial.coeff_map] at h
      exact h
    · show Q.ρ (Q.ev (C s)) y = σ (Rn.cS s) • y
      rw [sig_cS hRun, ← i_C]
      exact hQ.act _ y
end VH.IwahoriHeckeIsoLemmas

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco lowerLeftBlock lowerRightBlock₂ prodGL ulB)
namespace SubquotientLocalLevels
open _root_.ArithmeticGroupCohomology.SubquotientLocalLevels
export _root_.ArithmeticGroupCohomology.SubquotientLocalLevels (cmp_scal valued_det_eq_one_of_mem_maximalCompact scal_d1 scalar_det_mem_iwahoriCongruence scal_par unip_par)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
theorem lam_pow (U : PGLTwoLevelData F E q N m Λ) (h : U.Ok) : (l : Λ) ^ m = 0 := by
  have h0 : (∑ i ∈ Finset.range (l ^ m), (AdjoinRoot.root _ : Aco E q N m) ^ i) = 0 := by
    have := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N))
    simpa [Polynomial.eval₂_finsetSum] using this
  have := congrArg (algebraMap (Aco E q N m) Λ) h0
  simp only [map_sum, map_pow, h.root, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this
theorem two_unit (U : PGLTwoLevelData F E q N m Λ) (h : U.Ok) : IsUnit (2 : Λ) := by
  have h5 := h.pos.2
  have hl : l.Prime := Fact.out
  have hc : Nat.Coprime 2 (l ^ m) := Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hl).2 (by omega))
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  have := congrArg (Int.cast : ℤ → Λ) hab
  push_cast at this
  rw [lam_pow U h, mul_zero, add_zero] at this
  exact isUnit_iff_exists_inv.2 ⟨a, by rw [mul_comm]; exact this⟩
theorem scal_at (U : PGLTwoLevelData F E q N m Λ) (h : U.Ok) (w : Pl F) : ∀ k ∈ U.J w,
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k) ∈ U.J w := by
  intro k hk
  by_cases hx : w ∈ U.Xs
  · exact scal_d1 (h.lev.2.1 w hx) hk
  by_cases h0 : w = U.w₀
  · subst h0; exact scalar_det_mem_iwahoriCongruence h.w0.2.1 hk
  by_cases h1 : w = cP (E := F) U.w₀
  · subst h1; exact scalar_det_mem_iwahoriCongruence h.w0.2.2 hk
  have e := h.lev.2.2 w hx h0 h1
  rw [e] at hk ⊢
  unfold DerivedPatching.IwahoriLevelOn at hk ⊢
  split_ifs at hk ⊢
  · exact scal_par _ w _ (valued_det_eq_one_of_mem_maximalCompact (TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _ hk))
  · exact scal_par _ w _ (valued_det_eq_one_of_mem_maximalCompact hk)
theorem scal_lev (U : PGLTwoLevelData F E q N m Λ) (h : U.Ok) (g) (hg : g ∈ prodGL U.J) :
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g) ∈ prodGL U.J := by
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg ⊢
  intro w
  rw [cmp_scal]
  exact scal_at U h w _ (hg w)
theorem lev_unip (U : PGLTwoLevelData F E q N m Λ) {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} (hL : U.Lev J) (w : Pl F) (hw : w ≠ U.w₀)
    (g : TameTaylorWilesSystems.Gv w 4) (hg : g ∈ TameTaylorWilesSystems.Kx w 4) (h1 : ulB g.val = 1) (h2 : lowerRightBlock₂ g.val = 1) (h3 : lowerLeftBlock g.val = 0) : g ∈ J w := by
  by_cases y : w ∈ U.Y
  · rw [hL.y w y]; exact unip_par _ (fun i j h => h) hg h1 h2 h3
  by_cases r : w ∈ U.Rs
  · rw [hL.r w (Finset.mem_sdiff.2 ⟨r, y⟩)]; exact unip_par _ (by decide) hg h1 h2 h3
  by_cases x : w ∈ U.Xs
  · refine (hL.x w x g).2 ⟨unip_par _ (by decide) hg h1 h2 h3, ?_, ?_⟩
    · rw [h1]; simp
    · rw [h2]; simp
  by_cases c : w = cP (E := F) U.w₀
  · subst c; rw [hL.c0]; exact hg
  rw [hL.o w (by simp [PGLTwoLevelData.ShapePlacesUnramified, y, r, x, hw, c])]; exact hg
theorem lev_l (U : PGLTwoLevelData F E q N m Λ) (hU : U.Ok) {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} (hL : U.Lev J) (w : Pl F)
    (hl : (l : 𝓞 F) ∈ w.asIdeal) (hw : w ≠ U.w₀) :
    J w = TameTaylorWilesSystems.Kx w 4 ∧ (w ≠ cP (E := F) U.w₀ → U.J w = TameTaylorWilesSystems.Kx w 2) := by
  have y : w ∉ U.Y := fun y => (hU.cj U.Y (by simp) w y).2.2 hl
  have x : w ∉ U.Xs := fun y => (hU.cj U.Xs (by simp) w y).2.2 hl
  have r : w ∉ U.Rs := fun y => (hU.cj U.Rs (by simp) w y).2.2 hl
  refine ⟨?_, fun c => ?_⟩
  · by_cases c : w = cP (E := F) U.w₀
    · subst c; exact hL.c0
    · exact hL.o w (by simp [PGLTwoLevelData.ShapePlacesUnramified, y, r, x, hw, c])
  · rw [hU.lev.2.2 w x hw c]; exact if_neg y
end SubquotientLocalLevels
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco ActMk Beta ResLev2 UUa coh polyOp rationalToAdelicGL₅ rationalToAdelicPGL unitaryRationalToAdelic groupRingToCoefficients siegel detTwistFunction)
open _root_.MiddleDegreeVanishing.VH.SubquotientLocalLevels in
open _root_.ArithmeticGroupCohomology.SubquotientLocalLevels hiding lam_pow lev_l lev_unip scal_at scal_lev two_unit in
theorem subEx_of (hB : Beta) (hE : UnramifiedUnitaryEmbedding) (hR : ResLev2) (hA : ActMk) : SubEx := by
  intro l _ F _ _ E q N m Λ _ _ U D κ Y lam Sa ιP LM χ₀ aM o sat b n σ hU hD hL hF hO hC hX hb hd
  letI : Module (MvPolynomial D.I (Aco E q N m)) (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
  have hsm : ∀ (t : MvPolynomial D.I (Aco E q N m)) (y : coh U.Z.a Λ (rationalToAdelicPGL F) n), t • y = σ t • y := fun _ _ => rfl
  obtain ⟨⟨β, hβ, hβt⟩, hβ2⟩ := hB F (Aco E q N m) Λ (MvPolynomial D.I (Aco E q N m)) (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)
    U.J U.Z.L U.Z.a LM aM (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)) n
    hU.lev.1 U.Z.hK hO.lvM (two_unit U hU) (fun x => by simp [U.ψ.triv, U.θ.triv])
    (fun g hg => by rw [hO.lvM] at hg ⊢; exact scal_lev U hU g hg) hO.twistAux₂
  have hc := tw_all aM U.Z.a (detTwistFunction (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)))
    σ (fun f hf => (hβ2 f hf).1) (fun f g => funext fun x => by simp [detTwistFunction, mul_add])
    (fun c f => funext fun x => by simp [detTwistFunction, mul_left_comm]) hC (fun x f hf => by rw [hX x]; exact hO.twX x f hf)
  let β' : coh U.Z.a Λ (rationalToAdelicPGL F) n →ₗ[MvPolynomial D.I (Aco E q N m)] coh aM Λ (rationalToAdelicGL₅ F 2) n :=
    { toFun := β, map_add' := map_add β, map_smul' := fun t x => hβt t (σ t) (hc t) x }
  have c4 := (hA (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) D.I (Y.L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype)).2.2.2.1
  have c3 := (hA (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) D.I (Y.L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype)).2.2.1
  obtain ⟨aP, haP, hf⟩ := hR (Aco E q N m) (MvPolynomial D.I (Aco E q N m)) (siegel F) (UUa F) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) Y.L Y.a
    (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype ιP (polyOp o) Subtype.val_injective (fun t => by
      rw [c4]; exact op_poly hA Y.L Y.a _ hO.opU t)
  obtain ⟨α, hα⟩ := hE F l m (PolarisedDeformation.DiamondGroupRing E q N) Λ (MvPolynomial D.I (Aco E q N m)) D.J U.J Y.L LM Sa ιP U.w₀ lam χ₀ U.Js aP aM b n
    Fact.out hU.pos.2 hU.pos.1 (fun w h => hU.spl w h) hU.root hU.onto hO.rat (lev_D hD) Y.hK hO.lvM hU.w0.1 hF hU.w0.2.1
    hU.w0.2.2 (fun w h h' => lev_l U hU hL w h h') hO.lk hO.ls (fun w h g hg => lev_unip U hL w h g hg)
    (fun k h h' hk => hO.ch₀ k h h' lam hF hk) hU.js hO.chr
    (fun t => by rw [haP, c4]; exact op_poly hA LM aM _ hO.opM t)
    (fun t => by rw [haP]; exact c3 o (siegelTrivialOverPrime F l) (fun i h hh => hO.supportTrivialAbovePrime i h hh) t) hb (fun w h => hU.frm w h)
  obtain ⟨f, s, hs⟩ := hf (RingHom.ker (algebraMap (Aco E q N m) Λ)) (2 * commonResidueDegree F l * U.Js.card + b + n + 1)
  have hι : (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype.comp ιP = (unitaryRationalToAdelic F).comp (siegel F).subtype := MonoidHom.ext fun γ => hO.rat γ
  rw [← hι, ← hd]
  refine SubquotientLocalLevels.isTorsionSubquotient_of_section _ (α.comp β') (hα.comp hβ) f s hs m (l ^ m) (by push_cast; rfl) fun y => ?_
  have h0 : σ ((l : MvPolynomial D.I (Aco E q N m)) ^ m) = 0 := by
    rw [map_pow, map_natCast, ← map_natCast (C : Λ →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ), ← map_pow, lam_pow U hU, map_zero]
  rw [hsm, h0, zero_smul]

end VH

end
end
end MiddleDegreeVanishing
end
end
