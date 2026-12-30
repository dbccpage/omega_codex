import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.LocalBaseChange
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.GammaDivisor
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.IsobaricSums
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def WeakProductFinitePlacesNonunitary : Prop := ∀ [Fact CharCusp] (k : Fld) [NumberField k] (X Z A : Isob k), Unit X → Unit Z → IsWeakTensorProduct₂ X Z A →
  ∃ c : Pl k → ℂ, ∀ v, c v ≠ 0 ∧ ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c v * isobaricTwistedLocalGamma X Z v χ s
def RankinSelbergPoleEitherOrder : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin 2))
  (χ : Cusp k (Fin 1)) e (ν : ℝ) (x : ℂ) a₁ b₁ P Pd ε f, 3 ≤ n → ρ.Unitary → π.Unitary → χ.Unitary →
  (RankinSelbergTheory.MaassInf π e ν (-ν) ∨ RankinSelbergTheory.MaassInf π e (-ν) ν) → 0 < ν → ν < 1 / 2 → RankinSelbergTheory.SgnInf χ (fun _ => e) → RankinSelbergTheory.Gam ρ χ a₁ b₁ →
  0 < meromorphicOrderAt (a₁ / b₁) x → 0 < x.re → 1 / 2 < x.re + 2 * ν → RankinSelbergTheory.AreFiniteLocalFactors ρ π P Pd ε → Differentiable ℂ f →
  RankinSelbergTheory.HasEulerProductFarRight P 1 f → f (x + ν) = 0
structure In : Prop where
  js : RankinSelbergTheory.JacquetShalikaBound₂
  part : RankinSelbergTheory.Part
  ent : RankinSelbergTheory.Ent
  fe : RankinSelbergTheory.GlobalFunctionalEquation₂
  gj0 : RankinSelbergTheory.GodementJacquetGammaFactor
  mul2 : RankinSelbergTheory.ArchMultiplicativityGLnGL2
  stab : UniformPairGammaStability
  lemG : GammaComparisonOfEqualSatake
  weakProductFinitePlacesNonunitary₂ : WeakProductFinitePlacesNonunitary
  gammaComparisonOverExtensions₂ : GammaComparisonOverExtensions
  chSupp : SupportCharsFromGamma
  smo : UnitaryIsobaricStrongMultiplicityOne
  glob : BaseChangeAndInduction.Glob
  exp : LocalExponentBounds
  wops : WeakLiftFormalProperties
  p1 : P1
  locN : WeakLiftNonSplitProperties
  arch : Arch
  convC : ConverseTheoremClassForm
  twC : TwistComponentsAgree
  bc : BCw
  ai : AIw
  desc : Desc
  locS : WeakLiftSplitExactness
  locBC : LocalBaseChangeOfSupports
  tame : TameGL
  locBC2 : LocBC2
  h3 : RankinSelbergTheory.H3
  pole' : RankinSelbergPoleEitherOrder
structure Fl : Prop where
  places : Places
  a21 : GrunwaldWangPrimeDegreeSplit
  quad : Quad
  comp : Comp
  tower : TowerF
  split : SplitF
section loc
variable {x : Pt}
def InverseLocalLPolynomial (ψ : AddChar x.K Circle) (a b : Cl x) : Polynomial ℂ := Classical.epsilon fun P => ∃ Pd ε, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε
def LpM (ψ : AddChar x.K Circle) (S T : Multiset (Cl x)) : Polynomial ℂ := (S.map fun a => (T.map fun b => InverseLocalLPolynomial ψ a b).prod).prod
def Ex (a : Cl x) (t : ℝ) : Prop := ∀ u, ‖(cc a u : ℂ)‖ = ‖(u : x.K)‖ ^ (dm a * t)
def str (p : Cl x × ℕ) : Multiset (Cl x) := (Finset.range (p.2 + 1)).val.map fun i : ℕ => tw (nu x (i - p.2 / 2)) p.1
def IsUnlinkedSegmentProduct (a : Cl x) (M : Multiset (Cl x × ℕ)) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : SymplecticTransfer.Blocks n) (π : _)
  (Δ : Fin β.r → Sg x.v), ρ.Good ∧ cl ρ = a ∧ IsSegmentQuotientFamily β π Δ ∧ (∀ i j, ¬ (Δ i).Linked (Δ j)) ∧ IsIsomorphicRep (parabolicProduct β π) ρ ∧
  M = Finset.univ.val.map fun i => (cl (Δ i).σ, (Δ i).k)
def Sm (M : Multiset (Cl x × ℕ)) : Prop := ∀ p ∈ M, Cu p.1 ∧ ∃ t, Ex p.1 t ∧ |t| < 1 / 2
def AllClassesGenericPosDim (ψ : AddChar x.K Circle) (D : Multiset (Cl x)) : Prop := ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a
end loc
def GenericClassSegments : Prop := ∀ (x : Pt) ψ (a : Cl x), GoodPsi x ψ → 0 < dm a → IsGenericClass ψ a → (∃ M, IsUnlinkedSegmentProduct a M) ∧
  (∀ M, IsUnlinkedSegmentProduct a M → supp a = M.bind str ∧ (∀ p ∈ M, Cu p.1) ∧ (∀ M', IsUnlinkedSegmentProduct a M' → M' = M) ∧
    (∀ χ : Chr x, Continuous χ → IsUnlinkedSegmentProduct (tw χ a) (M.map fun p => (tw χ p.1, p.2)))) ∧
  (∀ M, Sm M → supp a = M.bind str → IsUnlinkedSegmentProduct a M) ∧ ∀ b, 0 < dm b → IsGenericClass ψ b → supp b = supp a → b = a
def SegmentPairLFactors : Prop := ∀ (x : Pt) ψ (a b : Cl x) M M', GoodPsi x ψ → 0 < dm a → 0 < dm b → IsGenericClass ψ a → IsGenericClass ψ b → IsUnlinkedSegmentProduct a M → IsUnlinkedSegmentProduct b M' →
  ∀ s : ℂ, (InverseLocalLPolynomial ψ a b).rootMultiplicity ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = (M.map fun p => (M'.map fun p' =>
    ∑ i ∈ Finset.range (min p.2 p'.2 + 1), FF {p.1} {p'.1} (s + ((p.2 + p'.2 : ℂ) / 2 - i))).sum).sum
def IrreducibleProductProperties : Prop := ∀ (x : Pt) ψ (D : Multiset (Cl x)), GoodPsi x ψ → AllClassesGenericPosDim ψ D →
  (IrrM ψ D → ∀ g c, 0 < dm g → IsGenericClass ψ g → supp g = D.bind supp → 0 < dm c → IsGenericClass ψ c → InverseLocalLPolynomial ψ g c = LpM ψ D {c}) ∧
  ((∀ a ∈ D, ∃ M, IsUnlinkedSegmentProduct a M ∧ Sm M) → IrrM ψ D) ∧
  (IrrM ψ D → ∀ χ : Chr x, Continuous χ → IrrM ψ (D.map (tw χ))) ∧
  (IrrM ψ D → UnrS D → ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good → Generic ρ ψ → supp (cl ρ) ≤ D → ρ.Sph) ∧
  ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good → Generic ρ ψ → ρ.Sph → IrrM ψ (supp (cl ρ))
section
variable {k : Fld} [NumberField k]
def isobaricLocalClasses (A : Isob k) (v : Pl k) : Multiset (Cl (ptV k v)) := A.map fun π => localComponentClass π.f v
def localTensorMultiset (X Z : Isob k) (v : Pl k) : Multiset (Cl (ptV k v)) := (isobaricSupport X v).bind fun c => (isobaricLocalClasses Z v).map (tw (cc c))
def Exact1 (A Z : Isob k) (τ : CF k) (v : Pl k) : Prop := ∀ χ : Chr (ptV k v), Continuous χ →
  LpM (ψv v) ((isobaricLocalClasses A v).map (tw χ)) {ch 1} = LpM (ψv v) ((isobaricLocalClasses Z v).map (tw χ)) {localComponentClass τ.f v}
def IsConverseTensorProduct (S : Finset (Pl k)) (X Z B : Isob k) : Prop := rank B = rank X * rank Z ∧ IsWeakTensorProduct₂ X Z B ∧
  ∀ v ∉ S, isobaricSupport B v = (localTensorMultiset X Z v).bind supp ∧ (Unit B → IrrM (ψv v) (localTensorMultiset X Z v))
variable [IsCMField k] {n : ℕ}
abbrev cfT (τ : Cusp k (Fin (2 * n + 1))) : CF k := cf τ (Nat.succ_pos _)
def IsExactTensorFamily (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (Z : Isob k) (A : Cusp k (Fin (2 * n + 1)) → Isob k) : Prop :=
  ∀ τ, Tw T l τ → Unit (A τ) ∧ rank (A τ) = rank Z * (2 * n + 1) ∧ IsWeakTensorProduct₂ Z {cfT τ} (A τ) ∧ ∀ v ∉ T.S, Exact1 (A τ) Z (cfT τ) v
def ArchimedeanGammaIndependent [Fact CharCusp] (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (X Z : Isob k) (A : Cusp k (Fin (2 * n + 1)) → Isob k) : Prop :=
  ∀ μ, Fin0 μ → ∃ g : ℂ → ℂ, ∀ τ, Tw T l τ → ∀ gA gZ gX (c : ℂ), IsIsobaricArchimedeanGamma (A τ) (oneI k) gA → IsIsobaricArchimedeanGamma Z {cfT τ} gZ →
    IsIsobaricArchimedeanGamma (twI μ X) (A τ) gX → MeromorphicEq gA (fun s => c * gZ s) → MeromorphicEq gX fun s => c ^ rank X * g s
end
def UnitaryCuspSmallCentres : Prop := ∀ (k : Fld) [NumberField k] (π : CF k) (v : Pl k), π.f.Unitary → ∃ M, IsUnlinkedSegmentProduct (localComponentClass π.f v) M ∧ Sm M
def G2 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (S : Finset (Pl k)) (τ τ' σ : CF k), IsUnramifiedCMField k → τ.f.Unitary →
  τ'.f.Unitary → IsWeakTensorParahoricOutside S τ τ' σ → ∀ v ∉ S, Exact1 {σ} {τ} τ' v
def Tens : Prop := ∀ [Fact CharCusp] (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)), IsUnramifiedCMField k →
  (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ (X Z : Isob k) A, Unit X → Unit Z → X ≠ 0 → Z ≠ 0 →
  rank X * rank Z ≤ n → (∀ v ∉ T.S, SphI X v) → IsExactTensorFamily T l Z A → ArchimedeanGammaIndependent T l X Z A → ∃ B, IsConverseTensorProduct T.S X Z B
def ExactOf : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (Pl k)) (X B : Isob k) (τ : CF k), Unit X → Unit B →
  τ.f.Unitary → IsConverseTensorProduct S X {τ} B → ∀ v ∉ S, SphI X v → Exact1 B X τ v
def SphOf : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (Pl k)) (X Z B : Isob k), Unit X → Unit Z → Unit B →
  IsConverseTensorProduct S X Z B → ∀ v ∉ S, SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)
def ArchimedeanCuspidalFamily : Prop := ∀ [Fact CharCusp] (k : Fld) [NumberField k] [IsCMField k] (n r : ℕ) (hr : 0 < r) (T : Types k (2 * n + 1))
  (l : ArithProgressionWeights k) (X Z : Isob k) (σ : Cusp k (Fin (2 * n + 1)) → Cusp k (Fin r)), Unit X → Unit Z →
  (∀ τ, Tw T l τ → (σ τ).Unitary ∧ ∀ τ', Tw T l τ' → RankinSelbergTheory.SameInf (σ τ) (σ τ')) → ArchimedeanGammaIndependent T l X Z fun τ => {cf (σ τ) hr}
def ArchimedeanMaassTypeFamily : Prop := ∀ [Fact CharCusp] (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k)
  (π : Cusp k (Fin 2)) (u₁ u₂ : ℂ) (Z : Isob k) A, π.Unitary → RankinSelbergTheory.MaassInf π 0 u₁ u₂ → |(u₁ - u₂).re| < 1 → Unit Z →
  (∀ τ, Tw T l τ → Unit (A τ) ∧ ∀ ρ ∈ A τ, 3 ≤ ρ.rk) → ArchimedeanGammaIndependent T l {cf π two_pos} Z A
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section loc
variable {x : Pt}
def AllUnitaryChars (S : Multiset (Cl x)) : Prop := ∀ c ∈ S, ∃ χ : Chr x, Continuous χ ∧ (∀ u, ‖(χ u : ℂ)‖ = 1) ∧ c = ch χ
def NoSelfTwist (S : Multiset (Cl x)) : Prop := ∀ a ∈ S, ∀ η : Chr x, Continuous η → tw η a = a → η = 1
def mu (S : Multiset (Cl x)) : ℕ := (S.map fun a => dm a ^ 2).sum
end loc
section
variable {k : Fld} [NumberField k]
def Small (M : ℕ) (v : Pl k) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ M ∧ (p : 𝓞 k) ∈ v.asIdeal
def ResidueCardCongruentOne₂ (C : ℕ) (v : Pl k) : Prop := ∀ c, 0 < c → c ≤ C → c.Coprime (Ideal.absNorm v.asIdeal) → c ∣ Ideal.absNorm v.asIdeal - 1
def multisetTensorPow (s : Multiset ℂ) : ℕ → Multiset ℂ
  | 0 => {1}
  | j + 1 => tens s (multisetTensorPow s j)
variable [IsCMField k]
def CSt (S : Finset (Pl k)) : Prop := ∀ v ∈ S, cv v ∈ S
def AIt (u : Pl k) (N : ℕ) (a : Cl (ptV k u)) : Prop := Cu a ∧ dm a = N ∧ ∃ (M : Fld) (_ : NumberField M) (_ : IsCMField M)
  (s σ η : _) (C : CycExt k M N s σ η) (w : Pl M) (π₀ : CF k) (A₀ : Isob M), Ok C.le ∧ ov C.le u = {w} ∧ η.Unr u ∧
  π₀.f.Unitary ∧ localComponentClass π₀.f u = a ∧ Unit A₀ ∧ WBC C.le {π₀} A₀ ∧ AllUnitaryChars (isobaricSupport A₀ w)
def Up (R S : Finset (Pl k)) (X : Fld) (A : Isob k) (P : ∀ (k' : Fld) [NumberField k'] (w : Pl k'), Multiset (Cl (ptV k' w)) → Prop) :
    Prop := ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k') (A' : Isob k'), IsUnramifiedCMField k' ∧ Tower (ovr (↑(R ∪ S) : Set (Pl k))) k k' ∧
  LinearlyDisjointFromGalois k k' X ∧ (∀ v ∈ S, SplitIn h v) ∧ Unit A' ∧ WBC h A A' ∧ ∀ w, und h w ∈ R → P k' w (isobaricSupport A' w)
def ScS (S : Finset (Pl k)) (A : Isob k) : Prop := ∀ π ∈ A, ∃ u ∈ S, Cu (localComponentClass π.f u)
def HilbertNinetyOver (k : Fld) [NumberField k] [IsCMField k] : Prop := ∀ (S : Finset (Pl k)) (A : Isob k), CSt S → Unit A → ScS S A → HilbertNinetyTowerProperty S A
def IsIsobaricTensorPower (π : Cusp k (Fin 2)) (j : ℕ) (P : Isob k) : Prop := Unit P ∧ rank P = 2 ^ j ∧
  ∀ v, (π.loc v).Sph → (π.loc (cv v)).Sph → SphI P v ∧ satI P v = multisetTensorPow (sat (π.loc v)) j
def Maass (π : Cusp k (Fin 2)) (u₁ u₂ : ℂ) : Prop := π.Unitary ∧ RankinSelbergTheory.MaassInf π 0 u₁ u₂ ∧ |(u₁ - u₂).re| < 1 ∧
  ∀ v, Split v ∨ (π.loc v).Sph
end
def ForallUnramifiedCM (P : ∀ (k : Fld) [NumberField k] [IsCMField k], Prop) : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], IsUnramifiedCMField k → P k
def TypeEx : Prop := ForallUnramifiedCM fun k _ _ => ∀ (u : Pl k) (N : ℕ), N.Prime → Split u → ∃ a, AIt u N a ∧
  ∃ η : Chr (ptV k u), Continuous η ∧ η ≠ 1 ∧ tw η a = a
def WeakProductUnitaryCharSupport : Prop := ∀ (k : Fld) [NumberField k] (u : Pl k) (X Z A : Isob k), Unit X → Unit Z → AllUnitaryChars (isobaricSupport X u) → AllUnitaryChars (isobaricSupport Z u) →
  IsWeakTensorProduct₂ X Z A → Unit A ∧ AllUnitaryChars (isobaricSupport A u)
def B7 : Prop := ForallUnramifiedCM fun k _ _ => ∀ (u : Pl k) (N : ℕ) a (X A : Isob k) (τ : CF k) (z : ℂ), N.Prime → AIt u N a → Unit X →
  τ.f.Unitary → localComponentClass τ.f u = tw (nu _ z) a → AllUnitaryChars (isobaricSupport X u) → IsWeakTensorProduct₂ X {τ} A → Unit A ∧ ∀ ρ ∈ A, N ∣ ρ.rk
def TensorCuspidalityTwoPrimes : Prop := ForallUnramifiedCM fun k _ _ => ∀ (u : Pl k) (N N' : ℕ) a a' (A : Isob k) (τ τ' : CF k) (z z' : ℂ), N.Prime → N'.Prime →
  N ≠ N' → AIt u N a → AIt u N' a' → τ.f.Unitary → τ'.f.Unitary → localComponentClass τ.f u = tw (nu _ z) a → localComponentClass τ'.f u = tw (nu _ z') a' →
  IsWeakTensorProduct₂ {τ} {τ'} A → ∃ σ : CF k, σ.f.Unitary ∧ A = {σ}
def B7u : Prop := ForallUnramifiedCM fun k _ _ => ∀ (u : Pl k) (N : ℕ) a (A : Isob k) (τ : CF k) (z : ℂ), N.Prime → AIt u N a →
  τ.f.Unitary → localComponentClass τ.f u = tw (nu _ z) a → IsWeakTensorProduct₂ (dualI {τ}) {τ} A → Unit A
def RkT : Prop := ∀ (k : Fld) [NumberField k] (X Z A : Isob k), IsWeakTensorProduct₂ X Z A → rank A = rank X * rank Z
def TensorInfinitesimalCharacter₂ : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (l : ArithProgressionWeights k) (τ : Cusp k (Fin (2 * n + 1))) (τ' σ : CF k), (2 * n + 1).Prime →
  τ.Unitary → τ.Wt (l.a n) → (∀ φ, 2 * (2 * n + 1) < l.st φ) → τ'.f.Unitary → σ.f.Unitary → IsWeakTensorProduct₂ {cfT τ} {τ'} {σ} →
  ∀ φ, σ.f.inf φ = (τ.inf φ).bind fun p => (τ'.f.inf φ).map (p + ·)
def TensorSameArchimedeanComponents : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (Z : Isob k)
  (τ τ' : Cusp k (Fin n)) (σ σ' : Cusp k (Fin r)), Unit Z → τ.Unitary → τ'.Unitary → σ.Unitary → σ'.Unitary → RankinSelbergTheory.SameInf τ τ' →
  IsWeakTensorProduct₂ Z {cf τ hn} {cf σ hr} → IsWeakTensorProduct₂ Z {cf τ' hn} {cf σ' hr} → RankinSelbergTheory.SameInf σ σ'
def Grd (P : ∀ (k : Fld) [NumberField k] [IsCMField k], Finset (Pl k) → Finset (Pl k) → Fld → Isob k → Prop) : Prop :=
  ForallUnramifiedCM fun k _ _ => ∀ (R S : Finset (Pl k)) (X : Fld) (A : Isob k), Unit A → (∀ v ∈ R, Split v) → Disjoint R S → CSt S →
    FiniteDimensional ℚ X → GalOver k X → P k R S X A
def Term : Prop := Grd fun _ _ _ R S X A => ∀ C, Up R S X A fun _ _ w D => ResidueCardCongruentOne₂ C w ∧ NoSelfTwist D
def Kill : Prop := Grd fun _ _ _ R S X A => (∀ v ∈ R, PS (isobaricSupport A v)) → Up R S X A fun _ _ _ D => UnrS D
def ForallTowerBaseChange (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'], k ≤ k' → Isob k → Isob k' → Pl k' → Prop) : Prop :=
  ForallUnramifiedCM fun k _ _ => ∀ B (k' : Fld) [NumberField k'] (h : k ≤ k') (A : Isob k) (A' : Isob k') (w : Pl k'), Tower B k k' →
    Unit A → Unit A' → WBC h A A' → P k k' h A A' w
def BaseChangeAlongTowers : Prop := (ForallUnramifiedCM fun k _ _ => ∀ B (k' : Fld) [NumberField k'] (h : k ≤ k') (A : Isob k), Tower B k k' → Unit A →
    ∃ A', Unit A' ∧ WBC h A A') ∧
  ForallTowerBaseChange fun _ _ _ _ h A A' w => mu (isobaricSupport A' w) ≤ mu (isobaricSupport A (und h w)) ∧ (PS (isobaricSupport A (und h w)) → PS (isobaricSupport A' w)) ∧
    (SphI A (und h w) → SphI A' w) ∧ (SplitIn h (und h w) → ∀ a, isobaricSupport A (und h w) = {a} → ∃ a', isobaricSupport A' w = {a'}) ∧
    (¬ NoSelfTwist (isobaricSupport A (und h w)) → NoSelfTwist (isobaricSupport A' w) → mu (isobaricSupport A' w) < mu (isobaricSupport A (und h w))) ∧
    ∀ a, isobaricSupport A (und h w) = {a} → (dm a).Prime → ¬ NoSelfTwist {a} → NoSelfTwist (isobaricSupport A' w) → PS (isobaricSupport A' w)
def HilbertNinetyTame : Prop := ForallUnramifiedCM fun k _ _ => ∀ (S : Finset (Pl k)) (A : Isob k), CSt S → Unit A → ScS S A →
  (∀ v ∉ S, ∀ π ∈ A, ¬ Small π.rk v ∨ (π.rk.Prime ∧ Cu (localComponentClass π.f v) ∧ ¬ NoSelfTwist {localComponentClass π.f v})) → HilbertNinetyTowerProperty S A
def WildClassAuxiliaryPair : Prop := ∀ c₀ : ℕ, ∃ M N : ℕ, ∀ (k : Fld) [NumberField k] [IsCMField k], Base k → (∀ v : Pl k, Small M v → Split v) →
  ∀ (w : Pl k) (a : Cl (ptV k w)), Split w → Cu a → dm a ≤ c₀ → ∃ (Q : CF k) (Y : Isob k) (z : ℂ) (R : _), Q.rk = N ∧
    Q.f.Unitary ∧ Unit Y ∧ IsWeakTensorProduct₂ (dualI {Q}) {Q} Y ∧ supp (localComponentClass Q.f w) = tw (nu _ z) a ::ₘ R ∧ PS R
def WildClassBreaks : Prop := ForallTowerBaseChange fun k k' _ _ h A A' w => ∀ (Q : CF k) (Y : Isob k) (Q' Y' : Isob k') a z R, Q.f.Unitary → Unit Y →
  IsWeakTensorProduct₂ (dualI {Q}) {Q} Y → supp (localComponentClass Q.f (und h w)) = tw (nu _ z) a ::ₘ R → PS R → a ∈ isobaricSupport A (und h w) →
  ¬ (dm a).Coprime (Ideal.absNorm w.asIdeal) → Unit Q' → Unit Y' → WBC h {Q} Q' → WBC h Y Y' → ResidueCardCongruentOne₂ (Q.rk ^ 2) w →
  NoSelfTwist (isobaricSupport Q' w) → NoSelfTwist (isobaricSupport Y' w) → mu (isobaricSupport A' w) < mu (isobaricSupport A (und h w))
def HilbertNinetyBaseFields : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], Base k → HilbertNinetyOver k
def W2 : Prop := ∀ n₀ R : ℕ, ∃ n M, n₀ ≤ n ∧ 1 ≤ n ∧ (2 * n + 1).Prime ∧ ∀ (k : Fld) [NumberField k] [IsCMField k]
  (U bad : Finset (Pl k)) (u : Pl k), Base k → (∀ v ∈ U, Split v) → CSt U → u ∈ U → Disjoint U bad → CSt bad →
  (HilbertNinetyOver k ∨ ∀ v, Small M v → v ∈ U) → ∃ T : Types k (2 * n + 1), U ⊆ T.S ∧ u ∈ T.S1 ∧ AIt u (2 * n + 1) (T.τ0 u) ∧ Disjoint T.S bad ∧
  ∀ K, ∃ l : ArithProgressionWeights k, (∀ φ, l.c φ = 0 ∧ K ≤ l.st φ) ∧ ∀ Y : Isob k, Unit Y → Y ≠ 0 → rank Y ≤ R → (∀ v ∉ T.S, SphI Y v) →
    ∀ τ, Tw T l τ → ∃ A, IsConverseTensorProduct T.S Y {cfT τ} A
def ExistsTemperedSplitPlace : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin 2)) (bad : Finset (Pl k)), π.Unitary →
  ∃ u ∉ bad, Split u ∧ (π.loc u).Sph ∧ (π.loc (cv u)).Sph ∧ ∀ α ∈ sat (π.loc u), ‖α‖ = 1
def TensorMaassType : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin 2)) u₁ u₂ (Y : Isob k), Base k → Maass π u₁ u₂ →
  Unit Y → (∀ v, Split v ∨ SphI Y v) → {u | Split u ∧ AllUnitaryChars (isobaricSupport Y u) ∧ AllUnitaryChars (supp (localComponentClass π u))}.Infinite →
  ∃ B, Unit B ∧ rank B = 2 * rank Y ∧ ∀ v, (π.loc v).Sph → (π.loc (cv v)).Sph → SphI Y v → SphI Y (cv v) →
    SphI B v ∧ satI B v = tens (sat (π.loc v)) (satI Y v)
def BaseM (P : ∀ (k : Fld) [NumberField k] [IsCMField k], Cusp k (Fin 2) → ℂ → ℂ → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsCMField k] (π : Cusp k (Fin 2)) u₁ u₂, Base k → Maass π u₁ u₂ → P k π u₁ u₂
def Pow : Prop := ∀ [Fact CharCusp], BaseM fun _ _ _ π _ _ => ∀ j, ∃ P, IsIsobaricTensorPower π j P
def RamanujanOverBaseField : Prop := BaseM fun _ _ _ π _ _ => ∀ v, (π.loc v).Sph → (π.loc (cv v)).Sph → ∀ α ∈ sat (π.loc v), ‖α‖ = 1
def NonVan : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (Y : Isob k), 1 ≤ n → (2 * n + 1).Prime → Unit Y →
  rank Y ≤ n → (∀ v ∉ T.S, SphI Y v ∧ ∀ α ∈ satI Y v, ‖α‖ = 1) → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) →
  ∃ χ τ, Fin0 χ ∧ Tw T l τ ∧ ∀ ρ ∈ Y, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors τ (ρ.f.tw χ) P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → f (1 / 2) ≠ 0
def SelbergOverBaseField : Prop := BaseM fun _ _ _ _ u₁ u₂ => (u₁ + u₂).re = 0 → (u₁ - u₂).im = 0 → u₁ = u₂
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def Keep : Prop := ForallTowerBaseChange fun _ _ _ _ h A A' w => ∀ a ∈ isobaricSupport A (und h w),
  mu (isobaricSupport A' w) < mu (isobaricSupport A (und h w)) ∨ ∃ a' ∈ isobaricSupport A' w, dm a' = dm a
def HilbertNinetyPrincipalSeries : Prop := ForallUnramifiedCM fun k _ _ => ∀ (S B : Finset (Pl k)) (A : Isob k), CSt S → Unit A → ScS S A →
  (∀ (k₁ : Fld) [NumberField k₁] [IsCMField k₁] (h : k ≤ k₁) (A₁ : Isob k₁) (R₁ S₁ : Finset (Pl k₁)) (X₁ : Fld), Tower ∅ k k₁ →
    IsUnramifiedCMField k₁ → (∀ w, und h w ∈ B → Split w) → Unit A₁ → WBC h A A₁ → (∀ w ∈ R₁, Split w ∧ und h w ∉ S ∧ SplitIn h (und h w)) →
    Disjoint R₁ S₁ → CSt S₁ → FiniteDimensional ℚ X₁ → GalOver k₁ X₁ → Up R₁ S₁ X₁ A₁ fun _ _ _ D => PS D) → HilbertNinetyTowerProperty S A
end AutomorphicTensorProduct
end
end
section
open NumberField
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def SupercuspidalGlobalisation₂ : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (u w : Pl k) (b : Cl (ptV k u)) (a : Cl (ptV k w)), u ≠ w → Cu b →
  dm b = N → Cu a → dm a ≤ N → ∃ Q : Cusp k (Fin N), Q.Unitary ∧ (∃ z, localComponentClass Q u = tw (nu _ z) b) ∧
    (∀ v, v ≠ u → v ≠ w → (Q.loc v).Sph) ∧ ∃ z R, supp (localComponentClass Q w) = tw (nu _ z) a ::ₘ R ∧ PS R
end AutomorphicTensorProduct
end
end
section
open NumberField
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def NoUnramifiedSelfTwist {x : Pt} (a : Cl x) : Prop := ∀ z, tw (nu x z) a = a → nu x z = 1
def ExistsCuspidalNoSelfTwist : Prop := ∀ (k : Fld) [NumberField k] (u : Pl k) (N : ℕ), 0 < N → ∃ a : Cl (ptV k u), Cu a ∧ dm a = N ∧ NoUnramifiedSelfTwist a
def QuadraticExtensionWithCharacter : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B U : Finset (Pl k)) (t : Pl k) (η : Chr (ptV k t)), IsUnramifiedCMField k →
  Split t → t ∉ B ∪ U → cv t ∉ B ∪ U → Continuous η → η ^ 2 = 1 →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ ξ : _) (C : CycExt k k' 2 s σ ξ), Ok C.le ∧ ξ.loc t = η ∧
    (∀ v ∈ B, SplitIn C.le v ∧ ∀ w, und C.le w = v → Split w) ∧ ∀ v ∈ U, SplitIn C.le v
def TensorPrimeRankInducedType : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (u : Pl k) (N : ℕ) a (X : Isob k) (Q : CF k) (z : ℂ), Base k →
  N.Prime → Split u → AIt u N a → Unit X → Q.f.Unitary → localComponentClass Q.f u = tw (nu _ z) a →
  (∀ v, Split v ∨ (SphI X v ∧ (Q.f.loc v).Sph)) → ∃ B, IsWeakTensorProduct₂ X {Q} B
def TensorCuspidalOfNoSelfTwist : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (u u' : Pl k) (N : ℕ) a (x Q : CF k) (A : Isob k) (z : ℂ), Base k →
  N.Prime → N ≠ 2 → Split u → AIt u N a → x.f.Unitary → Q.f.Unitary → localComponentClass Q.f u = tw (nu _ z) a → (x.f.loc u').Sph →
  Cu (localComponentClass Q.f u') → NoUnramifiedSelfTwist (localComponentClass Q.f u') → isobaricSupport A u' = (isobaricSupport {x} u').map (fun c => tw (cc c) (localComponentClass Q.f u')) → IsWeakTensorProduct₂ {x} {Q} A →
  ∃ σ : CF k, σ.f.Unitary ∧ A = {σ}
def TensorProductSatakeForm : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (π₁ π₂ : CF k), Base k → π₁.f.Unitary → π₂.f.Unitary →
  (∀ v, Split v ∨ ((π₁.f.loc v).Sph ∧ (π₂.f.loc v).Sph)) → ∃ B, rank B = π₁.rk * π₂.rk ∧ IsWeakTensorProduct₂ {π₁} {π₂} B ∧
    ∀ v, PS (isobaricSupport {π₁} v) → PS (isobaricSupport {π₂} v) → isobaricSupport B v = (isobaricSupport {π₁} v).bind fun c => (isobaricSupport {π₂} v).map (tw (cc c))
end AutomorphicTensorProduct
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def StrongMultiplicityOneNonunitary : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), (∀ᶠ v in cofinite, satI A v = satI B v) → A = B
def TensorSphericalAtFinset : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)), IsUnramifiedCMField k →
  (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ (X Z : Isob k) A (G : Finset (Pl k)), Unit X → Unit Z →
  X ≠ 0 → Z ≠ 0 → rank X * rank Z ≤ n → (∀ v ∉ T.S, SphI X v) → IsExactTensorFamily T l Z A → ArchimedeanGammaIndependent T l X Z A →
  ∃ B, IsConverseTensorProduct T.S X Z B ∧ ∀ v ∈ G, v ∉ T.S → SphI Z v → SphI B v
def PatchN : Prop := ForallUnramifiedCM fun k _ _ => ∀ (G Sp : Set (Pl k)) (D : ∀ v : Pl k, Multiset (Cl (ptV k v))) (t : Pl k → Multiset ℂ),
  (∀ B : Finset (Pl k), ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s₁ σ₁ η₁ : _) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
    (A₁ : Isob k₁), IsUnramifiedCMField k₁ ∧ (∀ᶠ w in cofinite, satI A₁ w = (t (und C₁.le w)).map (· ^ fd C₁.le w)) ∧
    ∀ v ∈ B, v ∈ G → SplitIn C₁.le v ∧ ∀ w e, IsSplitCompletionIso (incl C₁.le) v w e →
      isobaricSupport A₁ w = (D v).map (pull e.symm.toRingHom) ∧ (v ∈ Sp → SphI A₁ w)) →
  ∃ A : Isob k, ∀ v ∈ G, isobaricSupport A v = D v ∧ (v ∈ Sp → SphI A v)
def IsSatakeTensor {k : Fld} [NumberField k] (G : Pl k → Prop) (X Z B : Isob k) : Prop := rank B = rank X * rank Z ∧
  (∀ v, G v → SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)) ∧
  ∀ v, PS (isobaricSupport X v) → PS (isobaricSupport Z v) → isobaricSupport B v = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (cc c))
def T1s : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (X Z : Isob k), Base k → Unit X → Unit Z →
  (∀ v, Split v ∨ SphI (X + Z) v) → ∃ B, IsSatakeTensor (fun v => SphI (X + Z) (cv v)) X Z B
def T1 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (X Z : Isob k), Base k → Unit X → Unit Z →
  ∃ B, IsSatakeTensor (fun v => SphI (X + Z) (cv v)) X Z B
end AutomorphicTensorProduct
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b c : Cl x}
theorem lp_spec (G : GoodPsi x ψ) (ha : 0 < dm a) (hb : 0 < dm b) (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) :
    ∃ Pd ε, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b (InverseLocalLPolynomial ψ a b) Pd ε := by
  obtain ⟨P, Pd, ε, h⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G ha hb ga gb
  exact Classical.epsilon_spec (p := fun P => ∃ Pd ε, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) ⟨P, Pd, ε, h⟩
theorem lp_eq (G : GoodPsi x ψ) {P Pd ε} (h : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) : InverseLocalLPolynomial ψ a b = P := by
  obtain ⟨⟨ha, ga⟩, hb, gb⟩ := h.pos
  obtain ⟨Pd', ε', h'⟩ := lp_spec G ha hb ga gb
  exact (BaseChangeAndInduction.G.uniq_aux G h' (.inl h)).1
theorem lp_symm (G : GoodPsi x ψ) (ha : 0 < dm a) (hb : 0 < dm b) (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) :
    InverseLocalLPolynomial ψ a b = InverseLocalLPolynomial ψ b a := by
  obtain ⟨Pd, ε, h⟩ := lp_spec G ha hb ga gb
  exact (lp_eq G (h.symm G)).symm
theorem lp_one (G : GoodPsi x ψ) (ha : 0 < dm a) (hb : 0 < dm b) (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) :
    (InverseLocalLPolynomial ψ a b).eval 0 = 1 := by
  obtain ⟨Pd, ε, h⟩ := lp_spec G ha hb ga gb
  exact h.one.1
theorem lp_ne (G : GoodPsi x ψ) (ha : 0 < dm a) (hb : 0 < dm b) (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) : InverseLocalLPolynomial ψ a b ≠ 0 := by
  intro h; have := lp_one G ha hb ga gb; rw [h] at this; simp at this
theorem sh_zero (v : AdelicSymplecticBasics.Pl x.k) (P : Polynomial ℂ) : Ld.sh v 0 P = P := by
  simp [Ld.sh]
theorem cont_inv' {χ : Chr x} (k : Continuous χ) : Continuous (χ⁻¹ : Chr x) :=
  show Continuous fun u => (χ u)⁻¹ from k.inv
theorem lp_tw (G : GoodPsi x ψ) {χ : Chr x} (k : Continuous χ) (ha : 0 < dm a) (hb : 0 < dm b) (ga : IsGenericClass ψ a)
    (gb : IsGenericClass ψ b) : InverseLocalLPolynomial ψ (tw χ a) (tw χ⁻¹ b) = InverseLocalLPolynomial ψ a b := by
  obtain ⟨Pd, ε, h⟩ := lp_spec G ha hb ga gb
  have H : χ * χ⁻¹ = nu x 0 := by rw [nu_zero]; ext u; simp
  have := BaseChangeAndInduction.G.IsClassRankinSelbergData.tw H k (cont_inv' k) h
  rw [lp_eq G this, sh_zero]
theorem lPolynomialMultiset_singleton_right (D : Multiset (Cl x)) (c : Cl x) : LpM ψ D {c} = (D.map fun a => InverseLocalLPolynomial ψ a c).prod := by
  simp [LpM]
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b c : Cl x}
theorem supp_ne (h : 0 < dm a) : supp a ≠ 0 := by
  intro e; have := rk_supp h; rw [e] at this; simp [rk] at this; omega
theorem bind_supp_eq_zero {D : Multiset (Cl x)} (hD : ∀ a ∈ D, 0 < dm a) (h : D.bind supp = 0) : D = 0 := by
  rcases Multiset.empty_or_exists_mem D with e | ⟨a, m⟩
  · exact e
  · exact absurd (Multiset.eq_zero_of_forall_notMem (fun c hc => by
      have := Multiset.mem_bind.2 ⟨a, m, hc⟩; rw [h] at this; simp at this) : supp a = 0) (supp_ne (hD a m))
theorem cuspidal_bind_support {D : Multiset (Cl x)} (hD : ∀ a ∈ D, 0 < dm a) : AllCuspidal (D.bind supp) := fun c hc => by
  obtain ⟨a, m, h⟩ := Multiset.mem_bind.1 hc; exact allCuspidal_support (hD a m) c h
theorem irr_lp (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) {D₁ D₂ : Multiset (Cl x)} (g₁ : AllClassesGenericPosDim ψ D₁) (g₂ : AllClassesGenericPosDim ψ D₂)
    (i₁ : BaseChangeAndInduction.IrrM ψ D₁) (i₂ : BaseChangeAndInduction.IrrM ψ D₂) (e : D₁.bind supp = D₂.bind supp) (hc : 0 < dm c) (gc : IsGenericClass ψ c) :
    LpM ψ D₁ {c} = LpM ψ D₂ {c} := by
  by_cases h0 : D₁.bind supp = 0
  · rw [bind_supp_eq_zero (fun a m => (g₁ a m).1) h0, bind_supp_eq_zero (fun a m => (g₂ a m).1) (e ▸ h0)]
  obtain ⟨g, hg, gg, sg⟩ := exists_gen G (cuspidal_bind_support fun a m => (g₁ a m).1) h0
  rw [← (hC x ψ D₁ G g₁).1 i₁ g c hg gg sg hc gc, (hC x ψ D₂ G g₂).1 i₂ g c hg gg (sg.trans e) hc gc]
theorem bind_tw {D : Multiset (Cl x)} {χ : Chr x} (k : Continuous χ) (hD : ∀ a ∈ D, 0 < dm a) :
    (D.map (tw χ)).bind supp = (D.bind supp).map (tw χ) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a m => supp_tw k (hD a m)
theorem gn_map_tw {D : Multiset (Cl x)} {χ : Chr x} (k : Continuous χ) (h : AllClassesGenericPosDim ψ D) : AllClassesGenericPosDim ψ (D.map (tw χ)) := by
  intro a m; obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨(rank_class_twist k b).symm ▸ (h b hb).1, (h b hb).2.tw k⟩
theorem lPolynomial_character_eq_twist (G : GoodPsi x ψ) {μ : Chr x} (k : Continuous μ) (hb : 0 < dm b) (gb : IsGenericClass ψ b) :
    InverseLocalLPolynomial ψ (ch μ) b = InverseLocalLPolynomial ψ (tw μ b) (ch 1) := by
  have h1 : tw μ⁻¹ (ch μ) = ch 1 := by rw [twist_charClass]; congr 1; ext u; simp
  have dc : 0 < dm (ch μ) := by rw [dim_charClass k]; exact one_pos
  rw [← h1, lp_tw G k hb dc gb ((cuspidal_charClass k).gp G), lp_symm G dc hb ((cuspidal_charClass k).gp G) gb]
theorem bind_support_of_cuspidal {D : Multiset (Cl x)} (h : AllCuspidal D) : D.bind supp = D := by
  calc D.bind supp = D.bind (fun c => {c}) := Multiset.bind_congr fun c m => (h c m).supp
    _ = D := by rw [Multiset.bind_singleton, Multiset.map_id']
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
theorem standardAddChar_good (v : Pl k) : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
theorem cont_mul {x : Pt} {χ μ : Chr x} (k : Continuous χ) (k' : Continuous μ) : Continuous (χ * μ : Chr x) :=
  show Continuous fun u => χ u * μ u from k.mul k'
theorem gn_locI_isobaric (I : In) (A : Isob k) (v : Pl k) : AllClassesGenericPosDim (ψv v) (isobaricLocalClasses A v) := by
  intro a m; obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨-, -, -, d, g, -⟩ := I.glob k π.rk π.f v π.2
  exact ⟨d.symm ▸ π.2, g⟩
theorem irreducible_isobaricLocalClasses (I : In) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) {A : Isob k} (hA : Unit A) (v : Pl k) :
    BaseChangeAndInduction.IrrM (ψv v) (isobaricLocalClasses A v) :=
  (hC _ _ _ (standardAddChar_good v) (gn_locI_isobaric I A v)).2.1 fun a m => by
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 m; exact hG k π v (hA π hπ)
theorem isobaric_support_eq_bind (A : Isob k) (v : Pl k) : isobaricSupport A v = (isobaricLocalClasses A v).bind supp := by
  simp [isobaricSupport, isobaricLocalClasses, Multiset.bind_map]
theorem tenL_singleton_eq_map_supI (X : Isob k) (τ : CF k) (v : Pl k) :
    localTensorMultiset X {τ} v = (isobaricSupport X v).map fun c => tw (cc c) (localComponentClass τ.f v) := by
  simp [localTensorMultiset, isobaricLocalClasses]
theorem cuspidal_of_mem_isobaric_support (I : In) {X : Isob k} {v : Pl k} {c} (h : c ∈ isobaricSupport X v) : Cu c := by
  obtain ⟨π, -, m⟩ := Multiset.mem_bind.1 h
  obtain ⟨-, -, -, d, -⟩ := I.glob k π.rk π.f v π.2
  exact allCuspidal_support (d.symm ▸ π.2) c m
theorem gn_tenL_singleton (I : In) (X : Isob k) (τ : CF k) (v : Pl k) : AllClassesGenericPosDim (ψv v) (localTensorMultiset X {τ} v) := by
  rw [tenL_singleton_eq_map_supI]; intro a m; obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨-, -, -, d, g, -⟩ := I.glob k τ.rk τ.f v τ.2
  have kc := cc_cont (cuspidal_of_mem_isobaric_support I hc).pos
  exact ⟨(rank_class_twist kc _).symm ▸ d.symm ▸ τ.2, g.tw kc⟩
theorem lp_sph (I : In) (hC : IrreducibleProductProperties) (π τ : CF k) (v : Pl k) (hs : (π.f.loc v).Sph) {χ : Chr (ptV k v)}
    (kχ : Continuous χ) : InverseLocalLPolynomial (ψv v) (tw χ (localComponentClass π.f v)) (localComponentClass τ.f v) =
      ((supp (localComponentClass π.f v)).map fun c => InverseLocalLPolynomial (ψv v) (tw χ (tw (cc c) (localComponentClass τ.f v))) (ch 1)).prod := by
  obtain ⟨gd, ge, G, dπ, gπ, -, -, -, -, sph, -⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨-, -, -, dτ, gτ, -⟩ := I.glob k τ.rk τ.f v τ.2
  obtain ⟨-, Zs, -, hZ⟩ := sph hs
  have hp : 0 < dm (localComponentClass π.f v) := dπ.symm ▸ π.2
  have hτ : 0 < dm (localComponentClass τ.f v) := dτ.symm ▸ τ.2
  have cu : AllCuspidal (supp (localComponentClass π.f v)) := allCuspidal_support hp
  have gs : AllClassesGenericPosDim (ψv v) (supp (localComponentClass π.f v)) := fun c m => ⟨(cu c m).pos, (cu c m).gp G⟩
  have gn3 := gn_map_tw kχ gs
  have irr : BaseChangeAndInduction.IrrM (ψv v) (supp (localComponentClass π.f v)) :=
    (hC _ _ 0 G (by simp [AllClassesGenericPosDim])).2.2.2.2 π.rk (π.f.loc v) π.2 gd ge hs
  have irr3 := (hC _ _ _ G gs).2.2.1 irr χ kχ
  have e3 : ((supp (localComponentClass π.f v)).map (tw χ)).bind supp = supp (tw χ (localComponentClass π.f v)) := by
    rw [supp_tw kχ hp]; exact bind_support_of_cuspidal (cu.tw kχ)
  rw [(hC _ _ _ G gn3).1 irr3 _ _ ((rank_class_twist kχ _).symm ▸ hp) (gπ.tw kχ) e3.symm hτ gτ, lPolynomialMultiset_singleton_right, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c m => ?_)
  rw [hZ] at m; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
  simp only [Function.comp_apply]
  rw [twist_charClass, centralChar_charClass (nu_cont z), tw_tw, lPolynomial_character_eq_twist G (cont_mul kχ (nu_cont z)) hτ gτ]
theorem exactOf (I : In) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) : ExactOf := by
  intro k _ S X B τ hX hB hτ hT v hv hs χ kχ
  have G := standardAddChar_good v
  obtain ⟨-, -, hT'⟩ := hT
  obtain ⟨e1, irrT⟩ := hT' v hv
  have gB := gn_locI_isobaric I B v
  have gT := gn_tenL_singleton I X τ v
  have d1 : 0 < dm (ch (1 : Chr (ptV k v))) := by rw [dim_charClass (by exact continuous_const)]; exact one_pos
  have step := irr_lp hC G (gn_map_tw kχ gB) (gn_map_tw kχ gT) ((hC _ _ _ G gB).2.2.1 (irreducible_isobaricLocalClasses I hC hG hB v) χ kχ)
    ((hC _ _ _ G gT).2.2.1 (irrT hB) χ kχ)
    (by rw [bind_tw kχ (fun a m => (gB a m).1), bind_tw kχ (fun a m => (gT a m).1), ← isobaric_support_eq_bind, e1])
    d1 ((cuspidal_charClass (by exact continuous_const)).gp G)
  rw [step, tenL_singleton_eq_map_supI, Multiset.map_map, lPolynomialMultiset_singleton_right, lPolynomialMultiset_singleton_right, Multiset.map_map, Multiset.map_map]
  simp only [isobaricLocalClasses, Multiset.map_map, isobaricSupport, Multiset.map_bind, Multiset.prod_bind]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun π m => ?_)
  simp only [Function.comp_apply]
  rw [lp_sph I hC π τ v (hs π m) kχ]
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b c : Cl x}
def top (p : Cl x × ℕ) : Cl x := tw (nu x ((p.2 : ℂ) / 2)) p.1
theorem top_mem (p : Cl x × ℕ) : top p ∈ str p := by
  refine Multiset.mem_map.2 ⟨p.2, Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
  simp only [top]; congr 2; ring
theorem card_str (p : Cl x × ℕ) : Multiset.card (str p) = p.2 + 1 := by simp [str]
theorem ex_one : Ex (ch (1 : Chr x)) 0 := fun u => by
  rw [centralChar_charClass (by exact continuous_const)]; simp
theorem isUnlinkedSegmentProduct_character (hA : GenericClassSegments) (G : GoodPsi x ψ) {μ : Chr x} (k : Continuous μ) : IsUnlinkedSegmentProduct (ch μ) {(ch μ, 0)} := by
  have k1 : Continuous (1 : Chr x) := continuous_const
  have d1 : 0 < dm (ch (1 : Chr x)) := by rw [dim_charClass k1]; exact one_pos
  have h := hA x ψ (ch 1) G d1 ((cuspidal_charClass k1).gp G)
  have s1 : IsUnlinkedSegmentProduct (ch (1 : Chr x)) {(ch 1, 0)} := h.2.2.1 {(ch 1, 0)}
    (by simp only [Sm, Multiset.mem_singleton]; rintro p rfl; exact ⟨cuspidal_charClass k1, 0, ex_one, by norm_num⟩)
    (by rw [(cuspidal_charClass k1).supp]; simp [str, nu_zero, tw_one])
  obtain ⟨M, hM⟩ := h.1
  have := ((h.2.1 M hM).2.2.2 μ k)
  rw [← ((h.2.1 M hM).2.2.1 _ s1)] at this
  simp only [Multiset.map_singleton, twist_charClass] at this
  rwa [show μ * (1 : Chr x) = μ from by ext; simp] at this
theorem sum_ite_count (M : Multiset (Cl x × ℕ)) (e : Cl x) :
    (M.map fun p => if top p = e then 1 else 0).sum = Multiset.count e (M.map top) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.count_cons]
    split_ifs with h1 h2 h2
    · omega
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · omega
theorem rootMultiplicity_one_eq_count_segment_top (hA : GenericClassSegments) (hB : SegmentPairLFactors) (G : GoodPsi x ψ) (ha : 0 < dm a) (ga : IsGenericClass ψ a) {M} (hM : IsUnlinkedSegmentProduct a M)
    {μ : Chr x} (k : Continuous μ) :
    (InverseLocalLPolynomial ψ a (ch μ)).rootMultiplicity 1 = Multiset.count (ch μ⁻¹) (M.map top) := by
  have dμ : 0 < dm (ch μ) := by rw [dim_charClass k]; exact one_pos
  have := hB x ψ a (ch μ) M {(ch μ, 0)} G ha dμ ga ((cuspidal_charClass k).gp G) hM (isUnlinkedSegmentProduct_character hA G k) 0
  simp only [neg_zero, Complex.cpow_zero, Multiset.map_singleton, Multiset.sum_singleton, zero_add] at this
  rw [this, ← sum_ite_count]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
  simp only [twistDualCount_singleton, classDual_character, top]
  by_cases h : tw (nu x ((p.2 : ℂ) / 2)) p.1 = ch μ⁻¹ <;> simp [Finset.filter_singleton, h]
theorem rootMultiplicity_multiset_prod {m : Multiset ℂ[X]} (h : ∀ P ∈ m, P ≠ 0) (r : ℂ) :
    m.prod.rootMultiplicity r = (m.map fun P => P.rootMultiplicity r).sum := by
  rw [← count_roots, roots_multiset_prod m (fun h0 => h 0 h0 rfl), Multiset.count_bind]
  simp [count_roots]
theorem rootMultiplicity_lPolynomialMultiset_singleton (G : GoodPsi x ψ) {D : Multiset (Cl x)} (hD : AllClassesGenericPosDim ψ D) (hc : 0 < dm c) (gc : IsGenericClass ψ c) (r : ℂ) :
    (LpM ψ D {c}).rootMultiplicity r = (D.map fun a => (InverseLocalLPolynomial ψ a c).rootMultiplicity r).sum := by
  rw [lPolynomialMultiset_singleton_right, rootMultiplicity_multiset_prod, Multiset.map_map]; rfl
  intro P m; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
  exact lp_ne G (hD a ha).1 hc (hD a ha).2 gc
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b c : Cl x}
theorem qq (x : Pt) : (x.q : ℂ) = (SymplecticTransfer.qv x.v : ℂ) := by exact_mod_cast ClassFieldsTheory.H.residueCard_cast_eq x
theorem nu_unif (w : ℂ) : (nu x w (SymplecticTransfer.unif x.v) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-w) := by
  rw [E.coe_normQuasicharacter]
  have : (E.F.od (SymplecticTransfer.unif x.v) : ℂ) = 1 := by exact_mod_cast LocalCoefficients.Loc.od_uniformizer x
  rw [this, qq]; ring_nf
theorem re_eq_of_hasCentralExponent_character {w : ℂ} {t : ℝ} (e : Ex (ch (nu x w)) t) : w.re = t := by
  have h := e (SymplecticTransfer.unif x.v)
  rw [centralChar_charClass (nu_cont w), dim_charClass (nu_cont w), nu_unif, SymplecticTransfer.norm_unif,
    Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)] at h
  simp only [Complex.neg_re, Nat.cast_one, one_mul, Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ _).le, ← Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ _).le] at h
  exact neg_injective ((Real.rpow_right_inj (SymplecticTransfer.residueCard_pos₃ _) (LocalCoefficients.Loc.q1 x).ne').1 h)
theorem card_bind_str (M : Multiset (Cl x × ℕ)) :
    Multiset.card (M.bind str) = (M.map (·.2)).sum + Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih => simp only [Multiset.cons_bind, Multiset.card_add, ih, card_str, Multiset.map_cons,
      Multiset.sum_cons, Multiset.card_cons]; ring
theorem len_zero (hA : GenericClassSegments) (hB : SegmentPairLFactors) (G : GoodPsi x ψ) {D : Multiset (Cl x)} (hD : AllClassesGenericPosDim ψ D) {S : Multiset (Cl x)}
    (hS : D.bind supp = S) (hch : ∀ e ∈ S, ∃ μ : Chr x, Continuous μ ∧ e = ch μ)
    (hcnt : ∀ μ : Chr x, Continuous μ → (LpM ψ D {ch μ}).rootMultiplicity 1 = Multiset.count (ch μ⁻¹) S) :
    ∀ a ∈ D, ∀ M, IsUnlinkedSegmentProduct a M → ∀ p ∈ M, p.2 = 0 := by
  let Mf : Cl x → Multiset (Cl x × ℕ) := fun a => Classical.epsilon (IsUnlinkedSegmentProduct a)
  have hM : ∀ a ∈ D, IsUnlinkedSegmentProduct a (Mf a) := fun a m => Classical.epsilon_spec (hA x ψ a G (hD a m).1 (hD a m).2).1
  have hsp : ∀ a ∈ D, supp a = (Mf a).bind str := fun a m =>
    ((hA x ψ a G (hD a m).1 (hD a m).2).2.1 _ (hM a m)).1
  set T := D.bind fun a => (Mf a).map top with hT
  have h1 : ∀ μ : Chr x, Continuous μ → Multiset.count (ch μ⁻¹) T = Multiset.count (ch μ⁻¹) S := fun μ k => by
    have dμ : 0 < dm (ch μ) := by rw [dim_charClass k]; exact one_pos
    rw [← hcnt μ k, rootMultiplicity_lPolynomialMultiset_singleton G hD dμ ((cuspidal_charClass k).gp G), hT, Multiset.count_bind]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a m =>
      (rootMultiplicity_one_eq_count_segment_top hA hB G (hD a m).1 (hD a m).2 (hM a m) k).symm)
  have h2 : ∀ e ∈ T, e ∈ S := fun e he => by
    obtain ⟨a, m, he⟩ := Multiset.mem_bind.1 he
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 he
    rw [← hS]; exact Multiset.mem_bind.2 ⟨a, m, hsp a m ▸ Multiset.mem_bind.2 ⟨p, hp, top_mem p⟩⟩
  have h3 : T = S := Multiset.ext.2 fun e => by
    by_cases he : e ∈ S
    · obtain ⟨μ, k, rfl⟩ := hch e he
      have := h1 μ⁻¹ (cont_inv' k); rwa [show μ⁻¹⁻¹ = μ from by ext; simp] at this
    · rw [Multiset.count_eq_zero.2 he, Multiset.count_eq_zero.2 (fun h => he (h2 e h))]
  have h4 : Multiset.card T = Multiset.card (D.bind supp) := by rw [h3, hS]
  have hs : (D.map (Multiset.card ∘ supp)).sum =
      (D.map fun a => ((Mf a).map (·.2)).sum + Multiset.card (Mf a)).sum :=
    congrArg _ (Multiset.map_congr rfl fun a m => by rw [Function.comp_apply, hsp a m, card_bind_str])
  have ht : (D.map (Multiset.card ∘ fun a => (Mf a).map top)).sum = (D.map fun a => Multiset.card (Mf a)).sum := by
    simp
  rw [hT, Multiset.card_bind, Multiset.card_bind, hs, ht, Multiset.sum_map_add] at h4
  have h5 : (D.map fun a => ((Mf a).map (·.2)).sum).sum = 0 := by omega
  intro a m M hMa p hp
  rw [(hA x ψ a G (hD a m).1 (hD a m).2).2.1 _ (hM a m) |>.2.2.1 M hMa] at hp
  have := Multiset.sum_eq_zero_iff.1 h5 _ (Multiset.mem_map.2 ⟨a, m, rfl⟩)
  exact Multiset.sum_eq_zero_iff.1 this _ (Multiset.mem_map.2 ⟨p, hp, rfl⟩)
theorem rootMultiplicity_one_eq_count_support (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (hd : 0 < dm a) (gd : IsGenericClass ψ a)
    (irr : BaseChangeAndInduction.IrrM ψ (supp a)) (hch : ∀ e ∈ supp a, ∃ α : Chr x, Continuous α ∧ e = ch α) {μ : Chr x}
    (k : Continuous μ) : (InverseLocalLPolynomial ψ a (ch μ)).rootMultiplicity 1 = Multiset.count (ch μ⁻¹) (supp a) := by
  have cu := allCuspidal_support hd
  have gs : AllClassesGenericPosDim ψ (supp a) := fun c m => ⟨(cu c m).pos, (cu c m).gp G⟩
  have dμ : 0 < dm (ch μ) := by rw [dim_charClass k]; exact one_pos
  rw [(hC x ψ _ G gs).1 irr a (ch μ) hd gd (bind_support_of_cuspidal cu).symm dμ ((cuspidal_charClass k).gp G), rootMultiplicity_lPolynomialMultiset_singleton G gs dμ ((cuspidal_charClass k).gp G)]
  conv_rhs => rw [← bind_support_of_cuspidal cu, Multiset.count_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun e m => ?_)
  obtain ⟨α, kα, rfl⟩ := hch e m
  have dα : 0 < dm (ch α) := by rw [dim_charClass kα]; exact one_pos
  rw [rootMultiplicity_one_eq_count_segment_top hA hB G dα ((cuspidal_charClass kα).gp G) (isUnlinkedSegmentProduct_character hA G kα) k, (cuspidal_charClass kα).supp]
  simp [top, nu_zero, tw_one]
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
def gv (x : Pt) (e : Cl x) : ℂ := (cc e (SymplecticTransfer.unif x.v) : ℂ)
theorem gv_ch_nu_eq_qv_cpow {x : Pt} (w : ℂ) : gv x (ch (nu x w)) = (SymplecticTransfer.qv x.v : ℂ) ^ (-w) := by
  rw [gv, centralChar_charClass (nu_cont w), nu_unif]
theorem gv_tw_cc_eq_mul {x : Pt} {e c : Cl x} (hc : Continuous (cc c)) (he : dm e = 1) :
    gv x (tw (cc c) e) = gv x c * gv x e := by
  simp [gv, cc_tw hc (he ▸ one_pos : 0 < dm e), he]
variable {k : Fld} [NumberField k]
theorem ptV_place (v : Pl k) : (ptV k v).v = v := rfl
theorem gv_ptV_ch_nu_eq_qv_cpow (v : Pl k) (w : ℂ) : gv (ptV k v) (ch (nu _ w)) = (SymplecticTransfer.qv v : ℂ) ^ (-w) := by
  rw [gv_ch_nu_eq_qv_cpow]; rfl
theorem sph_data (I : In) (π : CF k) (v : Pl k) (hs : (π.f.loc v).Sph) :
    (∀ e ∈ supp (localComponentClass π.f v), ∃ z, e = ch (nu _ z)) ∧ sat (π.f.loc v) = (supp (localComponentClass π.f v)).map (gv _) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, sph, -⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨-, Zs, hsat, hsupp⟩ := sph hs
  refine ⟨fun e m => ?_, ?_⟩
  · rw [hsupp] at m; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m; exact ⟨z, rfl⟩
  · rw [hsat, hsupp, Multiset.map_map]; exact Multiset.map_congr rfl fun z _ => (gv_ptV_ch_nu_eq_qv_cpow v z).symm
theorem isobaric_satake_eq_map_support (I : In) (A : Isob k) (v : Pl k) (hs : SphI A v) : satI A v = (isobaricSupport A v).map (gv _) := by
  rw [satI, isobaricSupport, Multiset.map_bind]; exact Multiset.bind_congr fun π m => (sph_data I π v (hs π m)).2
theorem exists_eq_ch_nu_of_mem_supI (I : In) {A : Isob k} {v : Pl k} (hs : SphI A v) : ∀ e ∈ isobaricSupport A v, ∃ z, e = ch (nu _ z) := by
  intro e m; obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 m; exact (sph_data I π v (hs π hπ)).1 e m
theorem gn_tenL_isobaric (I : In) (X Z : Isob k) (v : Pl k) : AllClassesGenericPosDim (ψv v) (localTensorMultiset X Z v) := by
  intro a m; obtain ⟨c, hc, m⟩ := Multiset.mem_bind.1 m; obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨d1, d2⟩ := gn_locI_isobaric I Z v d hd
  have kc := cc_cont (cuspidal_of_mem_isobaric_support I hc).pos
  exact ⟨(rank_class_twist kc _).symm ▸ d1, d2.tw kc⟩
theorem exists_eq_tw_of_mem_tenL {X Z : Isob k} {v : Pl k} {d} (m : d ∈ localTensorMultiset X Z v) :
    ∃ c ∈ isobaricSupport X v, ∃ ζ ∈ Z, d = tw (cc c) (localComponentClass ζ.f v) := by
  obtain ⟨c, hc, m⟩ := Multiset.mem_bind.1 m; obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hd; exact ⟨c, hc, ζ, hζ, rfl⟩
theorem tw_cc_ch_nu_eq_ch_nu_add {x : Pt} (z w : ℂ) : tw (cc (ch (nu x z))) (ch (nu x w)) = ch (nu x (z + w)) := by
  rw [centralChar_charClass (nu_cont z), twist_charClass, nu_add]
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
theorem exists_eq_ch_nu_of_mem_supp_tenL (I : In) {X Z : Isob k} {v : Pl k} (hX : SphI X v) (hZ : SphI Z v) :
    ∀ e ∈ (localTensorMultiset X Z v).bind supp, ∃ w, e = ch (nu _ w) := by
  intro e m; obtain ⟨d, hd, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨c, hc, ζ, hζ, rfl⟩ := exists_eq_tw_of_mem_tenL hd
  obtain ⟨-, -, -, dζ, -⟩ := I.glob k ζ.rk ζ.f v ζ.2
  obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hX c hc
  rw [supp_tw (cc_cont (by rw [dim_charClass (nu_cont z)]; exact one_pos)) (dζ.symm ▸ ζ.2)] at m
  obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨w, rfl⟩ := (sph_data I ζ v (hZ ζ hζ)).1 e' he'
  exact ⟨z + w, tw_cc_ch_nu_eq_ch_nu_add z w⟩
theorem irrM_supp_of_mem_tenL (I : In) (hC : IrreducibleProductProperties) {X Z : Isob k} {v : Pl k} (hZ : SphI Z v) {d} (hd : d ∈ localTensorMultiset X Z v) :
    BaseChangeAndInduction.IrrM (ψv v) (supp d) := by
  obtain ⟨c, hc, ζ, hζ, rfl⟩ := exists_eq_tw_of_mem_tenL hd
  obtain ⟨gd, ge, G, dζ, -⟩ := I.glob k ζ.rk ζ.f v ζ.2
  have kc := cc_cont (cuspidal_of_mem_isobaric_support I hc).pos
  have hp : 0 < dm (localComponentClass ζ.f v) := dζ.symm ▸ ζ.2
  have cu := allCuspidal_support hp
  have gs : AllClassesGenericPosDim (ψv v) (supp (localComponentClass ζ.f v)) := fun c m => ⟨(cu c m).pos, (cu c m).gp G⟩
  rw [supp_tw kc hp]
  exact (hC _ _ _ G gs).2.2.1 ((hC _ _ 0 G (by simp [AllClassesGenericPosDim])).2.2.2.2 ζ.rk (ζ.f.loc v) ζ.2 gd ge (hZ ζ hζ)) _ kc
theorem str_zero {x : Pt} (p : Cl x × ℕ) (h : p.2 = 0) : str p = {p.1} := by
  obtain ⟨c, j⟩ := p; simp only at h; subst h; simp [str, nu_zero, tw_one]
theorem sphOf (I : In) (hA : GenericClassSegments) (hB : SegmentPairLFactors) (hC : IrreducibleProductProperties) (hG : UnitaryCuspSmallCentres) : SphOf := by
  intro k _ S X Z B hX hZ hB' hT v hv hsX hsZ
  obtain ⟨-, -, hT'⟩ := hT
  obtain ⟨e1, irrT⟩ := hT' v hv
  have G := standardAddChar_good v
  have gnT := gn_tenL_isobaric I X Z v
  have chT := exists_eq_ch_nu_of_mem_supp_tenL I hsX hsZ
  have eS : (isobaricLocalClasses B v).bind supp = (localTensorMultiset X Z v).bind supp := by rw [← isobaric_support_eq_bind, e1]
  have hcnt : ∀ μ : Chr (ptV k v), Continuous μ → (LpM (ψv v) (isobaricLocalClasses B v) {ch μ}).rootMultiplicity 1 =
      Multiset.count (ch μ⁻¹) ((localTensorMultiset X Z v).bind supp) := by
    intro μ kμ
    have dμ : 0 < dm (ch μ) := by rw [dim_charClass kμ]; exact one_pos
    rw [irr_lp hC G (gn_locI_isobaric I B v) gnT (irreducible_isobaricLocalClasses I hC hG hB' v) (irrT hB') eS dμ ((cuspidal_charClass kμ).gp G),
      rootMultiplicity_lPolynomialMultiset_singleton G gnT dμ ((cuspidal_charClass kμ).gp G), Multiset.count_bind]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun d m => ?_)
    refine rootMultiplicity_one_eq_count_support hA hB hC G (gnT d m).1 (gnT d m).2 (irrM_supp_of_mem_tenL I hC hsZ m) (fun e he => ?_) kμ
    obtain ⟨w, rfl⟩ := chT e (Multiset.mem_bind.2 ⟨d, m, he⟩)
    exact ⟨_, nu_cont w, rfl⟩
  have hlen := len_zero hA hB G (gn_locI_isobaric I B v) eS
    (fun e he => let ⟨w, hw⟩ := chT e he; ⟨_, nu_cont w, hw⟩) hcnt
  have bsph : ∀ b ∈ B, (b.f.loc v).Sph ∧ sat (b.f.loc v) = (supp (localComponentClass b.f v)).map (gv _) := by
    intro b hb
    obtain ⟨gd, ge, -, db, gb, -, -, -, -, -, crit, -⟩ := I.glob k b.rk b.f v b.2
    obtain ⟨M, hM, hSm⟩ := hG k b v (hB' b hb)
    have h0 := hlen _ (Multiset.mem_map.2 ⟨b, hb, rfl⟩) M hM
    have hsupp : supp (localComponentClass b.f v) = M.map Prod.fst := by
      rw [((hA _ _ _ G (db.symm ▸ b.2) gb).2.1 M hM).1]
      calc M.bind str = M.bind fun p => {p.1} := Multiset.bind_congr fun p m => str_zero p (h0 p m)
        _ = _ := Multiset.bind_singleton _ _
    have inS : ∀ e ∈ supp (localComponentClass b.f v), e ∈ (localTensorMultiset X Z v).bind supp := fun e he => by
      rw [← e1]; exact Multiset.mem_bind.2 ⟨b, hb, he⟩
    let wf : Cl (ptV k v) → ℂ := fun e => if h : ∃ w, e = ch (nu _ w) then h.choose else 0
    have hwf : ∀ e ∈ supp (localComponentClass b.f v), e = ch (nu _ (wf e)) ∧ |(wf e).re| < 1 / 2 := by
      intro e he
      have hex : ∃ w, e = ch (nu _ w) := chT e (inS e he)
      have e0 : e = ch (nu _ (wf e)) := by simp only [wf, dif_pos hex]; exact hex.choose_spec
      refine ⟨e0, ?_⟩
      rw [hsupp] at he; obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 he
      obtain ⟨-, t, ht, ht'⟩ := hSm p hp
      rw [e0] at ht; rw [re_eq_of_hasCentralExponent_character ht]; exact ht'
    have hZs : supp (localComponentClass b.f v) = ((supp (localComponentClass b.f v)).map wf).map fun z => ch (nu _ z) := by
      rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id (supp (localComponentClass b.f v))]
      exact Multiset.map_congr rfl fun e m => (hwf e m).1
    obtain ⟨hs, hsat⟩ := crit _ hZs (fun z hz z' hz' => by
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hz; obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 hz'
      have a1 := (hwf e he).2; have a2 := (hwf e' he').2
      rw [Complex.sub_re]; rw [abs_lt] at a1 a2 ⊢; constructor <;> linarith)
    refine ⟨hs, hsat.trans ?_⟩
    rw [Multiset.map_map]; conv_rhs => rw [hZs, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (gv_ptV_ch_nu_eq_qv_cpow v _).symm
  refine ⟨fun b hb => (bsph b hb).1, ?_⟩
  have hsB : satI B v = (isobaricSupport B v).map (gv _) := by
    rw [satI, isobaricSupport, Multiset.map_bind]; exact Multiset.bind_congr fun b m => (bsph b m).2
  rw [hsB, isobaric_satake_eq_map_support I X v hsX, isobaric_satake_eq_map_support I Z v hsZ, e1, localTensorMultiset, Multiset.bind_assoc, Multiset.map_bind, tens,
    Multiset.bind_map]
  refine Multiset.bind_congr fun c hc => ?_
  obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hsX c hc
  have kc : Continuous (cc (ch (nu (ptV k v) z))) := cc_cont (by rw [dim_charClass (nu_cont z)]; exact one_pos)
  rw [bind_tw kc (fun a m => (gn_locI_isobaric I Z v a m).1), ← isobaric_support_eq_bind, Multiset.map_map, Multiset.map_map,
    Function.comp_def]
  refine Multiset.map_congr rfl fun e he => ?_
  obtain ⟨w, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hsZ e he
  simp only [Function.comp_apply]
  exact gv_tw_cc_eq_mul kc (dim_charClass (nu_cont w))
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open BaseChangeAndInduction WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section
variable {x y : Pt}
theorem sq_sum_le (M : Multiset ℕ) : (M.map (· ^ 2)).sum ≤ M.sum ^ 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]; rw [add_sq]; nlinarith [Nat.zero_le (2 * a * M.sum)]
theorem sq_sum_lt (M : Multiset ℕ) (h : ∀ n ∈ M, 0 < n) (h2 : 2 ≤ M.card) : (M.map (· ^ 2)).sum < M.sum ^ 2 := by
  obtain ⟨a, M', rfl⟩ : ∃ a M', M = a ::ₘ M' := by
    rcases Multiset.empty_or_exists_mem M with e | ⟨a, ha⟩
    · subst e; simp at h2
    · exact ⟨a, _, (Multiset.cons_erase ha).symm⟩
  have ha : 0 < a := h a (Multiset.mem_cons_self _ _)
  have hM' : M' ≠ 0 := by rintro rfl; simp at h2
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hM'
  have hb0 : 0 < b := h b (Multiset.mem_cons_of_mem hb)
  have hs : b ≤ M'.sum := Multiset.le_sum_of_mem hb
  have := sq_sum_le M'
  simp only [Multiset.map_cons, Multiset.sum_cons]; rw [add_sq]; nlinarith [Nat.mul_le_mul ha hs]
theorem mu_eq (T : Multiset (Cl y)) : mu T = ((T.map dm).map (· ^ 2)).sum := by simp [mu, Multiset.map_map]
theorem mu_le_rk (T : Multiset (Cl y)) : mu T ≤ rk T ^ 2 := by rw [mu_eq]; exact sq_sum_le _
theorem mu_lt_rk (T : Multiset (Cl y)) (h : ∀ b ∈ T, 0 < dm b) (h2 : 2 ≤ T.card) : mu T < rk T ^ 2 := by
  rw [mu_eq]; exact sq_sum_lt _ (by simpa using h) (by simpa using h2)
theorem mu_bind (S : Multiset (Cl x)) (B : Cl x → Multiset (Cl y)) : mu (S.bind B) = (S.map fun a => mu (B a)).sum := by
  simp [mu, Multiset.map_bind, Multiset.sum_bind]
theorem mu_map (S : Multiset (Cl x)) (P : Cl x → Cl y) (h : ∀ a ∈ S, dm (P a) = dm a) : mu (S.map P) = mu S := by
  simp only [mu, Multiset.map_map, Function.comp_def]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a m => by rw [h a m])
theorem mu_single (a : Cl x) : mu {a} = dm a ^ 2 := by simp [mu]
theorem pow_fix {G : Type*} [Monoid G] (P : G → Prop) (hmul : ∀ a b, P a → P b → P (a * b)) {χ : G} {d : ℕ}
    (hd : d.Prime) (hχ : χ ^ d = 1) {i : ℕ} (hi : χ ^ i ≠ 1) (hP : P (χ ^ i)) : P χ := by
  have hm : ∀ m : ℕ, P ((χ ^ i) ^ (m + 1)) := by
    intro m; induction m with
    | zero => rw [zero_add, pow_one]; exact hP
    | succ m ih => rw [pow_succ]; exact hmul _ _ ih hP
  have hnd : ¬ d ∣ i := by rintro ⟨c, rfl⟩; exact hi (by rw [pow_mul, hχ, one_pow])
  have hc : Nat.Coprime i d := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hd).2 hnd))
  obtain ⟨m, -, hm1⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hd.one_lt
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm1
  have : (χ ^ i) ^ m = χ := by rw [← pow_mul, pow_eq_pow_mod _ hχ, hm1, pow_one]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [← this]; exact hm m'
theorem tw_of_pow {χ : Chr x} {d : ℕ} (hd : d.Prime) (h1 : χ ^ d = 1) {i : ℕ} (hi : χ ^ i ≠ 1) {a : Cl x}
    (ha : tw (χ ^ i) a = a) : tw χ a = a :=
  pow_fix (G := Chr x) (fun χ => tw χ a = a) (fun b c hb hc => by show tw (b * c) a = a; rw [← tw_tw, hc, hb])
    hd h1 hi ha
end
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
def S0 (X : Isob k) (w : Pl k) : Multiset (Cl (ptV k w)) :=
  ch (ccM (isobaricSupport X w)) ::ₘ Multiset.replicate (rank X - 1) (ch 1)
def IsStableForAllTwists (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (X : Isob k) (A : Cusp k (Fin (2 * n + 1)) → Isob k) (μ : Hecke k) :
    Prop := ∀ w ∈ T.S, ∀ τ, Tw T l τ →
  MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w)) ∧
    ∀ s, FF ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) s = 0
end AutomorphicTensorProduct.TensorLocalData
end
end
section
namespace AutomorphicTensorProduct
theorem lemGN_of_lemGN (h : BaseChangeAndInduction.GammaComparisonNonunitary) : WeakProductFinitePlacesNonunitary := fun k => h k
theorem rankinSelbergPoleEitherOrder_of_pole (h : RankinSelbergTheory.Pole') : RankinSelbergPoleEitherOrder := h
theorem local_baseChange_of_variant (h : BaseChangeAndInduction.LocBC2) : BaseChangeAndInduction.LocalBaseChangeOfSupports := fun k k' _ _ d s σ η C p _ _ a b v w e =>
  (h k k' d s σ η C p a b v w e).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
end AutomorphicTensorProduct
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b : Cl x} {P Q Pd : ℂ[X]} {ε : ℂ → ℂ}
abbrev qs (x : Pt) (s : ℂ) : ℂ := (SymplecticTransfer.qv x.v : ℂ) ^ (-s)
def localFactorPoleOrder₂ (ψ : AddChar x.K Circle) (a b : Cl x) (s : ℂ) : ℕ := (InverseLocalLPolynomial ψ a b).rootMultiplicity (qs x s)
theorem residue_power_ne_zero (s : ℂ) : qs x s ≠ 0 := LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero (v := x.v) s
theorem lp_spec (G : GoodPsi x ψ) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) :
    ∃ Pd ε, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b (InverseLocalLPolynomial ψ a b) Pd ε := by
  obtain ⟨P, Pd, ε, d⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G h h' k k'
  exact Classical.epsilon_spec (p := fun P => ∃ Pd ε, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) ⟨P, Pd, ε, d⟩
theorem lp_eq (G : GoodPsi x ψ) (d : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) : InverseLocalLPolynomial ψ a b = P := by
  obtain ⟨Pd', ε', d'⟩ := lp_spec G d.pos.1.1 d.pos.2.1 d.pos.1.2 d.pos.2.2
  exact (BaseChangeAndInduction.G.uniq_aux G d' (.inl d)).1
theorem lp_one (G : GoodPsi x ψ) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) :
    (InverseLocalLPolynomial ψ a b).eval 0 = 1 := let ⟨_, _, d⟩ := lp_spec G h h' k k'; d.one.1
theorem ne_of_one (h : P.eval 0 = 1) : P ≠ 0 := by rintro rfl; simp at h
theorem meromorphicOrderAt_evq (h0 : P ≠ 0) (s : ℂ) :
    meromorphicOrderAt (evq x.v P) s = (P.rootMultiplicity (qs x s) : ℤ) := by
  obtain ⟨R, hR, nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 (qs x s)
  have an := (BaseChangeAndInduction.G.differentiable_evalQPow (x := x) P).analyticAt s
  rw [an.meromorphicOrderAt_eq]
  have e : evq x.v P = fun s' => (qs x s' - qs x s) ^ P.rootMultiplicity (qs x s) * R.eval (qs x s') := by
    funext s'; simp only [evq]; conv_lhs => rw [hR]
    simp
  have a1 : AnalyticAt ℂ (fun s' => qs x s' - qs x s) s :=
    ((Differentiable.const_cpow (by fun_prop) (.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne'))).sub_const
      (qs x s)).analyticAt s
  have a2 : AnalyticAt ℂ (fun s' => R.eval (qs x s')) s :=
    (R.differentiable.comp (Differentiable.const_cpow (by fun_prop) (.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne')))).analyticAt s
  have o1 : analyticOrderAt (fun s' => qs x s' - qs x s) s = 1 := by
    refine a1.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) ?_
    have d : HasDerivAt (fun s' => qs x s' - qs x s) _ s :=
      (((hasDerivAt_neg s).const_cpow (.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne')))).sub_const _
    rw [d.deriv]
    refine mul_ne_zero (mul_ne_zero (residue_power_ne_zero s) ?_) (by simp)
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ x.v).le]; exact_mod_cast (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
  have o2 : analyticOrderAt (fun s' => R.eval (qs x s')) s = 0 := by
    refine a2.analyticOrderAt_eq_zero.2 ?_
    intro z; exact nd (dvd_iff_isRoot.2 z)
  have e2 : (fun s' => (qs x s' - qs x s) ^ P.rootMultiplicity (qs x s) * R.eval (qs x s')) =
      (fun s' => qs x s' - qs x s) ^ P.rootMultiplicity (qs x s) * fun s' => R.eval (qs x s') := rfl
  rw [e, e2, analyticOrderAt_mul (a1.pow _) a2, analyticOrderAt_pow a1, o1, o2]
  simp
theorem ord_gam (G : GoodPsi x ψ) (d : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) (s : ℂ) :
    meromorphicOrderAt (BaseChangeAndInduction.gam a b ψ) s =
      (((P.rootMultiplicity (qs x s) : ℤ) - Pd.rootMultiplicity (qs x (1 - s)) : ℤ) : WithTop ℤ) := by
  have m := d.mono G
  have o := d.one
  rw [d.gam G]
  have mε := BaseChangeAndInduction.G.meromorphic_of_mono m
  have mP := BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) o.1
  have mPd := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) o.2).refl 1
  have oε : meromorphicOrderAt ε s = 0 := by
    have an := (BaseChangeAndInduction.G.mono_diff m).analyticAt s
    rw [an.meromorphicOrderAt_eq, an.analyticOrderAt_eq_zero.2 ?_]
    · rfl
    obtain ⟨c, f, c0, e⟩ := m
    rw [e]; exact mul_ne_zero c0 (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero (v := x.v) ((f : ℂ) * s))
  have oi : meromorphicOrderAt (fun s => (evq x.v Pd (1 - s))⁻¹) s =
      -meromorphicOrderAt (fun s => evq x.v Pd (1 - s)) s := meromorphicOrderAt_inv
  simp only [div_eq_mul_inv]
  rw [(mε.mul mP).order_mul mPd.inv, mε.order_mul mP, oi, BaseChangeAndInduction.order_refl, oε, meromorphicOrderAt_evq (ne_of_one o.1),
    meromorphicOrderAt_evq (ne_of_one o.2)]
  simp [sub_eq_add_neg]
theorem ord_gam_le (G : GoodPsi x ψ) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) (s : ℂ) :
    meromorphicOrderAt (BaseChangeAndInduction.gam a b ψ) s ≤ (localFactorPoleOrder₂ ψ a b s : ℤ) := by
  obtain ⟨Pd, ε, d⟩ := lp_spec G h h' k k'
  rw [ord_gam G d s, localFactorPoleOrder₂]
  exact WithTop.coe_le_coe.2 (by omega)
theorem roots_le (hP : P.eval 0 = 1)
    (h : ∀ s, P.rootMultiplicity (qs x s) ≤ Q.rootMultiplicity (qs x s)) : P.roots ≤ Q.roots := by
  rw [Multiset.le_iff_count]; intro r
  rw [count_roots, count_roots]
  by_cases r0 : r = 0
  · subst r0; rw [rootMultiplicity_eq_zero (by simp [IsRoot, hP])]; exact Nat.zero_le _
  · obtain ⟨s, rfl⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.X_surj (v := x.v) r0
    exact h s
theorem eq_of_roots (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1) (h : P.roots = Q.roots) : P = Q := by
  have eP := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  have eQ := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q) IsAlgClosed.card_roots_eq_natDegree
  have e0P := congrArg (eval 0) eP
  have e0Q := congrArg (eval 0) eQ
  rw [hP, eval_mul, eval_C] at e0P
  rw [hQ, eval_mul, eval_C, ← h] at e0Q
  have c : P.leadingCoeff = Q.leadingCoeff := by
    have n : eval 0 (P.roots.map fun a => X - C a).prod ≠ 0 := fun z => by simp [z] at e0P
    exact mul_right_cancel₀ n (e0P.trans e0Q.symm)
  rw [← eP, ← eQ, c, h]
theorem eq_of_mult (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (h : ∀ s, P.rootMultiplicity (qs x s) = Q.rootMultiplicity (qs x s)) : P = Q :=
  eq_of_roots hP hQ (le_antisymm (roots_le (x := x) hP fun s => (h s).le) (roots_le (x := x) hQ fun s => (h s).ge))
theorem mult_eq_of_deg (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (h : ∀ s, P.rootMultiplicity (qs x s) ≤ Q.rootMultiplicity (qs x s)) (d : Q.natDegree ≤ P.natDegree) (s : ℂ) :
    P.rootMultiplicity (qs x s) = Q.rootMultiplicity (qs x s) := by
  have l := roots_le (x := x) hP h
  have e := Multiset.eq_of_le_of_card_le l (by rw [IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree]; exact d)
  rw [← count_roots, ← count_roots, e]
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
section
variable {K : Type} [Field K] [NumberField K]
theorem partial_lFunction_eq_entire_quotient (hP : RankinSelbergTheory.Part) {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) S α β (hn : 0 < n) (hm : 0 < m)
    (hu : π.Unitary) (hu' : π'.Unitary) (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat π' S β) (c : ℂ) :
    ∃ F R : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ R ∧ R c ≠ 0 ∧ (1 ≤ c.re → F c ≠ 0) ∧ (∀ s : ℂ, 1 < s.re → R s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹)
        (F s / ((s - c) ^ od π π' c * R s)) := by
  have P := hP K n m π π' S α β hn hm hu hu' hα hβ
  by_cases hD : c.re = 1 ∧ RankinSelbergTheory.Du π π' c.im
  · obtain ⟨f, L, hf, -, hL, hf0, hfL⟩ := P.2 c.im hD.2
    have hc1 : (1 : ℂ) + c.im * Complex.I = c := Complex.ext (by simp [hD.1]) (by simp)
    refine ⟨f, fun _ => 1, hf, differentiable_const _, one_ne_zero, hf0 c, fun _ _ => one_ne_zero, fun s hs => ?_⟩
    have hsc : s - c ≠ 0 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith [hD.1]
    rw [od, if_pos hD, pow_one, mul_one]
    convert hL s hs using 1
    have e : s - 1 - (c.im : ℂ) * Complex.I = s - c := by linear_combination (-1 : ℂ) * hc1
    rw [hfL s hs, e]; field_simp
  · simp only [od, if_neg hD, pow_zero, one_mul]
    by_cases hE : ∃ t, RankinSelbergTheory.Du π π' t
    · obtain ⟨t, ht⟩ := hE
      obtain ⟨f, L, hf, -, hL, hf0, hfL⟩ := P.2 t ht
      have hct : c - 1 - t * Complex.I ≠ 0 := fun e => by
        have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e
        simp at e1 e2
        exact hD ⟨by linarith, by rw [show c.im = t by linarith]; exact ht⟩
      have hs0 : ∀ s : ℂ, 1 < s.re → s - 1 - t * Complex.I ≠ 0 := fun s hs e => by
        have := congrArg Complex.re e; simp at this; linarith
      refine ⟨f, fun s => s - 1 - t * Complex.I, hf, by fun_prop, hct, hf0 c, hs0, fun s hs => ?_⟩
      convert hL s hs using 1
      rw [hfL s hs]; have := hs0 s hs; field_simp
    · push Not at hE
      obtain ⟨L, hL, -, hLS, hL0⟩ := P.1 hE
      exact ⟨L, fun _ => 1, hL, differentiable_const _, one_ne_zero, hL0 c, fun _ _ => one_ne_zero, fun s hs => by
        rw [div_one]; exact hLS s hs⟩
end
theorem entire_eq_of_eq_on_right_halfPlane {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (x₀ : ℝ) (h : ∀ s : ℂ, x₀ < s.re → f s = g s) : f = g := by
  have o : {s : ℂ | x₀ < s.re} ∈ 𝓝 ((x₀ + 1 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
    (Filter.eventually_of_mem o fun s hs => h s hs)
theorem sum_order_le_of_quotient_prod_eq {ι κ : Type} [Fintype ι] [Fintype κ] (F R : ι → ℂ → ℂ) (F' R' : κ → ℂ → ℂ) (a : ι → ℂ) (b : κ → ℂ) (c : ℂ)
    (d : ι → ℕ) (e : κ → ℕ) (hF : ∀ i, Differentiable ℂ (F i)) (hR : ∀ i, Differentiable ℂ (R i))
    (hF' : ∀ j, Differentiable ℂ (F' j)) (hR' : ∀ j, Differentiable ℂ (R' j)) (n1 : ∀ i, F i (c + a i) ≠ 0)
    (n2 : ∀ j, R' j (c + b j) ≠ 0) (x₀ : ℝ) (hc : c.re < x₀)
    (d1 : ∀ s : ℂ, x₀ < s.re → ∀ i, R i (s + a i) ≠ 0) (d2 : ∀ s : ℂ, x₀ < s.re → ∀ j, R' j (s + b j) ≠ 0)
    (H : ∀ s : ℂ, x₀ < s.re → ∏ i, (F i (s + a i) / ((s + a i - (c + a i)) ^ d i * R i (s + a i))) =
      ∏ j, (F' j (s + b j) / ((s + b j - (c + b j)) ^ e j * R' j (s + b j)))) : ∑ i, d i ≤ ∑ j, e j := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
  have dF : Differentiable ℂ fun s => (∏ i, F i (s + a i)) * ∏ j, R' j (s + b j) := by
    refine Differentiable.mul (Differentiable.fun_finsetProd fun i _ => (hF i).comp (by fun_prop))
      (Differentiable.fun_finsetProd fun j _ => (hR' j).comp (by fun_prop))
  have dG : Differentiable ℂ fun s => ((∏ j, F' j (s + b j)) * ∏ i, R i (s + a i)) * (s - c) ^ (r + 1) := by
    refine Differentiable.mul (Differentiable.mul (Differentiable.fun_finsetProd fun i _ => (hF' i).comp (by fun_prop))
      (Differentiable.fun_finsetProd fun j _ => (hR j).comp (by fun_prop))) (by fun_prop)
  have E := entire_eq_of_eq_on_right_halfPlane dF dG x₀ fun s hs => by
    have sc : s - c ≠ 0 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    have h := H s hs
    have e1 : ∀ i, s + a i - (c + a i) = s - c := fun i => by ring
    have e2 : ∀ j, s + b j - (c + b j) = s - c := fun j => by ring
    simp only [e1, e2] at h
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at h
    have p1 : (∏ i, R i (s + a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => d1 s hs i
    have p2 : (∏ j, R' j (s + b j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => d2 s hs j
    have p3 : (s - c) ^ (∑ i, d i) ≠ 0 := pow_ne_zero _ sc
    have p4 : (s - c) ^ (∑ j, e j) ≠ 0 := pow_ne_zero _ sc
    rw [div_eq_div_iff (mul_ne_zero p3 p1) (mul_ne_zero p4 p2)] at h
    have e3 : (s - c) ^ (∑ i, d i) = (s - c) ^ (∑ j, e j) * (s - c) ^ (r + 1) := by
      rw [← pow_add, hr, add_assoc]
    rw [e3] at h
    have := mul_left_cancel₀ p4 (show (s - c) ^ (∑ j, e j) * ((∏ i, F i (s + a i)) * ∏ j, R' j (s + b j)) =
      (s - c) ^ (∑ j, e j) * (((∏ j, F' j (s + b j)) * ∏ i, R i (s + a i)) * (s - c) ^ (r + 1)) by linear_combination h)
    exact this
  have E0 := congrFun E c
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero] at E0
  rcases mul_eq_zero.1 E0 with h | h
  · exact (Finset.prod_ne_zero_iff.2 fun i _ => n1 i) h
  · exact (Finset.prod_ne_zero_iff.2 fun j _ => n2 j) h
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {K : Fld} [NumberField K]
theorem eval_eq_prod_euler_factor (hG : Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (B : Isob K) (x : CF K) (v : Pl K) (hs : ∀ π ∈ B, ((uu π).loc v).Sph)
    (hx : (x.f.loc v).Sph) (s : ℂ) :
    (eulerPolynomial₂ (tens (satI B v) (sat (x.f.loc v)))).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) =
      ∏ i : B.toEnumFinset, RankinSelbergTheory.eul (sa hG (U i.1.1) v) (sa hG x v) ((SymplecticTransfer.qv v : ℂ) ^ (-(s + yy i.1.1))) := by
  have e0 : eulerPolynomial₂ (tens (satI B v) (sat (x.f.loc v))) = (B.map fun π => eulerPolynomial₂ (tens (sat (π.f.loc v)) (sat (x.f.loc v)))).prod := by
    simp only [eulerPolynomial₂, tens, satI, Multiset.bind_assoc, Multiset.map_bind, Multiset.prod_bind]
  rw [e0, Polynomial.eval_multiset_prod, Multiset.map_map, ← BaseChangeAndInduction.UnitarityOfLifts.enum_prod B]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hs _ (Multiset.mem_of_mem_toEnumFinset i.2)
  have e1 : sat ((uu i.1.1).loc v) = ms (sa hG (U i.1.1) v) := (sa_spec hG (U i.1.1) v hi).2
  have e2 : sat (x.f.loc v) = ms (sa hG x v) := (sa_spec hG x v hx).2
  have e3 := BaseChangeAndInduction.UnitarityOfLifts.tens_map_eval (sat ((uu i.1.1).loc v)) (sat (x.f.loc v)) ((SymplecticTransfer.qv v : ℂ) ^ (-(yy i.1.1 : ℂ))) 1 ((SymplecticTransfer.qv v : ℂ) ^ (-s))
  simp only [mul_one, Multiset.map_id'] at e3
  have hq := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  have h0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)
  simp only [Function.comp]
  rw [(BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation hG hE _ v hi).2, e3, e1, e2, BaseChangeAndInduction.UnitarityOfLifts.eval_tens, ← Complex.cpow_add _ _ h0]
  congr 2; ring
theorem od_dual_le_sum_od (I : In) (A B : Isob K) (x : CF K) (ux : x.f.Unitary)
    (hEq : ∀ᶠ v in cofinite, eulerPolynomial₂ (tens (satI A v) ((satI A v).map (starRingEnd ℂ))) = eulerPolynomial₂ (tens (satI B v) (sat (x.f.loc v))))
    (c : ℝ) (hc : ∀ π ∈ A, ∀ π' ∈ A, 1 ≤ c + yy π + yy π') :
    ∑ p : A.toEnumFinset × A.toEnumFinset, od (uu p.1.1.1) (uu p.2.1.1).dual ((c : ℂ) + ((yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ)) ≤
      ∑ m : B.toEnumFinset, od (uu m.1.1) x.f ((c : ℂ) + ((yy m.1.1 : ℝ) : ℂ)) := by
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  have gU : ∀ A : Isob K, ∀ᶠ w in cofinite, ∀ π ∈ A, ((uu π).loc w).Sph := fun A => by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have G := hEq.and ((gU A).and ((gU B).and (BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG x)))
  have fin := Filter.eventually_cofinite.1 G
  let S : Finset (Pl K) := fin.toFinset
  have hS : ∀ v ∉ S, _ := fun v hv => by
    by_contra h
    exact hv (fin.mem_toFinset.2 h)
  have mA : ∀ i : A.toEnumFinset, i.1.1 ∈ A := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : A.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w ((hS w hw).2.1 _ (mA i))).1
  have sB : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w ((hS w hw).2.2.1 _ (mB i))).1
  have sD : ∀ j : A.toEnumFinset, RankinSelbergTheory.Sat (uu j.1.1).dual S (sa hG (NormalisedDualForm j.1.1)) := fun j w hw =>
    (sa_spec hG (NormalisedDualForm j.1.1) w (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE _ j.1.1.2 (unitaryNormalisation_unitary _) w ((hS w hw).2.1 _ (mA j))).1).1
  have sX : RankinSelbergTheory.Sat x.f S (sa hG x) := fun w hw => (sa_spec hG x w (hS w hw).2.2.2).1
  let a : A.toEnumFinset × A.toEnumFinset → ℂ := fun p => ((yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ)
  let b : B.toEnumFinset → ℂ := fun m => ((yy m.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun p : A.toEnumFinset × A.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu p.1.1.1) (uu p.2.1.1).dual S _ _ p.1.1.1.2 p.2.1.1.2 (unitaryNormalisation_unitary _) (unitaryNormalisation_unitary _).dual (sA p.1) (sD p.2) ((c : ℂ) + a p)
  choose F' R' dF' dR' nR' nF' pR' H' using fun m : B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu m.1.1) x.f S _ _ m.1.1.2 x.2 (unitaryNormalisation_unitary _) ux (sB m) sX ((c : ℂ) + b m)
  let Y : ℝ := (∑ i : A.toEnumFinset, |yy i.1.1|) + ∑ m : B.toEnumFinset, |yy m.1.1|
  have y1 : ∀ i : A.toEnumFinset, |yy i.1.1| ≤ Y := fun i =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun i : A.toEnumFinset => |yy i.1.1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have y2 : ∀ m : B.toEnumFinset, |yy m.1.1| ≤ Y := fun m =>
    le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.single_le_sum (f := fun i : B.toEnumFinset => |yy i.1.1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m))
  have Y0 : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let x₀ : ℝ := 1 + 2 * Y + |c|
  have h1 : ∀ s : ℂ, x₀ < s.re → ∀ p, 1 < (s + a p).re := fun s hs p => by
    have e1 := abs_le.1 (y1 p.1)
    have e2 := abs_le.1 (y1 p.2)
    have e3 := abs_nonneg c
    simp only [a, Complex.add_re, Complex.ofReal_re]
    simp only [x₀] at hs
    linarith [e1.1, e2.1]
  have h2 : ∀ s : ℂ, x₀ < s.re → ∀ m, 1 < (s + b m).re := fun s hs m => by
    have e1 := abs_le.1 (y2 m)
    have e3 := abs_nonneg c
    simp only [b, Complex.add_re, Complex.ofReal_re]
    simp only [x₀] at hs
    linarith [e1.1]
  refine sum_order_le_of_quotient_prod_eq F R F' R' a b (c : ℂ) _ _ dF dR dF' dR' (fun p => nF p ?_) nR' x₀ ?_ (fun s hs p => pR p _ (h1 s hs p))
    (fun s hs m => pR' m _ (h2 s hs m)) fun s hs => ?_
  · simp only [a, Complex.add_re, Complex.ofReal_re]
    linarith [hc _ (mA p.1) _ (mA p.2)]
  · simp only [Complex.ofReal_re, x₀]
    linarith [le_abs_self c]
  · have L := hasProd_prod (s := Finset.univ) fun p _ => H p (s + a p) (h1 s hs p)
    have Rr := hasProd_prod (s := Finset.univ) fun m _ => H' m (s + b m) (h2 s hs m)
    refine HasProd.unique ?_ Rr
    convert L using 1
    funext v
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    congr 1
    have g := hS v.1 v.2
    have e1 := BaseChangeAndInduction.UnitarityOfLifts.eval_eulerFactor_isobaric_conj hG hE A v.1 g.2.1 s
    have e2 := eval_eq_prod_euler_factor hG hE B x v.1 g.2.2.1 g.2.2.2 s
    rw [g.1, e2] at e1
    refine e1.trans (Eq.trans ?_ (Fintype.prod_prod_type _).symm)
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    have e : s + (yy i.1.1 : ℂ) + (yy j.1.1 : ℂ) = s + a (i, j) := by
      simp only [a]; push_cast; ring
    rw [e]
    rfl
end AutomorphicTensorProduct
end
end
