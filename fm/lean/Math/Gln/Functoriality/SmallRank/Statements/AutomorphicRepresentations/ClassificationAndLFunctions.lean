import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.BadulescuRenardStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
section
open NumberField Matrix Filter Topology
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def StandardModuleUniqueQuotient (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (D : SD 𝕜 n), 0 < n → ∃ M, IsIrreducibleAdmissibleLieKModule M ∧
  Maps (MonoidHom.id _) D.lam M ∧ ∀ M', IsIrreducibleAdmissibleLieKModule M' → Maps (MonoidHom.id _) D.lam M' → Maps (MonoidHom.id _) M M'
def LanglandsQuotient₂ (D : SD 𝕜 n) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) :=
  Classical.epsilon fun M => IsIrreducibleAdmissibleLieKModule M ∧ Maps (MonoidHom.id _) D.lam M
def LanglandsQuotientBijective (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ n : ℕ, 0 < n →
  (∀ D D' : SD 𝕜 n, Maps (MonoidHom.id _) (LanglandsQuotient₂ D) (LanglandsQuotient₂ D') ↔
    ∃ σ : Fin D.β.r ≃ Fin D'.β.r, ∀ i, Eqv (D.d i) (D'.d (σ i))) ∧
  ∀ M, IsIrreducibleAdmissibleLieKModule M → ∃ D : SD 𝕜 n, Maps (MonoidHom.id _) (LanglandsQuotient₂ D) M
def ComplexDiscreteSeriesRankOne : Prop := ∀ (x : Md ℂ) e, InD x e → x.1 = 1
def RealDiscreteSeriesRankLeTwo : Prop := ∀ (x : Md ℝ) e, InD x e → x.1 = 1 ∨ x.1 = 2
def RealRankTwoDiscreteSeriesMem : Prop := ∀ (ε₁ : ℕ) (α₁ : ℂ) (ε₂ : ℕ) (α₂ : ℂ) (p : ℕ), 0 < p → α₁ - α₂ = p →
  ε₁ % 2 = (ε₂ + p + 1) % 2 → ∃ e, InD (eta ε₁ α₁ ε₂ α₂) e
def etaOfIntegralDifference (α₁ α₂ : ℂ) (p : ℤ) : Md ℝ :=
  if 0 < p then eta 0 α₁ (p.natAbs + 1) α₂ else eta (p.natAbs + 1) α₂ 0 α₁
def RealRankTwoDiscreteSeriesSurj : Prop := ∀ (x : Md ℝ) e, InD x e → x.1 = 2 →
  ∃ (α₁ α₂ : ℂ) (p : ℤ), p ≠ 0 ∧ α₁ - α₂ = p ∧ Eqv x (etaOfIntegralDifference α₁ α₂ p)
def RealRankTwoDiscreteSeriesSymm : Prop := ∀ (α₁ α₂ : ℂ) (p : ℤ), p ≠ 0 → α₁ - α₂ = p → Eqv (etaOfIntegralDifference α₁ α₂ p) (etaOfIntegralDifference α₂ α₁ (-p))
end AutomorphicRepresentationsGL.BadulescuRenardClassification
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis SymmetricPowerDeduction.Loc
structure EssentiallyCuspidalLeviDatum (K : Type) [Field K] [NumberField K] (n : ℕ) where
  β : SymplecticTransfer.Blocks n
  m : Fin β.r → ℕ
  o : ∀ i, Fin (m i) ≃o β.B i
  ρ : ∀ i, Cusp K (Fin (m i))
  un : ∀ i, (ρ i).Unitary
  a : Fin β.r → ℝ
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def EssentiallyCuspidalLeviDatum.f (x : EssentiallyCuspidalLeviDatum K n) (i) : Cusp K (Fin (x.m i)) := (x.ρ i).twAbs (x.a i)
def EssentiallyCuspidalLeviDatum.IsUnramifiedSubquotient (x : EssentiallyCuspidalLeviDatum K n) (v : AdelicSymplecticBasics.Pl K) (τ : Rp (GLv (Fin n) v)) : Prop := τ.Good ∧ τ.Sph ∧
  IsSubquotientRep (ParabolicInducedSpace x.β (fun i => reidx (x.o i).symm.toEquiv ((x.f i).loc v)) 0) τ
end
def CuspidalSupportUniqueness : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x y : EssentiallyCuspidalLeviDatum K n) (V : Finset (AdelicSymplecticBasics.Pl K)),
  0 < n → (∀ v ∉ V, (∀ i, ((x.f i).loc v).Sph) ∧ (∀ i, ((y.f i).loc v).Sph) ∧
    ∀ τ τ', x.IsUnramifiedSubquotient v τ → y.IsUnramifiedSubquotient v τ' → IsIsomorphicRep τ τ') →
  ∃ e : Fin x.β.r ≃ Fin y.β.r, ∀ i, ∃ h : y.m (e i) = x.m i, CuspIsometricEquivalent (x.f i) (h ▸ y.f (e i))
def CuspidalBaseChangeExists : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  ∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → ¬ CuspIsometricEquivalent π (π.tw η) →
    ∃ π' : Cusp k' (Fin n), π'.Unitary ∧ WLiftH π ![π'] ∧ CuspIsometricEquivalent π' (π'.cj σ)
def InvariantCuspidalDescent : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  ∀ (n : ℕ) (π' : Cusp k' (Fin n)), 0 < n → π'.Unitary → CuspIsometricEquivalent π' (π'.cj σ) →
    (∃ π : Cusp k (Fin n), π.Unitary ∧ WLiftH π ![π']) ∧ ∀ π₁ π₂ : Cusp k (Fin n), π₁.Unitary → π₂.Unitary →
      WLiftH π₁ ![π'] → WLiftH π₂ ![π'] → ∃ i : ℕ, CuspIsometricEquivalent π₂ ((fun π => π.tw η)^[i] π₁)
def CyclicAutomorphicInductionExists : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  ∀ (m : ℕ) (π' : Cusp k' (Fin m)), 0 < m → π'.Unitary → ¬ CuspIsometricEquivalent π' (π'.cj σ) → ∃ π : Cusp k (Fin (m * d)),
    π.Unitary ∧ WLiftH π (fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm) ∧ CuspIsometricEquivalent π (π.tw η)
def SymSquareHolomorphySomeSet : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (r : ℕ) (π : Cusp K.K (Fin r)) (ω : Hecke K.K) (u : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℝ),
  2 ≤ r → Cen π.1 0 → π.IsCC ω →
  (∀ w (y : ℝˣ), (ω.re (rp w) y : ℂ) ^ 2 = ((|(y : ℝ)| : ℝ) : ℂ) ^ (u w * Complex.I)) →
  ∃ S : Finset (SymmetricPowerDeduction.Pl K), (∀ w, Sum.inr w ∈ S) ∧ (∀ v, Sum.inl v ∉ S → (π.loc v).Sph) ∧
    ∀ α, HeckeS π S α → ∃ (N : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℕ) (F : ℂ → ℂ) (x₀ : ℝ), DifferentiableOn ℂ F {0, 1}ᶜ ∧
      ∀ s : ℂ, x₀ < s.re → ∃ a, SymAt S α s a ∧
        F s = a * ∏ w, (Complex.Gammaℝ (r * s - r + 1 + u w * Complex.I))⁻¹ ^ N w
def PartialSymSquareMeromorphic : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π : Cusp K.K (Fin n)) (S : Finset (SymmetricPowerDeduction.Pl K)) α, 2 ≤ n → Cen π.1 0 →
  (∀ w, Sum.inr w ∈ S) → HeckeS π S α →
  ∃ (L : ℂ → ℂ) (x₀ : ℝ), MeromorphicOn L Set.univ ∧ ∀ s : ℂ, x₀ < s.re → SymAt S α s (L s)
def PartialSymExtSquareNonvanishing : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π : Cusp K.K (Fin n)) (S : Finset (SymmetricPowerDeduction.Pl K)) α (L : ℂ → ℂ)
  (x₀ : ℝ), 0 < n → π.Unitary → (∀ w, Sum.inr w ∈ S) → HeckeS π S α → MeromorphicOn L Set.univ →
  (∀ s : ℂ, x₀ < s.re → SymAt S α s (L s)) → ∀ s : ℂ, s.re = 1 → meromorphicOrderAt L s ≤ 0
def AreRankinSelbergLocalFactors {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ} (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) (P Pd : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ)
    (ε : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ → ℂ) : Prop := ∀ v, HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)
def RankinSelbergContinuationAndFE : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n m : ℕ) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) P Pd ε P' Pd' ε',
  0 < n → 0 < m → π.Unitary → π'.Unitary → AreRankinSelbergLocalFactors π π' P Pd ε → AreRankinSelbergLocalFactors π.dual π'.dual P' Pd' ε' →
  ∃ L L' : ℂ → ℂ, MeromorphicNFOn L Set.univ ∧ MeromorphicNFOn L' Set.univ ∧
    Cont P (tR π π') 1 L ∧ Cont P' (tR π.dual π'.dual) 1 L' ∧ ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
      L s = (∏ᶠ v, ε v s) * (∏ w, parameterEpsilon (tR π π' w) s) * L' (1 - s)
def RankinSelbergEntire : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n m : ℕ) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) P Pd ε,
  0 < n → 0 < m → π.Unitary → π'.Unitary → AreRankinSelbergLocalFactors π π' P Pd ε →
  (∀ (h : n = m) (t : ℂ), ¬ CuspIsometricEquivalent π' (h ▸ π.dual.twAbs t)) → ∃ L, Differentiable ℂ L ∧ Cont P (tR π π') 1 L
def RankinSelbergPoles : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π π' : Cusp K.K (Fin n)) P Pd ε,
  0 < n → π.Unitary → π'.Unitary → AreRankinSelbergLocalFactors π π' P Pd ε → CuspIsometricEquivalent π' π.dual →
  ∃ L, DifferentiableOn ℂ L {0, 1}ᶜ ∧ Cont P (tR π π') 1 L ∧
    meromorphicOrderAt L 0 = (-1 : ℤ) ∧ meromorphicOrderAt L 1 = (-1 : ℤ)
def RankinSelbergBoundedInStrips : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n m : ℕ) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) P Pd ε (L : ℂ → ℂ),
  0 < n → 0 < m → Cen π.1 0 → Cen π'.1 0 → AreRankinSelbergLocalFactors π π' P Pd ε → Differentiable ℂ L → Cont P (tR π π') 1 L →
  ∀ a b : ℝ, ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ s : ℂ, e ≤ |s.im| → a ≤ s.re → s.re ≤ b → ‖s * (s - 1) * L s‖ ≤ C
end AutomorphicRepresentationsGL
end
end
section
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis
structure CyclicExtensionNormCharacter (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (σ : k' ≃+* k') (η : Hecke k) : Prop where
  le : k ≤ k'
  fix : ∀ a : k', σ a = a ↔ (a : Qb) ∈ k
  ord : orderOf σ = d
  ker : ∀ a, η.χ a = 1 ↔ ∃ u, ∃ b ∈ NmI k k', a = WeilDeligneTheory.principalIdele₄ k u * b
def IsLocalConstituentOfInduced {K : Type} [Field K] [NumberField K] {n m : ℕ} (β : SymplecticTransfer.Blocks n) (o : ∀ i, Fin m ≃o β.B i)
    (Pi : Fin β.r → Cusp K (Fin m)) (w : AdelicSymplecticBasics.Pl K) (τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  τ.Good ∧ AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β (fun i => reidx (o i).symm.toEquiv ((Pi i).loc w)) 0) τ
def LiftInd {k k' : Fld} [NumberField k] [NumberField k'] {n m r : ℕ} (π : Cusp k (Fin n))
    (Pi : Fin r → Cusp k' (Fin m)) : Prop := ∃ (β : SymplecticTransfer.Blocks n) (h : β.r = r) (o : ∀ i, Fin m ≃o β.B i)
  (B : Finset ℕ), ∀ P hP, Off B P → ∃ (t t' : Fin n → ℂ) (τ : _),
    IsLocalConstituentOfInduced β o (fun i => Pi (i.cast h)) (ptk k' P hP).v τ ∧
    HeckeM (π.loc (ptk k P hP).v) t ∧ HeckeM τ t' ∧ (ms t).map (· ^ relativeResidueDegree₂ k k' P) = ms t'
def CuspidalBaseChangeExistsNormChar : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → ¬ CuspIsometricEquivalent π (π.tw η) →
    ∃ π' : Cusp k' (Fin n), π'.Unitary ∧ WLiftH π ![π'] ∧ CuspIsometricEquivalent π' (π'.cj σ)
def SelfTwistBaseChangeNormChar : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → CuspIsometricEquivalent π (π.tw η) → ∃ (m : ℕ) (π' : Cusp k' (Fin m)),
    n = m * d ∧ π'.Unitary ∧ ¬ CuspIsometricEquivalent π' (π'.cj σ) ∧ LiftInd π fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm
def InvariantCuspidalDescentNormChar : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (n : ℕ) (π' : Cusp k' (Fin n)), 0 < n → π'.Unitary → CuspIsometricEquivalent π' (π'.cj σ) →
    (∃ π : Cusp k (Fin n), π.Unitary ∧ WLiftH π ![π']) ∧ ∀ π₁ π₂ : Cusp k (Fin n), π₁.Unitary → π₂.Unitary →
      WLiftH π₁ ![π'] → WLiftH π₂ ![π'] → ∃ i : ℕ, CuspIsometricEquivalent π₂ ((fun π => π.tw η)^[i] π₁)
def AutomorphicInductionExistsNormChar : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) σ η, CyclicExtensionNormCharacter k k' d σ η → d.Prime →
  ∀ (m : ℕ) (π' : Cusp k' (Fin m)), 0 < m → π'.Unitary → ¬ CuspIsometricEquivalent π' (π'.cj σ) → ∃ π : Cusp k (Fin (m * d)),
    π.Unitary ∧ LiftInd π (fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm) ∧ CuspIsometricEquivalent π (π.tw η)
end AutomorphicRepresentationsGL
end
end
