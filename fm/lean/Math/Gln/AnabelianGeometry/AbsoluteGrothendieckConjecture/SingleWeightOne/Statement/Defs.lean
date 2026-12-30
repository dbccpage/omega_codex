import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.MultivariableSenOperator.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def TateBoundEveryLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)),
    (∀ σ, S.chi σ = inertiaCyclotomicChar p σ) → (∀ a : ℤ_[p], S.ι a = (rankOneBaseCp p).ι a) → openSubgroupLatticeActionStatement S

def isHodgeTateLatticeAction (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])) : Prop :=
  (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
  (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) ∧
  Continuous c0 ∧ (∀ l, Continuous (up l)) ∧
  (∀ a, c0 a = 0 → a = 0) ∧
  (∀ σ a, c0 (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • c0 a) ∧
  (∀ σ l a, up l (act σ a) = σ • up l a) ∧
  ∀ (lc : ℂ_[p]) (lu : Fin e → ℂ_[p]), (∀ a, lc * c0 a + ∑ l, lu l * up l a = 0) →
    lc = 0 ∧ lu = 0

def AvoidsExpRadiusMulPrimePowers (e : ℕ) (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) : Prop :=
  ∀ (a : padicRationalSpace p (1 + e)) (k : ℤ), ‖c0 a‖ ≠ expConvergenceRadius p * (p : ℝ) ^ k

def isBaseBuiltFromLattice (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))
    (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) : Prop :=
  S.C = ⊤ ∧ S.F' = ⊤ ∧ (∀ σ, S.chi σ = inertiaCyclotomicChar p σ) ∧ (∀ a, S.ι a = (rankOneBaseCp p).ι a) ∧
  S.d = 0 ∧ (∀ j, S.ta j = 1) ∧ ∃ (hh : S.h = 1 + e) (he : S.e = e),
    (∀ σ a, S.act σ (a ∘ Fin.cast hh) = act σ a ∘ Fin.cast hh) ∧
    (∀ a, S.c 0 (a ∘ Fin.cast hh) = c0 a) ∧
    ∀ l a, S.up l (a ∘ Fin.cast hh) = up (Fin.cast he l) a

def isMultiplicativeGroupLeaf (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  ∃ hg : S.g = S.h,
    (∀ i : Fin S.g, Y.ua (Pi.single (Fin.cast hg i) 1) = 1 + X i) ∧
    (∀ (σ : padicInertiaSubgroup p) (i : Fin S.g),
      Y.act σ (X i) = Y.ua (S.act σ (Pi.single (Fin.cast hg i) 1)) - 1) ∧
    (∀ i, L.pp i = (1 + X i) ^ p - 1) ∧
    ∀ i, Y.ds (X i) = C (S.c 0 (Pi.single (Fin.cast hg i) 1)) * (1 + X i)

abbrev padicIntMvPowerSeries (h : ℕ) : Type := MvPowerSeries (Fin h) ℤ_[p]

def onePlusXPadicPow {h : ℕ} (i : Fin h) (a : ℤ_[p]) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun _ : Fin 1 => (X i : padicIntMvPowerSeries p h)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)

def latticeActionMatrixEntry {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (i j : Fin h) : ℤ_[p] :=
  if hx : ‖act σ (Pi.single i 1) j‖ ≤ 1 then ⟨act σ (Pi.single i 1) j, hx⟩ else 0

def latticeActionSubst {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin h => (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1) f

def padicSeriesMaximalIdeal (h : ℕ) : Ideal (padicIntMvPowerSeries p h) :=
  Ideal.span (insert (C (p : ℤ_[p])) (Set.range fun i : Fin h => (X i : padicIntMvPowerSeries p h)))

def padicSeriesTaylorCoeff {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) : ℂ_[p] :=
  ∑' J : Fin h →₀ ℕ, (rankOneBaseCp p).ι (coeff J f) *
    ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)

def padicSeriesVecJet {h R : ℕ} (k : ℕ) (z : Fin h → ℂ_[p]) (m : Fin R → padicIntMvPowerSeries p h) :
    Fin R → (Fin h →₀ ℕ) → ℂ_[p] :=
  fun r I => if multiIndexTotalDegree I ≤ k then padicSeriesTaylorCoeff p z (m r) I else 0

def hasGaloisHodgeTateJetsCocycle (h R : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ U 1 = 1 ∧
  (∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (latticeActionSubst p act σ)) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k) ∧
  ∀ (n : ℕ) (z : Fin h → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) → ∀ k : ℕ,
    ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ H0 ∧
      (∀ σ ∈ Hz, isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
        ∀ i j, (p : ℤ_[p]) ^ n ∣ latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0) ∧
      ∃ (N K : ℕ) (c : Fin N → Fin K → ℂ_[p]) (m : Fin N → Fin K → Fin R → padicIntMvPowerSeries p h)
        (w : Fin N → ℕ),
        (k = 0 → ∀ l, w l ≤ 1) ∧
        (∀ σ ∈ Hz, ∀ l, ∑ q, (σ • c l q) • padicSeriesVecJet p k z
            ((U σ).mulVec fun r => latticeActionSubst p act σ (m l q r)) =
          ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • ∑ q, c l q • padicSeriesVecJet p k z (m l q)) ∧
        ∀ v : Fin R → (Fin h →₀ ℕ) → ℂ_[p], (∀ r I, k < multiIndexTotalDegree I → v r I = 0) →
          v ∈ Submodule.span ℂ_[p]
            (Set.range fun l => ∑ q, c l q • padicSeriesVecJet p k z (m l q))

section Leaf

variable {p} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)

def padicSeriesToLeafSeries {h : ℕ} (hg : S.g = h) (f : padicIntMvPowerSeries p h) : S.PS :=
  fun I => S.ι (coeff (Finsupp.equivMapDomain (finCongr hg) I) f)

def cocycleTwistedAction₂ {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS) (σ : padicInertiaSubgroup p)
    (v : Fin R → S.PS) : Fin R → S.PS :=
  (U σ).mulVec fun i => Y.act σ (v i)

def hasTwistedActionDerivative (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS) (v w : Fin R → S.PS) : Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → cocycleTwistedAction₂ Y U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        C (S.ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (cocycleTwistedAction₂ Y U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def isSenOperatorAtRadius₃ (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS) (T : Matrix (Fin R) (Fin R) S.PS) : Prop :=
  (∀ v w, hasTwistedActionDerivative Y r H U v w → w = fun i => Y.sF * Y.ds (v i) + (T.mulVec v) i) ∧
  ∀ v : Fin R → S.PS, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → S.PS),
      (∀ l, ∃ w, hasTwistedActionDerivative Y r H U (u l) w) ∧
      vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε

def IsPinnedSenData {h R : ℕ} (hg : S.g = h) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (D : senModuleData S L Y) : Prop :=
  ∃ hR : D.R = R, D.H ≤ H0 ∧
    (∀ σ ∈ D.H, ∀ i j, D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = padicSeriesToLeafSeries hg (U σ i j)) ∧
    ∀ n : ℕ, isSenOperatorAtRadius₃ Y (torsionPointRadius p n) D.H (fun σ => (U σ).map (padicSeriesToLeafSeries hg))
      fun i j => D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j)

end Leaf

def ExistsWeightOneBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
    isHodgeTateLatticeAction p e act c0 up → AvoidsExpRadiusMulPrimePowers p e c0 →
    ∃ S : W4Base p ℂ_[p] (padicInertiaSubgroup p), isBaseBuiltFromLattice p e act c0 up S ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables

def ExistsMultiplicativeLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))
    (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)),
    isHodgeTateLatticeAction p e act c0 up → isBaseBuiltFromLattice p e act c0 up S → W4Norm S → S.sDom →
    ∃ (L : LeafData S) (Y : leafFunctionData S L), isMultiplicativeGroupLeaf p S L Y ∧
      ∃ C0 : ℝ, ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm (Y.dA n x) ≤ C0 * S.snorm x

def ExistsSenOperatorOnMultLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))
    (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateLatticeAction p e act c0 up → isBaseBuiltFromLattice p e act c0 up S → W4Norm S → S.sDom →
    isMultiplicativeGroupLeaf p S L Y → ∀ (hg : S.g = 1 + e) (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (1 + e))),
    hasGaloisHodgeTateJetsCocycle p (1 + e) R act H0 U →
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (T : Matrix (Fin R) (Fin R) S.PS) (n1 : ℕ) (c : ℝ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
      (∀ σ ∈ H, (U σ).map (padicSeriesToLeafSeries hg) * T.map (Y.act σ) =
        ((U σ).map (padicSeriesToLeafSeries hg)).map (fun f => Y.sF * Y.ds f) + T * (U σ).map (padicSeriesToLeafSeries hg)) ∧
      L.n0 ≤ n1 ∧
      (∀ n, n1 ≤ n → ∀ i j, S.snorm (Y.jt n (T i j)) ≤ (p : ℝ) ^ ((n : ℝ) + c)) ∧
      ∀ n : ℕ, isSenOperatorAtRadius₃ Y (torsionPointRadius p n) H (fun σ => (U σ).map (padicSeriesToLeafSeries hg)) T

def JetConditionOnMultLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))
    (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateLatticeAction p e act c0 up → isBaseBuiltFromLattice p e act c0 up S → W4Norm S → S.sDom →
    isMultiplicativeGroupLeaf p S L Y → ∀ (hg : S.g = 1 + e) (R : ℕ) (H0 H : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (1 + e))) (T : Matrix (Fin R) (Fin R) S.PS),
    hasGaloisHodgeTateJetsCocycle p (1 + e) R act H0 U → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
    (∀ n : ℕ, isSenOperatorAtRadius₃ Y (torsionPointRadius p n) H (fun σ => (U σ).map (padicSeriesToLeafSeries hg)) T) →
    ∃ n1 : ℕ, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p S.h) ℂ_[p], (∀ t ∈ S.T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map S.E + T.map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def singleWeightOneLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])),
    isHodgeTateLatticeAction p e act c0 up → AvoidsExpRadiusMulPrimePowers p e c0 →
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L) (hg : S.g = 1 + e),
      isBaseBuiltFromLattice p e act c0 up S ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables ∧ openSubgroupLatticeActionStatement S ∧
      isMultiplicativeGroupLeaf p S L Y ∧ (∀ N : leafBundle S L Y, leafBundleDecomposes N) ∧
      ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
        (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (1 + e))),
        hasGaloisHodgeTateJetsCocycle p (1 + e) R act H0 U →
        ∃ D : senModuleData S L Y, IsPinnedSenData Y hg H0 U D ∧
          ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS, ∃ N : leafBundle S L Y,
            leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

end

end AbsoluteGrothendieck.MultivariableSenOperator.Stmt
