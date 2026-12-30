import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.BaseField

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

section Over

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure liesOverOpenImage (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (S : W4Base p Cp G) where
  io : ℂ_[p] →+* Cp
  io_norm : ∀ x, ‖io x‖ = ‖x‖
  memIffMemRangeEmbedding : ∀ y : Cp, y ∈ S.C ↔ ∃ x, io x = y
  res : G →* padicInertiaSubgroup p
  res_cont : Continuous res
  res_open : IsOpen ((res.range : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p))
  io_equiv : ∀ (σ : G) (x : ℂ_[p]), σ • io x = io (res σ • x)
  chi_eq : ∀ σ, S.chi σ = inertiaCyclotomicChar p (res σ)
  ι_eq : ∀ a, S.ι a = io ((rankOneBaseCp p).ι a)
  hd : S.d = d
  he : S.e = e
  hh : S.h = d + 1 + e
  act_eq : ∀ σ a, S.act σ (a ∘ Fin.cast hh) = act (res σ) a ∘ Fin.cast hh
  c_eq : ∀ j a, S.c (Fin.cast (congrArg (· + 1) hd).symm j) (a ∘ Fin.cast hh) = io (c j a)
  up_eq : ∀ l a, S.up (Fin.cast he.symm l) (a ∘ Fin.cast hh) = io (up l a)
  smul_parameter_eq : ∀ (σ : G) j, σ • S.ta j = S.ta j
  De_of : ∀ σ : G, (∀ x ∈ S.C, σ • x = x) → σ ∈ S.De

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {S : W4Base p Cp G} {L : LeafData S}

def openImagePadicIntPullback (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    S.PS :=
  MvPowerSeries.subst (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1)
    (MvPowerSeries.map S.ι f)

def openImagePadicComplexPullback (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    S.PS :=
  MvPowerSeries.subst (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1)
    (MvPowerSeries.map O.io f)

def openImageSenDataCompat (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (H0 : Subgroup (padicInertiaSubgroup p))
    {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (D : senModuleData S L Y) : Prop :=
  ∃ hR : D.R = R, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (n1 : ℕ) (c' : ℝ),
    isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' ∧ D.H = H1.comap O.res ∧
    (∀ σ ∈ D.H, ∀ i j,
      D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = openImagePadicIntPullback O Y (U (O.res σ) i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = openImagePadicComplexPullback O Y (T0 i j)

end Over

def openImageLeafConclusion (p : ℕ) [Fact p.Prime] (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : liesOverOpenImage d e act c up S) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  (∀ N : leafBundle S L Y, leafBundleDecomposes N) ∧
  ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∃ D : senModuleData S L Y, openImageSenDataCompat O Y H0 U D ∧
      ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS, ∃ N : leafBundle S L Y,
        leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

def fullRankGaussPointTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up → SupAvoidsOmegaTimesPowersOfP p d e c →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : baseLyingOverHodgeTateDatum d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : baseLyingOverHodgeTateDatum d e act c up S),
      W4Norm S → S.sDom →
      openSubgroupLatticeActionStatement S ∧ ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        GaussLeafConclusion p d e act c up F S O L Y

def ramifiedBaseTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : liesOverOpenImage d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : liesOverOpenImage d e act c up S),
      W4Norm S → S.sDom → S.taAreMonomialVariables →
      openSubgroupLatticeActionStatement S ∧ ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        openImageLeafConclusion p d e act c up F S O L Y

def openImageGaussPointTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : liesOverOpenImage d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : liesOverOpenImage d e act c up S),
      W4Norm S → S.sDom →
      openSubgroupLatticeActionStatement S ∧ ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        openImageLeafConclusion p d e act c up F S O L Y

def smallTranslationPreservesNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
      (∀ j, δ j ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) → (∀ l, δ' l ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
      (∀ j, ‖δ j‖ ≤ ρ) → (∀ l, ‖δ' l‖ ≤ ρ) →
      ∀ Y : padicRationalSpace p S.h → Cp, (∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) →
        (∀ t ∈ S.T, Y t = AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.normedFieldExpSeries (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.lieCoordPairing S t δ δ')) →
        ∀ (s : Finset (padicRationalSpace p S.h)) (cf : padicRationalSpace p S.h → Cp), (∀ b ∈ s, b ∈ S.lat n) →
          (∀ b ∈ s, cf b ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
          S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * cf b))) =
            S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (cf b)))

def existsRamifiedBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up →
    ∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : liesOverOpenImage d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables

def ramifiedBaseExample : Prop :=
  ∀ [Fact (Nat.Prime 3)], ∃ (act : padicInertiaSubgroup 3 →* (padicRationalSpace 3 (0 + 1 + 1) ≃ₗ[ℚ_[3]] padicRationalSpace 3 (0 + 1 + 1)))
    (c : Fin (0 + 1) → (padicRationalSpace 3 (0 + 1 + 1) →+ ℂ_[3])) (up : Fin 1 → (padicRationalSpace 3 (0 + 1 + 1) →+ ℂ_[3])),
    isHodgeTateDatum 3 0 1 act c up ∧ ¬ SupAvoidsOmegaTimesPowersOfP 3 0 1 c

def fullRankExample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p),
    ∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
      (_ : baseLyingOverHodgeTateDatum 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ ¬ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S S.C

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
