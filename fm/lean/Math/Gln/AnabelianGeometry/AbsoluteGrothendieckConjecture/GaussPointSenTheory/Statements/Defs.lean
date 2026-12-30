import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  MvPowerSeries Filter Topology

noncomputable section

section Input

variable (p : ℕ) [Fact p.Prime]

def isHodgeTateDatum (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) : Prop :=
  (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (d + 1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
  (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) ∧
  (∀ j, Continuous (c j)) ∧ (∀ l, Continuous (up l)) ∧
  (∀ a, (∀ j, c j a = 0) → a = 0) ∧
  (∀ σ j a, c j (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • c j a) ∧
  (∀ σ l a, up l (act σ a) = σ • up l a) ∧
  ∀ (lc : Fin (d + 1) → ℂ_[p]) (lu : Fin e → ℂ_[p]),
    (∀ a, ∑ j, lc j * c j a + ∑ l, lu l * up l a = 0) → lc = 0 ∧ lu = 0

def SupAvoidsOmegaTimesPowersOfP (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) : Prop :=
  ∀ (a : padicRationalSpace p (d + 1 + e)) (k : ℤ), (⨆ j, ‖c j a‖) ≠ expConvergenceRadius p * (p : ℝ) ^ k

end Input

section Ah

variable (p : ℕ) [Fact p.Prime]

abbrev padicComplexPowerSeries (h : ℕ) : Type := MvPowerSeries (Fin h) ℂ_[p]

def logOneAddX₂ {h : ℕ} (i : Fin h) : padicComplexPowerSeries p h := fun I =>
  if I = Finsupp.single i (I i) ∧ 0 < I i then (-1 : ℂ_[p]) ^ (I i + 1) / (I i : ℂ_[p]) else 0

def isLogHodgeTateDecomposition (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) : Prop :=
  ∀ i : Fin (d + 1 + e), logOneAddX₂ p i =
    ∑ j, C (c j (Pi.single i 1)) * th j + ∑ l, C (up l (Pi.single i 1)) * u l

def senDerivation₂ (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) :
    padicComplexPowerSeries p (d + 1 + e) :=
  ∑ i, (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i f

def inertiaPowerSeriesAction {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  MvPowerSeries.subst
    (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1))
    (fun I => σ • coeff I f : padicComplexPowerSeries p h)

def cocycleOverPadicComplex {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) :
    Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h) :=
  (U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)

def inertiaTwistedVectorAction {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (v : Fin R → padicComplexPowerSeries p h) : Fin R → padicComplexPowerSeries p h :=
  (cocycleOverPadicComplex p U σ).mulVec fun i => inertiaPowerSeriesAction p act σ (v i)

def hasSenDerivativePowerSeries {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (r : ℝ)
    (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (v w : Fin R → padicComplexPowerSeries p h) : Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → inertiaTwistedVectorAction p act U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (inertiaTwistedVectorAction p act U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def isSenOperatorPowerSeriesAtRadius (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  (∀ v w, hasSenDerivativePowerSeries p act r H U v w → w = fun i => senDerivation₂ p d e c th (v i) + (T0.mulVec v) i) ∧
  ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → padicComplexPowerSeries p (d + 1 + e)),
      (∀ l, ∃ w, hasSenDerivativePowerSeries p act r H U (u l) w) ∧
      vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε

def isSenOperatorPowerSeries (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    {R : ℕ} (H0 H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ) : Prop :=
  IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H0 ∧
  (∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) ∧
  (∀ n, n1 ≤ n → ∀ i j, polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p n) (T0 i j) ≤
    (p : ℝ) ^ ((n : ℝ) + c')) ∧
  (∃ th u, isLogHodgeTateDecomposition p d e c up th u) ∧
  ∀ th u, isLogHodgeTateDecomposition p d e c up th u →
    (∀ σ ∈ H1, cocycleOverPadicComplex p U σ * T0.map (inertiaPowerSeriesAction p act σ) =
      (cocycleOverPadicComplex p U σ).map (senDerivation₂ p d e c th) + T0 * cocycleOverPadicComplex p U σ) ∧
    ∀ n : ℕ, isSenOperatorPowerSeriesAtRadius p d e act c th (torsionPointRadius p n) H1 U T0

end Ah

structure completeAlgClosedFieldWithAction (p : ℕ) [Fact p.Prime] where
  Cp : Type
  instNF : NontriviallyNormedField Cp
  instUltrametric : IsUltrametricDist Cp
  instCS : CompleteSpace Cp
  instAlgClosed₂ : IsAlgClosed Cp
  charZeroInstance : CharZero Cp
  G : Type
  instGr : Group G
  instTopologicalSpace₂ : TopologicalSpace G
  instIsTopologicalGroup₂ : IsTopologicalGroup G
  instMulSemiringAction₂ : MulSemiringAction G Cp

attribute [instance] completeAlgClosedFieldWithAction.instNF completeAlgClosedFieldWithAction.instUltrametric completeAlgClosedFieldWithAction.instCS completeAlgClosedFieldWithAction.instAlgClosed₂
  completeAlgClosedFieldWithAction.charZeroInstance completeAlgClosedFieldWithAction.instGr completeAlgClosedFieldWithAction.instTopologicalSpace₂ completeAlgClosedFieldWithAction.instIsTopologicalGroup₂ completeAlgClosedFieldWithAction.instMulSemiringAction₂

section Over

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure baseLyingOverHodgeTateDatum (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (S : W4Base p Cp G) where
  io : ℂ_[p] →+* Cp
  io_norm : ∀ x, ‖io x‖ = ‖x‖
  memIffMemRangeEmbedding : ∀ y : Cp, y ∈ S.C ↔ ∃ x, io x = y
  res : G →* padicInertiaSubgroup p
  res_cont : Continuous res
  res_onto : Function.Surjective res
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

def LeafDerivationBound (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm (Y.dA n x) ≤ C0 * S.snorm x

def scholzeWeinsteinLeafExists (S : W4Base p Cp G) : Prop :=
  ∃ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {S : W4Base p Cp G} {L : LeafData S}

def leafPullback₂ (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    S.PS :=
  MvPowerSeries.subst (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1)
    (MvPowerSeries.map S.ι f)

def leafPullbackCp (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    S.PS :=
  MvPowerSeries.subst (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1)
    (MvPowerSeries.map O.io f)

def IsGaussPointSenData (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (H0 : Subgroup (padicInertiaSubgroup p))
    {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (D : senModuleData S L Y) : Prop :=
  ∃ hR : D.R = R, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (n1 : ℕ) (c' : ℝ),
    isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' ∧ D.H = H1.comap O.res ∧
    (∀ σ ∈ D.H, ∀ i j,
      D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = leafPullback₂ O Y (U (O.res σ) i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = leafPullbackCp O Y (T0 i j)

end Over

def ExistsGaussPointBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up → SupAvoidsOmegaTimesPowersOfP p d e c →
    ∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : baseLyingOverHodgeTateDatum d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables

def tateBoundOnBasesOver : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G),
    baseLyingOverHodgeTateDatum d e act c up S → openSubgroupLatticeActionStatement S

def ExistsSenOperatorOnPowerSeries : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ)
      (c' : ℝ), isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c'

def SenOperatorOnGaussLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom → S.taAreMonomialVariables →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U → isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' →
      IsOpen ((H1.comap O.res : Subgroup F.G) : Set F.G) ∧
      (∀ r ∈ admissibleNormRadii F.Cp p, ∀ i j, leafPullbackCp O Y (T0 i j) ∈ tateAlgebraEqualRadius F.Cp S.g r) ∧
      (∀ σ ∈ H1.comap O.res, (U (O.res σ)).map (leafPullback₂ O Y) * (T0.map (leafPullbackCp O Y)).map (Y.act σ) =
        ((U (O.res σ)).map (leafPullback₂ O Y)).map (fun f => Y.sF * Y.ds f) +
          T0.map (leafPullbackCp O Y) * (U (O.res σ)).map (leafPullback₂ O Y)) ∧
      ∃ (n2 : ℕ) (c'' : ℝ), L.n0 ≤ n2 ∧
        ∀ n, n2 ≤ n → ∀ i j, S.snorm (Y.jt n (leafPullbackCp O Y (T0 i j))) ≤ (p : ℝ) ^ ((n : ℝ) + c'')

def JetConditionOnGaussLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom → S.taAreMonomialVariables →
    ∀ (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
      (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ) (c' : ℝ),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U → isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' →
    ∃ n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p S.h) F.Cp, (∀ t ∈ S.T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map S.E + (T0.map (leafPullbackCp O Y)).map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0)

def GaussLeafConclusion (p : ℕ) [Fact p.Prime] (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  (∀ N : leafBundle S L Y, leafBundleDecomposes N) ∧
  ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∃ D : senModuleData S L Y, IsGaussPointSenData O Y H0 U D ∧
      ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS, ∃ N : leafBundle S L Y,
        leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

def GaussPointTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up → SupAvoidsOmegaTimesPowersOfP p d e c →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : baseLyingOverHodgeTateDatum d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : baseLyingOverHodgeTateDatum d e act c up S),
      W4Norm S → S.sDom → S.taAreMonomialVariables →
      openSubgroupLatticeActionStatement S ∧ ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        GaussLeafConclusion p d e act c up F S O L Y

def GaussPointTheoremOfLeafInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    isHodgeTateDatum p d e act c up → SupAvoidsOmegaTimesPowersOfP p d e c →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : baseLyingOverHodgeTateDatum d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : baseLyingOverHodgeTateDatum d e act c up S),
      W4Norm S → S.sDom → S.taAreMonomialVariables →
      openSubgroupLatticeActionStatement S ∧ (scholzeWeinsteinLeafExists S → ∃ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ),
        LeafDerivationBound S L Y C0 ∧ GaussLeafConclusion p d e act c up F S O L Y)

section Inst

variable (p : ℕ) [Fact p.Prime]

def cyclotomicTwistAction₂ : padicInertiaSubgroup p →* (padicRationalSpace p (1 + 1 + 0) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + 1 + 0)) :=
  (DistribMulAction.toModuleAut ℚ_[p] (padicRationalSpace p (1 + 1 + 0))).comp
    ((Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).comp (inertiaCyclotomicChar p))

def coordinateCharacterToPadicComplex : Fin (1 + 1) → (padicRationalSpace p (1 + 1 + 0) →+ ℂ_[p]) := fun j =>
  { toFun := fun a => algebraMap ℚ_[p] ℂ_[p] (a ⟨j.1, by omega⟩)
    map_zero' := by simp
    map_add' := fun a b => by simp }

def TateTwistSquareGaussExample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p),
    isHodgeTateDatum p 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) ∧ SupAvoidsOmegaTimesPowersOfP p 1 0 (coordinateCharacterToPadicComplex p) ∧
    ∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
      (_ : baseLyingOverHodgeTateDatum 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables ∧ openSubgroupLatticeActionStatement S

end Inst

end

end AbsoluteGrothendieck.GaussPointSenTheory.Stmt
