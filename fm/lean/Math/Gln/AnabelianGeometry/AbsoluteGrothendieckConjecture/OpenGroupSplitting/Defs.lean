import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

structure OpenInertiaAction (p : ℕ) [Fact p.Prime] (h : ℕ) where
  G : Subgroup (padicInertiaSubgroup p)
  G_open : IsOpen (G : Set (padicInertiaSubgroup p))
  hom : G →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)

open Classical in
def OpenInertiaAction.fn {p : ℕ} [Fact p.Prime] {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) :
    padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h :=
  if hσ : σ ∈ act.G then act.hom ⟨σ, hσ⟩ else 1

instance {p : ℕ} [Fact p.Prime] {h : ℕ} :
    CoeFun (OpenInertiaAction p h) fun _ => padicInertiaSubgroup p → (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h) := ⟨OpenInertiaAction.fn⟩

section Defs

variable (p : ℕ) [Fact p.Prime]

def openActionMatrixEntry {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (i j : Fin h) : ℤ_[p] :=
  if hx : ‖act σ (Pi.single i 1) j‖ ≤ 1 then ⟨act σ (Pi.single i 1) j, hx⟩ else 0

def openActionSubst {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin h => (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1) f

def galoisOpenActionCocycleData (h R : ℕ) (act : OpenInertiaAction p h)
    (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) : Prop :=
  (IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ H0 ≤ act.G) ∧ U 1 = 1 ∧
  (∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (openActionSubst p act σ)) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k) ∧
  ∀ (n : ℕ) (z : Fin h → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) → ∀ k : ℕ,
    ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ H0 ∧
      (∀ σ ∈ Hz, isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
        ∀ i j, (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0) ∧
      ∃ (N K : ℕ) (c : Fin N → Fin K → ℂ_[p]) (m : Fin N → Fin K → Fin R → padicIntMvPowerSeries p h)
        (w : Fin N → ℕ),
        (k = 0 → ∀ l, w l ≤ 1) ∧
        (∀ σ ∈ Hz, ∀ l, ∑ q, (σ • c l q) • padicSeriesVecJet p k z
            ((U σ).mulVec fun r => openActionSubst p act σ (m l q r)) =
          ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • ∑ q, c l q • padicSeriesVecJet p k z (m l q)) ∧
        ∀ v : Fin R → (Fin h →₀ ℕ) → ℂ_[p], (∀ r I, k < multiIndexTotalDegree I → v r I = 0) →
          v ∈ Submodule.span ℂ_[p]
            (Set.range fun l => ∑ q, c l q • padicSeriesVecJet p k z (m l q))

def openActionHodgeTateData (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) : Prop :=
  (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (d + 1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
  (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) ∧
  (∀ j, Continuous (c j)) ∧ (∀ l, Continuous (up l)) ∧
  (∀ a, (∀ j, c j a = 0) → a = 0) ∧
  (∀ σ ∈ act.G, ∀ j a, c j (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • c j a) ∧
  (∀ σ ∈ act.G, ∀ l a, up l (act σ a) = σ • up l a) ∧
  ∀ (lc : Fin (d + 1) → ℂ_[p]) (lu : Fin e → ℂ_[p]),
    (∀ a, ∑ j, lc j * c j a + ∑ l, lu l * up l a = 0) → lc = 0 ∧ lu = 0

def semilinearSeriesAction₂ {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  MvPowerSeries.subst
    (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1))
    (fun I => σ • coeff I f : padicComplexPowerSeries p h)

def semilinearVectorAction₂ {h R : ℕ} (act : OpenInertiaAction p h)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (v : Fin R → padicComplexPowerSeries p h) : Fin R → padicComplexPowerSeries p h :=
  (cocycleOverPadicComplex p U σ).mulVec fun i => semilinearSeriesAction₂ p act σ (v i)

def hasSenDerivativeAtRadius {h R : ℕ} (act : OpenInertiaAction p h) (r : ℝ)
    (H : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (v w : Fin R → padicComplexPowerSeries p h) : Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → semilinearVectorAction₂ p act U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (semilinearVectorAction₂ p act U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def isSenOperatorAtRadius₄ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  (∀ v w, hasSenDerivativeAtRadius p act r H U v w → w = fun i => senDerivation₂ p d e c th (v i) + (T0.mulVec v) i) ∧
  ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → padicComplexPowerSeries p (d + 1 + e)),
      (∀ l, ∃ w, hasSenDerivativeAtRadius p act r H U (u l) w) ∧
      vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε

def isSenOperatorOnSeries (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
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
    (∀ σ ∈ H1, cocycleOverPadicComplex p U σ * T0.map (semilinearSeriesAction₂ p act σ) =
      (cocycleOverPadicComplex p U σ).map (senDerivation₂ p d e c th) + T0 * cocycleOverPadicComplex p U σ) ∧
    ∀ n : ℕ, isSenOperatorAtRadius₄ p d e act c th (torsionPointRadius p n) H1 U T0

end Defs

section Over

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure openImageBaseOver (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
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
  res_mem : ∀ σ : G, res σ ∈ act.G

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {S : W4Base p Cp G} {L : LeafData S}

def iwasawaPullback (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    S.PS :=
  MvPowerSeries.subst (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1)
    (MvPowerSeries.map S.ι f)

def iwasawaPullbackCp (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    S.PS :=
  MvPowerSeries.subst (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1)
    (MvPowerSeries.map O.io f)

def senDataMatchesRestriction (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (H0 : Subgroup (padicInertiaSubgroup p))
    {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (D : senModuleData S L Y) : Prop :=
  ∃ hR : D.R = R, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (n1 : ℕ) (c' : ℝ),
    isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c' ∧ D.H = H1.comap O.res ∧
    (∀ σ ∈ D.H, ∀ i j,
      D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = iwasawaPullback O Y (U (O.res σ) i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = iwasawaPullbackCp O Y (T0 i j)

end Over

def openImageLeafDecomposition (p : ℕ) [Fact p.Prime] (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : openImageBaseOver d e act c up S) (L : LeafData S) (Y : leafFunctionData S L) : Prop :=
  (∀ N : leafBundle S L Y, leafBundleDecomposes N) ∧
  ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    ∃ D : senModuleData S L Y, senDataMatchesRestriction O Y H0 U D ∧
      ∃ C C' : Matrix (Fin D.R) (Fin D.R) S.PS, ∃ N : leafBundle S L Y,
        leafBundleRealizesSenData D C C' N ∧ leafBundleDecomposes N

def galoisDataGivesSenOperator : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    galoisOpenActionCocycleData p (d + 1 + e) R act H0 U →
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ)
      (c' : ℝ), isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c'

def existsBaseOverOpenImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    ∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : openImageBaseOver d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables

def openGroupSplitting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
    openActionHodgeTateData p d e act c up →
    (∃ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (_ : openImageBaseOver d e act c up S),
      (∀ j, ‖S.ta j‖ = 1) ∧ W4Norm S ∧ S.sDom) ∧
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : openImageBaseOver d e act c up S),
      W4Norm S → S.sDom →
      openSubgroupLatticeActionStatement S ∧ ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        openImageLeafDecomposition p d e act c up F S O L Y

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup
