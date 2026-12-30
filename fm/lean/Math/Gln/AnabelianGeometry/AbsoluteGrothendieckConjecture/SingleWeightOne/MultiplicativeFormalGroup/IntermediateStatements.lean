import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.LeafData

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def linearFormMatrixIsUnit : Prop := S.d = 0 → IsUnit (multLeafLinMatrix S hgh).det

def binomialUnitLaws : Prop :=
  S.d = 0 →
    (∀ a ∈ S.lat 0, multLeafGroupElement S hgh a ∈ S.integralPowerSeries) ∧
    (∀ a ∈ S.lat 0, constantCoeff (multLeafGroupElement S hgh a) = 1) ∧
    multLeafGroupElement S hgh 0 = 1 ∧
    (∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, multLeafGroupElement S hgh (a + b) = multLeafGroupElement S hgh a * multLeafGroupElement S hgh b) ∧
    (∀ a ∈ S.lat 0, MvPowerSeries.subst (multiplicativePSeries S) (multLeafGroupElement S hgh a) =
      multLeafGroupElement S hgh ((p : ℚ_[p]) • a)) ∧
    (∀ a ∈ S.lat 0, multLeafDerivation S hgh (multLeafGroupElement S hgh a) = C (S.be a) * multLeafGroupElement S hgh a) ∧
    (∀ i, multLeafGroupElement S hgh (multLeafBasisVec S hgh i) = 1 + X i)

def invariantDerivationLaws : Prop :=
  S.d = 0 →
    multLeafMaxCoeff S hgh ≠ 0 ∧
    (∀ i I, ‖coeff I (multLeafNormalizedCoeff S hgh i)‖ ≤ 1) ∧
    (∀ f, multLeafDerivation S hgh f = C (multLeafMaxCoeff S hgh) * vectorFieldDerivation (multLeafNormalizedCoeff S hgh) f) ∧
    (∀ i, multLeafDerivation S hgh (X i) = C (S.c 0 (multLeafBasisVec S hgh i)) * (1 + X i)) ∧
    (∀ f : S.PS, vectorFieldDerivation (multLeafNormalizedCoeff S hgh) (MvPowerSeries.subst (multiplicativePSeries S) f) =
      C (p : Cp) * MvPowerSeries.subst (multiplicativePSeries S) (vectorFieldDerivation (multLeafNormalizedCoeff S hgh) f)) ∧
    (∀ r ∈ admissibleNormRadii Cp p, multLeafZerothCoord S hgh ∈ tateAlgebraEqualRadius Cp S.g r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ l, multLeafSuccCoord S hgh l ∈ tateAlgebraEqualRadius Cp S.g r) ∧
    constantCoeff (multLeafZerothCoord S hgh) = 0 ∧ (∀ l, constantCoeff (multLeafSuccCoord S hgh l) = 0) ∧
    multLeafDerivation S hgh (multLeafZerothCoord S hgh) = 1 ∧ (∀ l, multLeafDerivation S hgh (multLeafSuccCoord S hgh l) = 0) ∧
    IsUnit (Matrix.det (Matrix.of fun (i j : Fin S.g) =>
      coeff (Finsupp.single j 1)
        ((Fin.cons (multLeafZerothCoord S hgh) (multLeafSuccCoord S hgh) : Fin S.g → MvPowerSeries (Fin S.g) Cp) i)))

def seriesActionLaws : Prop :=
  S.d = 0 →
    (∃ A : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries), (∀ σ f, (A σ f : S.PS) = multLeafAct S hgh σ f) ∧
      semilinearActionLaws S A) ∧
    (∀ σ i, multLeafAct S hgh σ (X i) = multLeafActVar S hgh σ i) ∧
    (∀ σ f, multLeafAct S hgh σ f = MvPowerSeries.subst (fun i => multLeafAct S hgh σ (X i))
      ((fun I => σ • coeff I f : MvPowerSeries (Fin S.g) Cp))) ∧
    (∀ σ f, multLeafAct S hgh σ (multLeafDerivation S hgh f) =
      C (S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * multLeafDerivation S hgh (multLeafAct S hgh σ f)) ∧
    (∀ σ f, multLeafAct S hgh σ (MvPowerSeries.subst (multiplicativePSeries S) f) =
      MvPowerSeries.subst (multiplicativePSeries S) (multLeafAct S hgh σ f)) ∧
    (∀ σ, ∀ a ∈ S.lat 0, multLeafAct S hgh σ (multLeafGroupElement S hgh a) = multLeafGroupElement S hgh (S.act σ a)) ∧
    (∀ σ, ∀ r, 0 < r → r < 1 → ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
      multLeafAct S hgh σ f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (multLeafAct S hgh σ f) = polyradiusGaussNorm (fun _ : Fin S.g => r) f)

def groupLawTaylorExists : Prop :=
  S.d = 0 →
    ∃ De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries, taylorMapLaws S De ∧
      (∀ f I, ((coeff I (De f) : S.integralPowerSeries) : S.PS) = groupLawTaylorCoeff S I f) ∧
      (∀ (f : S.integralPowerSeries) (hf : vectorFieldDerivation (multLeafNormalizedCoeff S hgh) (f : S.PS) ∈ S.integralPowerSeries) I,
        ((coeff I (De ⟨_, hf⟩) : S.integralPowerSeries) : S.PS) =
          vectorFieldDerivation (multLeafNormalizedCoeff S hgh) ((coeff I (De f) : S.integralPowerSeries) : S.PS)) ∧
      (∀ a ∈ S.lat 0, ∀ (h : multLeafGroupElement S hgh a ∈ S.integralPowerSeries) I,
        ((coeff I (De ⟨multLeafGroupElement S hgh a, h⟩) : S.integralPowerSeries) : S.PS) =
          C (coeff I (multLeafGroupElement S hgh a)) * multLeafGroupElement S hgh a)

def restrictionIdentities : Prop :=
  S.d = 0 → ∀ n : ℕ,
    (∀ x y, ainfExpMapScaled S hgh n (x + y) = ainfExpMapScaled S hgh n x + ainfExpMapScaled S hgh n y) ∧
    (∀ x y, ainfExpMapScaled S hgh n (x * y) = ainfExpMapScaled S hgh n x * ainfExpMapScaled S hgh n y) ∧
    (∀ c : Cp, ainfExpMapScaled S hgh n (S.mono 0 (C c)) = C c) ∧
    (∀ x, ainfExpMapScaled S hgh (n + 1) x = MvPowerSeries.subst (multiplicativePSeries S) (ainfExpMapScaled S hgh n x)) ∧
    (∀ x, ainfExpMapScaled S hgh n (ainfDerivation S n x) = multLeafDerivation S hgh (ainfExpMapScaled S hgh n x)) ∧
    (∀ a ∈ S.lat 0, ainfExpMapScaled S hgh n (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1) = multLeafGroupElement S hgh a) ∧
    (∀ j, ainfExpMapScaled S hgh n (S.mono 0 (C (((p : Cp) ^ n)⁻¹) * X j)) = multLeafLogCoord S hgh j) ∧
    (∀ x, constantCoeff (ainfExpMapScaled S hgh n x) = ainfConstantTermEval S x) ∧
    (∀ σ x, ainfExpMapScaled S hgh n (ainfAction S σ x) = multLeafAct S hgh σ (ainfExpMapScaled S hgh n x))

def restrictionInjective : Prop :=
  S.d = 0 → W4Norm S → ∀ n, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ x ∈ S.A n ⊤, ainfExpMapScaled S hgh n x = 0 → x = 0

def admissibleShiftExists : Prop := S.d = 0 → W4Norm S → ∃ c n0 : ℕ, IsAdmissibleShift S hgh c n0

def restrictionSpectralBound : Prop :=
  S.d = 0 → W4Norm S → S.sDom → ∀ c n0, IsAdmissibleShift S hgh c n0 → ∀ n, n0 ≤ n →
    ∀ x ∈ S.A n ⊤, ainfExpMapScaled S hgh n x ∈ tateAlgebraEqualRadius Cp S.g (radiusShiftDown (p := p) c n) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => radiusShiftDown (p := p) c n) (ainfExpMapScaled S hgh n x) ≤ S.snorm x

def restrictionBoundedLift : Prop :=
  S.d = 0 → W4Norm S → S.sDom → ∀ c n0, IsAdmissibleShift S hgh c n0 → ∀ n, n0 ≤ n →
    ∀ f ∈ tateAlgebraEqualRadius Cp S.g (radiusShiftUp (p := p) c n), ∃ x ∈ S.A n ⊤, ainfExpMapScaled S hgh n x = f ∧
      S.snorm x ≤ polyradiusGaussNorm (fun _ : Fin S.g => radiusShiftUp (p := p) c n) f

def derivationPreservesLevel : Prop := ∀ n, ∀ x ∈ S.A n ⊤, ainfDerivation S n x ∈ S.A n ⊤

def levelTaylorMapsExist : Prop :=
  S.d = 0 → W4Norm S → S.sDom → ∀ c n0, IsAdmissibleShift S hgh c n0 →
    ∃ tau : (n : ℕ) → n0 ≤ n → (S.A n ⊤ →+* MvPowerSeries (Fin S.g) S.Ainf),
      (∀ n (hn : n0 ≤ n) x I, coeff I (tau n hn x) ∈ S.A n ⊤) ∧
      (∀ n (hn : n0 ≤ n) x, constantCoeff (tau n hn x) = x) ∧
      (∀ n (hn : n0 ≤ n) x I, S.snorm (coeff I (tau n hn x)) ≤
        (radiusShiftDown (p := p) c n)⁻¹ ^ multiIndexTotalDegree I * S.snorm x) ∧
      (∀ n (hn : n0 ≤ n) x I, ainfExpMapScaled S hgh n (coeff I (tau n hn x)) =
        groupLawTaylorCoeff S I (ainfExpMapScaled S hgh n x)) ∧
      (∀ m n (hm : n0 ≤ m) (hn : n0 ≤ n) (hmn : m ≤ n) (x : S.A m ⊤),
        tau n hn ⟨x, S.A_mono hmn ⊤ x.2⟩ =
          MvPowerSeries.subst
            (fun i => MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate (multiplicativePSeries S) (n - m) i))
            (tau m hm x))

def derivationLevelBound : Prop :=
  S.d = 0 → W4Norm S → S.sDom → ∀ c n0, IsAdmissibleShift S hgh c n0 →
    ∃ C0 : ℝ, ∀ n, n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm (ainfDerivation S n x) ≤ C0 * S.snorm x

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
