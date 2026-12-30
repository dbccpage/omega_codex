import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.Functoriality.SmallRank.Statements.CMFields.HasseWeil
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
noncomputable section
namespace ModularityOverCMFields.Z
def PsU : Prop := ∀ (K : Fld) [NumberField K] (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) (α : ℂ),
  π.IsCC (Hecke.one K) → Sph π P → AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = {α, α⁻¹} →
  UEig π P hP ((√(GaloisComparison.qq K P) : ℝ) * α) ∨ UEig π P hP ((√(GaloisComparison.qq K P) : ℝ) * α⁻¹)
end ModularityOverCMFields.Z
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob cf satI)
open TotallyRealModularity (pl SphericalWithParameterAt sE minEq IsJIntegralAt₂)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace ModularityOverCMFields.Zz
def FEc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (A : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 →
  (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) → (∀ᶠ v in Filter.cofinite, (satI A v).prod = 1) →
  ∃ (L Λ : ℂ → ℂ) (A' : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A' ∧ (w = 1 ∨ w = -1) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) A) s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = (A' : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
    ∀ s, Λ (1 - s) = w * Λ s
def LocalFactorIntegralJBad : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : Isob k),
  IsIsobaricModular k W A → ∀ v, IsJIntegralAt₂ W v → ¬ TotallyRealModularity.Good W v →
    ¬ (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) ∧ ∀ s, ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) A) s = 1
def LocalFactorIntegralJReduction : Prop := IsobaricModularityOverCMFields → TotallyRealModularity.TotallyRealFieldWithFrobeniusPower → TotallyRealModularity.PotentiallyGoodReduction → TotallyRealModularity.NeronOggShafarevichPotentiallyGood → LocalFactorIntegralJBad
def LocMc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : Isob k),
  IsIsobaricModular k W A → ∀ v, ¬ IsJIntegralAt₂ W v → ∀ s, ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) A) s =
    (if (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers k) then 1 - (TotallyRealModularity.q v : ℂ) ^ (-(s + 1 / 2))
     else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) then 1 + (TotallyRealModularity.q v : ℂ) ^ (-(s + 1 / 2))
     else 1)
def HasseWeilCMFieldImplication : Prop := IsobaricModularityOverCMFields → FEc → LocalFactorIntegralJBad → LocMc → HasseWeilCMField
def NotAbZ : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : Isob k) v,
  ¬ IsJIntegralAt₂ W v → IsIsobaricModular k W A → ¬ EllipticTateModule.IsDihedralCurve k (W.map (algebraMap k Qb)) ∧ ¬ IsModularByHeckeCharacters k (W.map (algebraMap k Qb)) ∧
    ∃ π : Cusp k (Fin 2), A = {cf π two_pos} ∧ W0 π
def UnitaryGenericParameterEigenvalue : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin 2)), W0 π → ∀ P hP g d a,
  Z.ActsAsFrobeniusPow₂ K P g d → 0 < d → Z.Eig π P hP g a → ‖a‖ ≠ 1 → (∃ f : ℕ, 0 < f ∧ ((a ^ 2) ^ f = (GaloisComparison.qq K P ^ d) ^ f ∨
    (a⁻¹ ^ 2) ^ f = (GaloisComparison.qq K P ^ d) ^ f)) → a ^ 2 = GaloisComparison.qq K P ^ d ∨ a⁻¹ ^ 2 = GaloisComparison.qq K P ^ d
def Tri (K : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb) (δ : G → ℤˣ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), (l : Zb) ∉ P → EllipticTateModule.Tate K W e ρ → ∃ X : GL (Fin 2) ℤ_[l],
    ∀ g ∈ loc K P, (X * ρ g * X⁻¹).val 1 0 = 0 ∧ (X * ρ g * X⁻¹).val 0 0 = (δ g : ℤ_[l]) * (EllipticTateModule.ez l g : ℤ_[l]) ∧
      (X * ρ g * X⁻¹).val 1 1 = (δ g : ℤ_[l])
def ZCm : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) →
  ∀ P hP (δ : G → ℤˣ), ¬ IsJIntegralAt₂ W (pl K P hP) → Tri K (W.map (algebraMap K Qb)) P δ → ∀ g d a, Z.ActsAsFrobeniusPow₂ K P g d → 0 < d →
  Z.Eig π P hP g a → Z.Many fun n l _ => ¬ l ∣ GaloisComparison.qq K P ∧ 0 < Z.od K P d n l ∧
    (‖a‖ = 1 ∨ (a ^ 2) ^ Z.od K P d n l = (GaloisComparison.qq K P ^ d) ^ Z.od K P d n l ∨
      (a⁻¹ ^ 2) ^ Z.od K P d n l = (GaloisComparison.qq K P ^ d) ^ Z.od K P d n l) ∧
    ∀ ι : Ql l ≃+* ℂ, ∃ c₀ : Ol l, (ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a) ^ Z.od K P d n l ∨
        ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a⁻¹) ^ Z.od K P d n l) ∧
      (‖(c₀ : Ql l) - (((δ g : ℤ) : Ql l) * (GaloisComparison.qq K P : Ql l) ^ d) ^ Z.od K P d n l‖ < 1 ∨
        ‖(c₀ : Ql l) - ((δ g : ℤ) : Ql l) ^ Z.od K P d n l‖ < 1)
def ZCmOf : Prop := LGp → TotallyRealModularity.GoodModelsExist → ImIrr → Z.LocalParameterDetOne₂ → Z.InertiaTrivialSphericalOrSteinberg → Z.FrobeniusPowerFieldExists → Z.BcZ → ZCm
def ZEm : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) →
  ∀ P hP (δ : G → ℤˣ), ¬ IsJIntegralAt₂ W (pl K P hP) → Tri K (W.map (algebraMap K Qb)) P δ → ∀ g d a, Z.ActsAsFrobeniusPow₂ K P g d → 0 < d →
  Z.Eig π P hP g a → a = (δ g : ℂ) * (√(GaloisComparison.qq K P) : ℝ) ^ d ∨ a = (δ g : ℂ) / (√(GaloisComparison.qq K P) : ℝ) ^ d
def ZEmOf : Prop := Z.KummerSupportProblemTwoElements → Z.ChebotarevBoundedPrimePart → Z.PadicComplexIsoExists → TotallyRealModularity.OddOrderPrimesChebotarev → UnitaryGenericParameterEigenvalue → ZCm → ZEm
def LocalFactorFromEigenvalues : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → ∀ P hP (δ : G → ℤˣ), ¬ IsJIntegralAt₂ W (pl K P hP) →
  Tri K (W.map (algebraMap K Qb)) P δ →
  (∀ g d a, Z.ActsAsFrobeniusPow₂ K P g d → 0 < d → Z.Eig π P hP g a →
    a = (δ g : ℂ) * (√(GaloisComparison.qq K P) : ℝ) ^ d ∨ a = (δ g : ℂ) / (√(GaloisComparison.qq K P) : ℝ) ^ d) →
  ∀ s, ParameterLFactorInv (Cusp.par (pt K P hP) π) s =
    (if (minEq W (pl K P hP)).HasSplitMultiplicativeReduction ((pl K P hP).adicCompletionIntegers K) then
      1 - (TotallyRealModularity.q (pl K P hP) : ℂ) ^ (-(s + 1 / 2))
     else if (minEq W (pl K P hP)).HasMultiplicativeReduction ((pl K P hP).adicCompletionIntegers K) then
      1 + (TotallyRealModularity.q (pl K P hP) : ℂ) ^ (-(s + 1 / 2))
     else 1)
def FinMOf : Prop := Z.LocalParameterDetOne₂ → TotallyRealModularity.TateModuleNonIntegralJ → LocalFactorFromEigenvalues
def LocMcOf : Prop := IsobaricModularityOverCMFields → BigImageTrichotomyCM → TotallyRealModularity.TateModuleNonIntegralJ → NotAbZ → ZEm → LocalFactorFromEigenvalues → LocMc
end ModularityOverCMFields.Zz
end
end
