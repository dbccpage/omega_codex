import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AbelianUnramifiedComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)
def Unram {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) : Prop := y.q = x.q ^ e.deg
def WDe : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V V' : WD x n) (k : ℕ) (y : Fin k → LocalCorrespondence.LF) (e : ∀ i, LocalCorrespondence.Ext x (y i)) (d : ℕ)
  (U : ∀ i, WD (y i) d), WD.IsInd e U V → (∀ i, Abel (U i) ∧ Unram (e i)) →
  (∀ f, 0 < f → ∃ (z : LocalCorrespondence.LF) (e' : LocalCorrespondence.Ext x z), Unram e' ∧ e'.deg = f ∧ ∀ R R' : WD z n, WD.IsRes e' V R → WD.IsRes e' V' R' →
    ∀ μ : z.W →* ℂˣ, IsOpen {w | μ w = 1} → mult R μ = mult R' μ) → V.tr = V'.tr
def Deg : Prop := AllExt fun F K _ _ _ _ _ => ∀ w : RamanujanSelberg.Pl K, (∃ e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w), e.Over) ∧
  ∀ e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w), e.Over →
    e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ∧
    (lf w).q = (lf (w.under (𝓞 F))).q ^ w.asIdeal.inertiaDeg (𝓞 F)
def ComparisonOverAbelianTotallyReal : Prop := AllL fun _ _ r => ∀ (K C : Fld) [NumberField K] [NumberField C], IsTotallyReal C → IsAbelianGalois ℚ C →
  ∀ (l : RamanujanSelberg.Pl ℚ) (σ : RamanujanSelberg.Form K) (P : RamanujanSelberg.RealIsobaricSum ℚ) (φ : Fam K) (φ₀ X₀ : Fam ℚ) (φC XC : Fam C), HasTowerBaseChanges σ →
  (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = l → Abel (φ.fin w)) → OfForm r σ φ → WeakInd σ P → Ind φ φ₀ → OfSum r P X₀ →
  Res φ₀ φC → Res X₀ XC → ∀ c : RamanujanSelberg.Pl C, c.under (𝓞 ℚ) = l → ∀ μ, IsOpen {w | μ w = 1} → mult (XC.fin c) μ = mult (φC.fin c) μ
def WeilRepFifthReduction : Prop := LocalCorrespondence.LLC → WDa → WDb → WDc → WDe
def DegreeOfLocalLanglands : Prop := LocalCorrespondence.LLC → Deg
def AbelianComparisonReduction : Prop := DeligneLocalConstants.Loc → Main → Base → Ops → MackeyF → FunGam → FunSum → ParameterEqOfGammaFactorEq → L2c → WDa → WDb → WDc → Deg → ComparisonOverAbelianTotallyReal
end ArtinGalois.AbelianUnramifiedComparison
