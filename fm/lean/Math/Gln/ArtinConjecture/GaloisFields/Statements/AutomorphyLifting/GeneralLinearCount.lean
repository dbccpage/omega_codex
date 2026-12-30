import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped NumberField Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def NewVec : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (n : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)), AutomorphicRepresentationsGL.SC ρ →
  ∃ (e : ℕ) (y : ρ.Y), y ≠ 0 ∧ ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (∀ i j : Fin n, i.val + 1 = n →
    ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖((SymplecticTransfer.unif v : (AdelicSymplecticBasics.Fv F v)ˣ) : AdelicSymplecticBasics.Fv F v)‖ ^ e) → ρ.π g y = y
def GLCount2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ) [IsCMField d2.k] Sf f₀ r₀
  (w₀ w₁ w₁' : RamanujanSelberg.Pl d2.k), 0 < κ → Base d3 κ Sf f₀ r₀ → w₀.asIdeal = d3.v0.under (𝓞 d2.k) →
  w₁.asIdeal = d3.v1.under (𝓞 d2.k) → UnitaryTraceFormula.IsConjugatePlace w₁ w₁' → 
  ∃ e₀ C : ℕ, ∀ (e : ℕ) (ϖ : (LocalCorrespondence.lf w₁).Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w₁)) ℂ)
  (β : Matrix (Fin p) (Fin p) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w₁))), 2 ≤ e → RamanujanSelberg.Unif w₁ ϖ → ψ₀ ≠ 1 →
  Irreducible β.charpoly →
  ∃ (ι : Type) (_ : Fintype ι) (φ : ι → RamanujanSelberg.G d2.k p → ℂ) (hφ : ∀ y, RamanujanSelberg.IsCuspForm (φ y)) (σ : ι → LocalCorrespondence.Irr (LocalCorrespondence.lf w₁) p)
    (t : ι → RamanujanSelberg.Pl d2.k → Multiset ℂ),
    let f : ι → RamanujanSelberg.Form d2.k := fun y => ⟨p, (Fact.out : p.Prime).pos, φ y, hφ y⟩
    (∀ y, ArtinGalois.Aut.Polarised (f y) ∧ ArtinGalois.Aut.Step (κ : ℤ) (f y) ∧ ArtinGalois.Aut.Loc w₁ (φ y) (σ y) ∧ ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ y) ≠ 0 ∧
      ArtinGalois.FieldTowers.Elliptic e w₁ (f y) ∧ ArtinGalois.FieldTowers.Elliptic e w₁' (f y) ∧ ArtinGalois.FieldTowers.HasWeight (fun _ => stepWeights d3.b κ) (f y) ∧
      (∀ w ∈ Sf, ArtinGalois.Aut.IsSupercuspidalAt w (φ y) ∧ ArtinGalois.FieldTowers.CondLe e₀ w (f y)) ∧
      (∀ w ∉ Sf, w ≠ w₁ → w ≠ w₁' → RamanujanSelberg.Sat w (φ y) (t y w) ∧ ∀ a₀, SatOf w f₀.φ a₀ →
        ((p : 𝓞 d2.k) ∉ w.asIdeal → ArtinGalois.FieldTowers.IsSplitPlace d2.k w → ∀ i, ‖d3.ι.symm ((t y w).esymm i - a₀.esymm i)‖ < 1) ∧
        (w = w₀ → ∀ i ≤ p, ‖(p : Ql p) ^ (2 * (κ * i * (p - i) / 2)) *
          d3.ι.symm (((t y w).map (·⁻¹)).esymm i - (a₀.map (·⁻¹)).esymm i)‖ < 1))) ∧
    (∀ y y', (∀ w ∉ Sf, w ≠ w₁ → w ≠ w₁' → t y w = t y' w) → y = y') ∧
    (p ^ 2) ^ (p ^ 2 * (e - 2)) ≤ C * ∑ y, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ y)

def G_gl : Prop := BaseFieldDataClaims → AutomorphicFormsCorrespondence → StepInf → RecLoc → NewVec → UnitaryBaseChange.UnitaryBaseChangeAscent → UnitaryBaseChange.UnitaryBaseChangeDescent → UnitaryBaseChange.UnitaryBasicFacts → UnitaryBaseChange.ExB → ArtinGalois.UnitaryFormCount.BoundedBaseChangeMultiplicity →
  ArtinGalois.UnitaryFormCount.DCount → GLCount2
def G_low : Prop := BaseFieldDataClaims → AutomorphicFormsCorrespondence → RecLoc → EllipticIsSupercuspidal → UnramifiedSatakeCompatibility → StepHodgeTateWeights → RegularReciprocity.St.ReciprocityCompatibleEverywhere → CharactersWithLocalConditions.Chebotarev → ArtinGalois.EllipticPrimeRank.E1 → BreakUnit →
  LemmaB3_2 → GLCount2 → FloorFin → ArtinGalois.BEx.TheoremB0_2V
end ArtinGalois.AutomorphyLiftingGlobalData
