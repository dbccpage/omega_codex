import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def ConjForm : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (n : ℕ) (φ : RamanujanSelberg.G k n → ℂ),
  ArtinGalois.AutomorphicAnalyticInputs.IsConj c → RamanujanSelberg.IsCuspForm φ → let φ' := fun g : RamanujanSelberg.G k n => star (φ (Matrix.GeneralLinearGroup.map c.toRingHom g))
  RamanujanSelberg.IsCuspForm φ' ∧ ∀ w a, RamanujanSelberg.Sat (ArtinGalois.PW.conjOf w) φ a → RamanujanSelberg.Sat w φ' (a.map star)
def PolLoc : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] (n : ℕ) (hn : 0 < n) (φ φ' : RamanujanSelberg.G k n → ℂ) hφ hφ' (w w' : RamanujanSelberg.Pl k)
  (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (τ τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') n) (χ : (LocalCorrespondence.lf w).Kˣ →* ℂˣ), ArtinGalois.Aut.Polarised ⟨n, hn, φ, hφ⟩ →
  ArtinGalois.Aut.Polarised ⟨n, hn, φ', hφ'⟩ → UnitaryTraceFormula.IsConjugatePlace w w' → ArtinGalois.Aut.Loc w φ σ → ArtinGalois.Aut.Loc w φ' σ' → ArtinGalois.Aut.Loc w' φ τ → ArtinGalois.Aut.Loc w' φ' τ' →
  (∀ z : (LocalCorrespondence.lf w).Kˣ, Valued.v (z : (LocalCorrespondence.lf w).K) = 1 → χ z = 1) → σ.IsDetCharacterTwist χ σ' → ∃ χ' : (LocalCorrespondence.lf w').Kˣ →* ℂˣ,
    (∀ z : (LocalCorrespondence.lf w').Kˣ, Valued.v (z : (LocalCorrespondence.lf w').K) = 1 → χ' z = 1) ∧ (χ = 1 → χ' = 1) ∧ τ.IsDetCharacterTwist χ' τ'
def AConjForm : Prop := ConjStd → ConjForm
def APolLoc : Prop := ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ → LocalCorrespondence.LLC → ArtinGalois.SliceCentralCharacter.GlEx → ConjStd → ConjForm → PolLoc
def AFamCount : Prop := PolLoc → NFamCount2
end ArtinGalois.BaseChangeLemmaOfInputs
