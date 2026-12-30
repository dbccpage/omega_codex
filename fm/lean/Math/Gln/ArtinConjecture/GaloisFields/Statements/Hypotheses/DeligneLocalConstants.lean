import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.DeligneLocalConstants
open ArtinGalois.Par
open LocalCorrespondence (WD)
def EpsPsi : Prop := AllL fun a ε _ => ∀ (x : LocalCorrespondence.LF) (D D' : LocalCorrespondence.Ms x), ∃ b : x.Kˣ, (∀ y, D'.ψ y = D.ψ (b * y)) ∧
  ∀ (w : x.W) (n : ℕ) (V : WD x n) Φ s, a x w = b → LocalCorrespondence.LF.deg Φ = -1 →
    V.eps ε Φ D'.ψ s = (V.ρ w).det * (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (s - 1 / 2)) * V.eps ε Φ D.ψ s
def EpsMono : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (V : WD x n) Φ, LocalCorrespondence.LF.deg Φ = -1 →
  (∃ (b : ℂ) (f : ℤ), b ≠ 0 ∧ ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(f * s))) ∧
  (V.Unr → (∀ y : x.K, ‖y‖ ≤ 1 → D.ψ y = 1) → (∃ y : x.K, ‖y‖ ≤ x.q ∧ D.ψ y ≠ 1) → ∀ s, V.eps ε Φ D.ψ s = 1)
def StdEx : Prop := AllF fun F _ _ => (∃ D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v), StdPsi D) ∧
  ∀ D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v), StdPsi D → ∀ᶠ v in Filter.cofinite, ∃ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ (LocalCorrespondence.lf v).q ∧ (D v).ψ y ≠ 1
def Loc : Prop := EpsPsi ∧ EpsMono ∧ StdEx
end ArtinGalois.DeligneLocalConstants
