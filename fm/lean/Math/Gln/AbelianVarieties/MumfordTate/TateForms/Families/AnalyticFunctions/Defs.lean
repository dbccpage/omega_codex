import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

def IsAnalyticOnBase (Φ : Raw K₀ n g) (f : BaseFunction Φ) : Prop := AnalyticOnNhd ℂ (ext Φ f) Φ.T
def cst (Φ : Raw K₀ n g) : ℂ →+* BaseFunction Φ := Pi.constRingHom _ _
def pol (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* BaseFunction Φ :=
  MvPolynomial.eval₂Hom ((cst Φ).comp (IntegersAwayFrom₂ K 1).subtype) (yy Φ)
structure Std [Families] (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (l : ℕ) : Prop where
  fam : Φ.Fam l
  le : K₀ ≤ K
  fin : FiniteDimensional ℚ K
attribute [class] Std
set_option synthInstance.checkSynthOrder false in
instance Std.invertsTwo [h : Std Φ K l] : Φ.InvertsTwo := ⟨(Dvd.intro _ rfl).trans h.fam.b_dvd.2.2⟩
structure IsSz {S : Type} [CommRing S] (Z : ℕ → S → Prop) : Prop where
  mono : ∀ {s s' f}, Z s f → s ≤ s' → Z s' f
  mul : ∀ {s s' f f'}, Z s f → Z s' f' → Z (s + s') (f * f')
  one : Z 0 1
  sum : ∀ {J : Type} (A : Finset J) (c : J → ℤ) (f : J → S) (s k : ℕ), (∀ j ∈ A, Z s (f j)) → ∑ j ∈ A, |c j| ≤ 2 ^ k →
    Z (s + k) (∑ j ∈ A, c j • f j)
def l1 {V : Type} (P : MvPolynomial V ℤ) : ℤ := ∑ μ ∈ P.support, |P.coeff μ|
def Gro {p : ℕ} [Fact p.Prime] (F : MvPowerSeries (Fin n) ℂ_[p]) : Prop :=
  ∃ (M : ℝ) (C : ℕ), ∀ d, ‖MvPowerSeries.coeff d F‖ ≤ M * (d.degree + 2) ^ C
def HasIntegralCoeff {p : ℕ} [Fact p.Prime] (F : MvPowerSeries (Fin n) ℂ_[p]) : Prop := ∀ d, ‖MvPowerSeries.coeff d F‖ ≤ 1
def evS {p : ℕ} [Fact p.Prime] (w : Fin n → ℂ_[p]) (F : MvPowerSeries (Fin n) ℂ_[p]) : ℂ_[p] :=
  ∑' d : Fin n →₀ ℕ, MvPowerSeries.coeff d F * ∏ i, w i ^ d i

end MumfordTateTateForms.LG
