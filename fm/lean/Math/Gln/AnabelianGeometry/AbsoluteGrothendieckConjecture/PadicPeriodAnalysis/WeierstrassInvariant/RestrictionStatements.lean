import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

abbrev unitTateOneVar (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp] :
    Subring (MvPowerSeries (Fin 1) Cp) :=
  polyradiusTateAlgebra Cp 1 (fun _ => (1 : ℝ))

def unitGaussNormOneVar (φ : MvPowerSeries (Fin 1) Cp) : ℝ := polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) φ

def consIndex (e : ℕ) (n : ℕ) (J : Fin e →₀ ℕ) : Fin (e + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons n fun l => J l)

def specializeSeries (S : W4Base p Cp G) (u0 : Fin S.e → Cp) (h : S.PS) : MvPowerSeries (Fin 1) Cp :=
  fun t => S.vr ^ (t 0) * ∑' J : Fin S.e →₀ ℕ, coeff (consIndex S.e (t 0) J) h * ∏ l, u0 l ^ J l

def twistedOneVarAction (lam : Cp) (m : Cp → Cp) (φ : MvPowerSeries (Fin 1) Cp) : MvPowerSeries (Fin 1) Cp :=
  fun t => lam ^ (t 0) * m (coeff t φ)

def expOneVarSeries (b : Cp) : MvPowerSeries (Fin 1) Cp :=
  fun t => b ^ (t 0) / ((t 0).factorial : Cp)

def isAdmissiblePoint (S : W4Base p Cp G) (u0 : Fin S.e → Cp) : Prop :=
  (∀ l, u0 l ∈ S.K') ∧ ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖

def specializationProps (S : W4Base p Cp G) : Prop :=
  (∀ b : Cp, ‖b‖ < expConvergenceRadius p → ∀ n : ℕ, 1 ≤ n → ‖b ^ n / (n.factorial : Cp)‖ < 1) ∧
  (∀ t ∈ S.T, S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra S.F') ∧
  ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F → ∀ u0 : Fin S.e → Cp, isAdmissiblePoint S u0 →
    (∀ h ∈ S.PolydiscTateAlgebra F, specializeSeries S u0 h ∈ unitTateOneVar Cp ∧ ∀ t, coeff t (specializeSeries S u0 h) ∈ F) ∧
    (∀ h₁ ∈ S.PolydiscTateAlgebra F, ∀ h₂ ∈ S.PolydiscTateAlgebra F,
      specializeSeries S u0 (h₁ * h₂) = specializeSeries S u0 h₁ * specializeSeries S u0 h₂ ∧
      specializeSeries S u0 (h₁ - h₂) = specializeSeries S u0 h₁ - specializeSeries S u0 h₂) ∧
    (∀ h ∈ S.PolydiscTateAlgebra F, unitGaussNormOneVar (specializeSeries S u0 h) ≤ S.gauss h) ∧
    (∀ (σ : G), ∀ h ∈ S.PolydiscTateAlgebra F,
      specializeSeries S u0 (S.semilinearActPowerSeries σ h) = twistedOneVarAction (S.ι (S.chi σ : ℤ_[p])) (fun x => σ • x) (specializeSeries S u0 h)) ∧
    (∀ t ∈ S.T, ∃ c : Cp, c ≠ 0 ∧
      specializeSeries S u0 (S.expLin (S.lin t)) = MvPowerSeries.C c * expOneVarSeries (S.vr * S.be t))

def existsNormPreservingPoint (S : W4Base p Cp G) : Prop :=
  ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F → ∀ g ∈ S.PolydiscTateAlgebra F, g ≠ 0 →
    ∃ u0 : Fin S.e → Cp, isAdmissiblePoint S u0 ∧ unitGaussNormOneVar (specializeSeries S u0 g) = S.gauss g

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
