import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def isGaussBoundedSeriesAction {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  (∀ (σ : G) (f g : S.PS), Y.act σ (f + g) = Y.act σ f + Y.act σ g) ∧
  (∀ (σ : G) (f g : S.PS), Y.act σ (f * g) = Y.act σ f * Y.act σ g) ∧
  (∀ f : S.PS, Y.act 1 f = f) ∧
  (∀ (σ τ : G) (f : S.PS), Y.act (σ * τ) f = Y.act σ (Y.act τ f)) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∀ σ : G, ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
    Y.act σ f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∀ f ∈ tateAlgebraEqualRadius Cp S.g r, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ σ in nhds (1 : G), polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f - f) ≤ ε)

def leafDerivationBounded {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  ∀ r ∈ admissibleNormRadii Cp p, ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
    Y.ds f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ds f) ≤ K * polyradiusGaussNorm (fun _ : Fin S.g => r) f

end

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂
