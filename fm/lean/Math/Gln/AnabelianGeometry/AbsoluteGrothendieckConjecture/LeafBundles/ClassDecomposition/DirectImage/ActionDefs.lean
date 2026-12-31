import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ConnectionLeibniz

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def actionRecompose (N : leafBundle S L Y) (j : ℕ) (σ : N.H)
    (v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) : Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
  N.B.ρ σ (sectionFromDirectImage Y j v)

def directImageActionMatrix (N : leafBundle S L Y) (j : ℕ) (σ : N.H) :
    Matrix (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (MvPowerSeries (Fin S.g) Cp) :=
  fun x l => vectorComponents Y j (actionRecompose N j σ (fun y => directImageBaseIdempotent Y N j y l)) x

def directImageAction (N : leafBundle S L Y) (j : ℕ) (σ : N.H) :
    (Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) →+
      (Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) where
  toFun w := (directImageActionMatrix N j σ).mulVec (fun x => Y.act σ (w x))
  map_zero' := by
    have : (fun x : Fin N.B.n × (Fin S.h → Fin (p ^ j)) =>
        Y.act σ ((0 : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) x)) = 0 := by
      funext x
      have h := powerSeries_act_C Y (σ : G) 0
      simpa using h
    rw [this, Matrix.mulVec_zero]
  map_add' v w := by
    have : (fun x => Y.act σ ((v + w) x)) = (fun x => Y.act σ (v x)) + (fun x => Y.act σ (w x)) := by
      funext x
      exact powerSeries_act_add Y (σ : G) (v x) (w x)
    rw [this, Matrix.mulVec_add]

theorem directImageAction_apply (N : leafBundle S L Y) (j : ℕ) (σ : N.H)
    (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    directImageAction N j σ w = (directImageActionMatrix N j σ).mulVec (fun x => Y.act σ (w x)) := rfl

def directImageSections (N : leafBundle S L Y) (j : ℕ) (r : ℝ) :
    Set (Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :=
  {w | (∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r) ∧ (directImageIdempotent Y N j r).mulVec w = w}

def directImageActionAlgebraic (N : leafBundle S L Y) (j : ℕ) : Prop :=
  ∀ r ∈ admissibleNormRadii Cp p,
    (∀ (σ : N.H), ∀ w ∈ directImageSections N j r, sectionFromDirectImage Y j (directImageAction N j σ w) = N.B.ρ σ (sectionFromDirectImage Y j w)) ∧
    (∀ (σ : N.H), ∀ w ∈ directImageSections N j r, directImageAction N j σ w ∈ directImageSections N j r) ∧
    (∀ w ∈ directImageSections N j r, directImageAction N j 1 w = w) ∧
    (∀ (σ τ : N.H), ∀ w ∈ directImageSections N j r, directImageAction N j (σ * τ) w = directImageAction N j σ (directImageAction N j τ w)) ∧
    (∀ (σ : N.H), ∀ f ∈ tateAlgebraEqualRadius Cp S.g r, ∀ w ∈ directImageSections N j r,
      directImageAction N j σ (f • w) = Y.act σ f • directImageAction N j σ w) ∧
    (∀ (σ : N.H), ∀ w ∈ directImageSections N j r, directImageAction N j σ (directImageConnection Y N j w) =
      (MvPowerSeries.C (connectionTwistFactor S Y.cs σ) : MvPowerSeries (Fin S.g) Cp) • directImageConnection Y N j (directImageAction N j σ w))

def pairVectorNorm (N : leafBundle S L Y) (j : ℕ) (r : ℝ)
    (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) : ℝ :=
  ⨆ x, polyradiusGaussNorm (fun _ : Fin S.g => r) (w x)

def directImageActionContinuous (N : leafBundle S L Y) (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H) : Prop :=
  ∀ r ∈ admissibleNormRadii Cp p,
    (∀ (σ : N.H), ∃ K : ℝ, ∀ w ∈ directImageSections N j r, pairVectorNorm N j r (directImageAction N j σ w) ≤ K * pairVectorNorm N j r w) ∧
    (∀ w ∈ directImageSections N j r, ∀ ε : ℝ, 0 < ε →
      Filter.Eventually (fun σ : ↥H' => pairVectorNorm N j r (directImageAction N j ⟨(σ : G), hH σ.2⟩ w - w) ≤ ε) (nhds 1))

def directImageConnectionBound (N : leafBundle S L Y) (j : ℕ) : Prop :=
  ∃ la0 : ℝ, ∀ la : ℝ, la0 < la → ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ directImageSections N j r,
    ∃ K : ℝ, ∀ k : ℕ, pairVectorNorm N j r ((⇑(directImageConnection Y N j))^[k] w) ≤ K * la ^ k

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
