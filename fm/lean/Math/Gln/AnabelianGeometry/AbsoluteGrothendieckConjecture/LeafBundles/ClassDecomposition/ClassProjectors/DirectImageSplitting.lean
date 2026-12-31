import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem classProjector_star_restrict {g : ℕ} (actC : G →* RingAut Cp)
    (act : G →* RingAut (MvPowerSeries (Fin g) Cp))
    (d : Derivation Cp (MvPowerSeries (Fin g) Cp) (MvPowerSeries (Fin g) Cp))
    (h : isPolydiscActionSetting p actC act d) (H : Subgroup G) :
    isPolydiscActionSetting p (actC.comp H.subtype) (act.comp H.subtype) d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun σ a => h1 σ a, fun a => (h2 a).comp continuous_subtype_val, fun σ a f => h3 σ a f,
    fun σ f => h4 σ f, fun σ f c hc => h5 σ f c hc, fun r hr σ f hf => h6 r hr σ f hf, h7⟩

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def directImageSplitting (N : leafBundle S L Y) (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H) : Prop :=
  ∃ (act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)) (_ : ∀ σ f, act' σ f = Y.act σ f)
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))),
    P.m = N.B.m * p ^ (j * S.h) ∧ isAdmissibleBundleFactor P ∧ (∃ la0 : ℝ, connectionSplittingBound P la0) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ σ : H', ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.ρ σ w ∘ eqv.symm) = N.B.ρ ⟨σ, hH σ.2⟩ (sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    splitsByClasses P

theorem split_push (N : leafBundle S L Y) (hS : classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S) (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H)
    (hO : IsOpen (H' : Set G)) (hP : directImageBundle N j H' hH) : directImageSplitting N j H' hH := by
  obtain ⟨act', hact, P, eqv, hm, hSB, ⟨la0, hb⟩, h1, h2, h3⟩ := hP
  have hbase : baseFieldGroupSetting p Cp H' :=
    ⟨Fact.out, inferInstance, inferInstance, inferInstance, S.norm_p, inferInstance⟩
  have hstar := classProjector_star_restrict _ _ _ (star_thm Y act' hact) H'
  have hinv : invariantsBoundAllOpenSubgroups (act'.comp H'.subtype) := invAll_thm Y hW hT hTT hI act' hact H' hO
  exact ⟨act', hact, P, eqv, hm, hSB, ⟨la0, hb⟩, h1, h2, h3,
    hS p Cp S.g H' _ (act'.comp H'.subtype) _ hbase hstar hinv P la0 hSB hb⟩

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
