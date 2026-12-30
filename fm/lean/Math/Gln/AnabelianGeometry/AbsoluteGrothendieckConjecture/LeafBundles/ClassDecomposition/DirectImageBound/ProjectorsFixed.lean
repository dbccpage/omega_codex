import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PartitionOfIdempotent

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem idempotent_mul_classProjector (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) (μ : ℝ) (c : Cp) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    N.B.e r * levelClassProjector N j eqv XP EP μ c r = levelClassProjector N j eqv XP EP μ c r ∧
      levelClassProjector N j eqv XP EP μ c r * N.B.e r = levelClassProjector N j eqv XP EP μ c r := by
  classical
  have hs := leastLevelForRadius_spec Y j hr.2.1
  have hR' := Y.rk_mem (leastLevelForRadius Y j r - j)
  have hcomp := (N.B.idempotent_compat _ hR' r hr hs.2.2.1).2
  have hM : N.B.e r * classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c =
      classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c := by
    refine Matrix.ext fun i l => ?_
    have hp := col_pieces N P eqv hW hsec hna hB hr l
    have hcol : (N.B.e r).mulVec (fun i => classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c i l) =
        fun i => classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c i l := by
      have e1 : (fun i => classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c i l) =
          ∑ x ∈ XP.filter (fun x => congrModDisc S μ ((p : Cp) ^ j * Y.cs * x) c),
            projectedPiece N j eqv EP (Y.rk (leastLevelForRadius Y j r - j)) x
              (fun i' => N.B.e (Y.rho (leastLevelForRadius Y j r)) i' l) := by
        funext i
        rfl
      rw [e1, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsec' := (hp.2 x (Finset.mem_filter.1 hx).1).1
      rw [← hsec'.2, Matrix.mulVec_mulVec, hcomp]
    have := congrFun hcol i
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using this
  refine ⟨?_, ?_⟩
  · unfold levelClassProjector
    rw [← Matrix.mul_assoc, hM]
  · unfold levelClassProjector
    rw [Matrix.mul_assoc, N.B.e_idem r hr]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
