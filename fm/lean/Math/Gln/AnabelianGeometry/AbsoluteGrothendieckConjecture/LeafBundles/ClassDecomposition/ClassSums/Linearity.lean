import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.CommuteWithUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.DecomposableAdditivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LargerDisc

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem clsVec_linear (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))) (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) :
    classSumsLinear N P eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) := by
  classical
  intro m hjm hrm f hf v hv c
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j m hjm hrm
  obtain ⟨hfκ, -, hfdec⟩ := hC f hf
  have hrep : ∀ κ, latticeModPowRep S.h j κ ∈ S.lat 0 := fun κ => natCast_vector_mem_lat_zero (S := S) _
  have hfκ0 : ∀ κ, isogenyComponents Y j f κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun κ =>
    mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' (Y.rho_mem _)).1 hrm (hfκ κ)
  have huv : ∀ κ, Y.ua (latticeModPowRep S.h j κ) • v ∈ idempotentBundleSections (N.B.e (Y.rho m)) (Y.rho m) := fun κ =>
    sec_smul_mem (ua_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem m) (hrep κ)) hv
  have hsplit : ∀ u : Fin N.B.n → MvPowerSeries (Fin S.g) Cp, f • u =
      ∑ κ, subst (S.powerSeriesFamilyIterate L.pp j) (isogenyComponents Y j f κ) • (Y.ua (latticeModPowRep S.h j κ) • u) := by
    intro u
    conv_lhs => rw [hfdec]
    unfold isogenyRecombine
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [smul_smul, mul_comm]
  have hdec : ∀ κ, ∀ i, isDecomposableSeries Y j
      ((subst (S.powerSeriesFamilyIterate L.pp j) (isogenyComponents Y j f κ) • (Y.ua (latticeModPowRep S.h j κ) • v)) i) := by
    intro κ i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact isDecomposableSeries_subst_mul_ua_mul (hfκ0 κ) κ (isDec_of_tate hW j m hjm hrm (hv.1 i))
  rw [hsplit v, classSumVector_sum_dec N j eqv XP EP hW _ _ (fun κ _ i => hdec κ i) _ _ c,
    hsplit]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [classSumVector_subst_smul N j eqv XP EP hW m hjm hrm (hfκ0 κ) (huv κ).1,
    classSumVector_ua_smul N P eqv hW hsec hna hB m hjm hrm (hrep κ) hv c]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
