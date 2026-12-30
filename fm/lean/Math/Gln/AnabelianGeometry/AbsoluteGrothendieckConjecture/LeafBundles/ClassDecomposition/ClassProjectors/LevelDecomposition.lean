import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.ConnectionStable
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.LevelGeneration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.NonzeroClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageBound.OrthogonalIdempotents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.Linearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.ClassPermutation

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

open Classical in
theorem lvlW_of (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    (hL : classSumsLinear N P eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖))
    (hμ : 0 ≤ (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)
    (hIO : ∀ r ∈ admissibleNormRadii Cp p,
      ∀ c ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
            levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r =
          levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r ∧
        ∀ c' ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
          c' ≠ c → levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
            levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c' r = 0)
    (hRho : ∀ σ : N.H,
      ∀ x ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
      (∃ r ∈ admissibleNormRadii Cp p, levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r ≠ 0) →
      ∃ x' ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
        congrModDisc S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (chiTwistedAction S σ x) x' ∧
        ∀ r ∈ admissibleNormRadii Cp p,
          ∀ w ∈ subbundleSections N (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r) r,
            N.B.ρ σ w ∈ subbundleSections N (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x' r) r) :
    isWeakLevelDecomposition N ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)
      (latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x))
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)) := by
  refine ⟨latticeDiscClassReps_sep S hμ _, fun r hr x hx => ?_, fun r hr r' hr' hle x hx => ?_,
    fun r hr => levelClassProjector_sum N P eqv hW hsec hna hB hμ hr, fun x _ y hyx r hr => ?_, hRho⟩
  · obtain ⟨hI, hO⟩ := hIO r hr x hx
    have heF := idempotent_mul_classProjector N P eqv hW hsec hna hB ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x hr
    exact ⟨levelClassProjector_tate N P eqv hW hsec hna hB _ x hr, hI, heF.1, heF.2, fun y hy hyx => hO y hy hyx,
      levelClassProjector_connection_stable N P eqv hW hsec hna hB hL x hr hI⟩
  · exact levelClassProjector_mul_radius N P eqv hW hsec hB hL x hr hr' hle fun s hs => (hIO s hs x hx).1
  · exact classProjector_level_generation N P eqv hW (zero_mem_leafClassLattice S) (sub_mem_leafClassLattice S) hsec hna hB hL hr x y hyx

open Classical in
theorem lvlW_rho (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    (hμ : 0 ≤ (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)
    (hRho : ∀ σ : N.H,
      ∀ x ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
      (∃ r ∈ admissibleNormRadii Cp p, levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r ≠ 0) →
      ∃ x' ∈ latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
        congrModDisc S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (chiTwistedAction S σ x) x' ∧
        ∀ r ∈ admissibleNormRadii Cp p,
          ∀ w ∈ subbundleSections N (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r) r,
            N.B.ρ σ w ∈ subbundleSections N (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x' r) r) :
    isWeakLevelDecomposition N ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)
      (latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x))
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)) := by
  have hL := clsVec_linear N P eqv hW hsec hna hB
  exact lvlW_of N P eqv hW hsec hna hB hL hμ
    (fun r hr c hc => ⟨(idem_orth N P eqv hW hsec hna hB hL hμ hr hc hc).1,
      fun c' hc' hne => (idem_orth N P eqv hW hsec hna hB hL hμ hr hc hc').2 hne⟩) hRho

open Classical in
theorem classProjector_level_decomposition (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    (hμ : 0 ≤ (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) :
    isWeakLevelDecomposition N ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)
      (latticeDiscClassReps S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x))
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖)) := by
  have hL := clsVec_linear N P eqv hW hsec hna hB
  exact lvlW_rho N P eqv hW hsec hna hB hμ
    (lvl_rho N P eqv hW hsec hna hB hL hμ fun r hr c hc =>
      (idem_orth N P eqv hW hsec hna hB hL hμ hr hc hc).1)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
