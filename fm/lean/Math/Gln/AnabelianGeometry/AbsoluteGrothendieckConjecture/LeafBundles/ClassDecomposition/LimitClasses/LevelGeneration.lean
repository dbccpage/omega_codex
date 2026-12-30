import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GenerationNearClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GrowthRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LargerDisc
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.SlowGrowthComponents

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem big_level (j : ℕ) {r t : ℝ} (hr : r < 1) (ht : t < 1) :
    ∃ nb : ℕ, L.n0 + j ≤ nb ∧ Y.rho L.n0 ≤ Y.rk (nb - j) ∧ r ≤ Y.rho nb ∧ t ≤ Y.rk (nb - j) := by
  have h1 : max (max r t) (Y.rho L.n0) < 1 := max_lt (max_lt hr ht) (Y.rho_mem L.n0).2.1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (Y.rk_tend.eventually (lt_mem_nhds h1))
  refine ⟨m + L.n0 + j, by omega, ?_, ?_, ?_⟩
  · rw [show m + L.n0 + j - j = m + L.n0 by omega]
    exact (le_max_right _ _).trans (hm _ (by omega)).le
  · have h := (hm (m + L.n0 + j) (by omega)).le
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans
      (h.trans (rk_le_rho Y _ (by omega)))
  · rw [show m + L.n0 + j - j = m + L.n0 by omega]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (hm _ (by omega)).le

open Classical in
theorem classProjector_level_generation (hW : W4Norm S) (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    (hL : classSumsLinear N P eqv XP EP (p * ‖(p : Cp) ^ j * Y.cs‖))
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (c y : Cp)
    (hyc : congrModDisc S (p * ‖(p : Cp) ^ j * Y.cs‖) y c) :
    imageGeneratedBy N (levelClassProjector N j eqv XP EP (p * ‖(p : Cp) ^ j * Y.cs‖) c r) r
      (sectionGrowthLe N r y (p * ‖(p : Cp) ^ j * Y.cs‖)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hr0 : 0 < r := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp hr
  set μ := p * ‖(p : Cp) ^ j * Y.cs‖ with hμdef
  set m := leastLevelForRadius Y j r with hmdef
  have hs := leastLevelForRadius_spec Y j hr.2.1
  rw [← hmdef] at hs
  obtain ⟨hjm, hrm, -, hrρm⟩ := hs
  have hρm := Y.rho_mem m
  have hRm := Y.rk_mem (m - j)
  obtain ⟨nb, hjb, hrb, hrρb, norms_le_uniformBound⟩ :=
    big_level (Y := Y) j (show r < 1 from hr.2.1) (max_lt hρm.2.1 hRm.2.1)
  have hbig1 : Y.rho m ≤ Y.rk (nb - j) := (le_max_left _ _).trans norms_le_uniformBound
  have hbig2 : Y.rk (m - j) ≤ Y.rk (nb - j) := (le_max_right _ _).trans norms_le_uniformBound
  have hRb := Y.rk_mem (nb - j)
  have hρb := Y.rho_mem nb
  have hrR : r ≤ Y.rho m := hrρm
  have hpieces : ∀ l : Fin N.B.n, ∀ x ∈ XP,
      projectedPiece N j eqv EP (Y.rk (nb - j)) x (fun i => N.B.e (Y.rho nb) i l) ∈
        idempotentBundleSections (N.B.e (Y.rk (nb - j))) (Y.rk (nb - j)) ∧
      sectionGrowthLe N (Y.rk (nb - j)) ((p : Cp) ^ j * Y.cs * x) μ
        (projectedPiece N j eqv EP (Y.rk (nb - j)) x (fun i => N.B.e (Y.rho nb) i l)) := by
    intro l x hx
    exact (section_eq_sum_directImageSection_pieces N P eqv hW hsec hna nb hjb hrb XP EP
      (fun x hx => (hB.2.1 _ hRb x hx).1) (fun x hx => (hB.2.1 _ hRb x hx).2.1)
      (fun x hx => (hB.2.1 _ hRb x hx).2.2.1) (fun x hx w hw => ((hB.2.1 _ hRb x hx).2.2.2.2.2.1 w).1 hw)
      (hB.2.2.2.1 _ hRb) (col_mem_idempotentBundleSections N nb l)).2 x hx
  refine gen_of_K N h0 hsub hr hρm hρb hrR hrρb XP (fun x => (p : Cp) ^ j * Y.cs * x)
    _ c y hyc (projectedPiece N j eqv EP (Y.rk (m - j))) (projectedPiece N j eqv EP (Y.rk (nb - j)))
    ?_ ?_ ?_ ?_
  · intro w hw
    exact classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr m hjm hrm hrρm hw c
  · intro w hw
    exact classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr nb hjb hrb hrρb hw c
  · intro l x hx
    obtain ⟨hsec', hslow'⟩ := hpieces l x hx
    refine ⟨AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sec_restr N.B (radii_pos' hρm).1 hRb hρm hbig1 hsec', ?_⟩
    exact (sectionsOfGrowthLe_of_radius_le N.B (radii_pos' hRb).1 hr0 hRb hr (hrR.trans hbig1)
      (⟨hsec', hslow'⟩ : _ ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sectionsOfGrowthLe N.B _ _ _)).2
  · intro l x hx x' hx'
    obtain ⟨hsec', hslow'⟩ := hpieces l x hx
    have hu1 := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sec_restr N.B (radii_pos' hρm).1 hRb hρm hbig1 hsec'
    have hg := sectionsOfGrowthLe_of_radius_le N.B (radii_pos' hRb).1 (radii_pos' hRm).1 hRb hRm hbig2
      (⟨hsec', hslow'⟩ : _ ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sectionsOfGrowthLe N.B _ _ _)
    exact projectedPiece_piece N P eqv hW hsec hna hB m hjm hrm hu1 hg.1 hx hg.2 x' hx'

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
