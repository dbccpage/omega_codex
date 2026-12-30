import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.SlowGrowthComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GrowthRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageBound.ProjectorsFixed

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem exists_level_le_rk_sub_and_le_rho (Y : leafFunctionData S L) (j : ℕ) {a : ℝ} (ha : a < 1) :
    ∃ n : ℕ, L.n0 + j ≤ n ∧ a ≤ Y.rk (n - j) ∧ a ≤ Y.rho n := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (Y.rk_tend.eventually (lt_mem_nhds ha))
  refine ⟨m + L.n0 + j, by omega, ?_, ?_⟩
  · rw [show m + L.n0 + j - j = m + L.n0 by omega]
    exact (hm _ (by omega)).le
  · exact (hm (m + L.n0 + j) (by omega)).le.trans (rk_le_rho Y _ (by omega))

theorem mem_idempotentBundleSections_of_radius_le (N : leafBundle S L Y) {R R' : ℝ} (hR : R ∈ admissibleNormRadii Cp p)
    (hR' : R' ∈ admissibleNormRadii Cp p) (hle : R ≤ R') {u : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hu : u ∈ idempotentBundleSections (N.B.e R') R') : u ∈ idempotentBundleSections (N.B.e R) R := by
  refine ⟨fun i => mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hR).1 hle (hu.1 i), ?_⟩
  conv_lhs => rw [← hu.2]
  rw [Matrix.mulVec_mulVec, (N.B.idempotent_compat R' hR' R hR hle).2, hu.2]

theorem mul_cols {m : ℕ} {R : Type*} [CommRing R] (A T E : Matrix (Fin m) (Fin m) R)
    (h : ∀ l, A.mulVec (fun i => E i l) = T.mulVec (fun i => E i l)) : A * E = T * E := by
  refine Matrix.ext fun i l => ?_
  have := congrFun (h l) i
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

open Classical in
theorem idem_orth (hW : W4Norm S)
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
    (hμ : 0 ≤ (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {c c' : Cp}
    (hc : c ∈ latticeDiscClassReps S _ hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x))
    (hc' : c' ∈ latticeDiscClassReps S _ hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x)) :
    levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r =
      levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r ∧
    (c' ≠ c → levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c' r = 0) := by
  classical
  obtain ⟨hn1, hn2, hn3, hn4⟩ := leastLevelForRadius_spec Y j hr.2.1
  have hrkn := Y.rk_mem (leastLevelForRadius Y j r - j)
  have hrhon := Y.rho_mem (leastLevelForRadius Y j r)
  have ha : max (max r (Y.rho (leastLevelForRadius Y j r))) (max (Y.rk (leastLevelForRadius Y j r - j)) (Y.rho L.n0)) < 1 :=
    max_lt (max_lt hr.2.1 hrhon.2.1) (max_lt hrkn.2.1 (Y.rho_mem L.n0).2.1)
  obtain ⟨n'', hj'', hrk'', hrho''⟩ := exists_level_le_rk_sub_and_le_rho Y j ha
  have hR'' := Y.rk_mem (n'' - j)
  have h1 : r ≤ Y.rho n'' := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hrho''
  have h2 : Y.rho (leastLevelForRadius Y j r) ≤ Y.rk (n'' - j) :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hrk''
  have h3 : Y.rk (leastLevelForRadius Y j r - j) ≤ Y.rk (n'' - j) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hrk''
  have h4 : Y.rho L.n0 ≤ Y.rk (n'' - j) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hrk''
  have hpieces : ∀ (l : Fin N.B.n), ∀ x ∈ XP,
      projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l) ∈
        idempotentBundleSections (N.B.e (Y.rk (n'' - j))) (Y.rk (n'' - j)) ∧
      sectionGrowthLe N (Y.rk (n'' - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l)) := by
    intro l
    exact (section_eq_sum_directImageSection_pieces N P eqv hW hsec hna n'' hj'' h4 XP EP
      (fun x hx => (hB.2.1 _ hR'' x hx).1) (fun x hx => (hB.2.1 _ hR'' x hx).2.1)
      (fun x hx => (hB.2.1 _ hR'' x hx).2.2.1) (fun x hx w hw => ((hB.2.1 _ hR'' x hx).2.2.2.2.2.1 w).1 hw)
      (hB.2.2.2.1 _ hR'') (col_mem_idempotentBundleSections N n'' l)).2
  have hK'' : ∀ (l : Fin N.B.n) (d : Cp),
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) d r).mulVec (fun i => N.B.e (Y.rho n'') i l) =
        ∑ x ∈ XP.filter (fun x => congrModDisc S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) ((p : Cp) ^ j * Y.cs * x) d),
          projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l) := by
    intro l d
    rw [classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr n'' hj'' h4 h1 (col_mem_idempotentBundleSections N n'' l) d]
    rfl
  have hKu : ∀ (l : Fin N.B.n), ∀ x ∈ XP, ∀ d' : Cp,
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) d' r).mulVec
        (projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l)) =
      classSumVector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (Y.rk (leastLevelForRadius Y j r - j)) d'
        (projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l)) := by
    intro l x hx d'
    have hu := hpieces l x hx
    have huρ := mem_idempotentBundleSections_of_radius_le N hrhon hR'' h2 hu.1
    exact classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr _ hn1 hn2 hn4 huρ d'
  have hpc : ∀ (l : Fin N.B.n), ∀ x ∈ XP, ∀ d' : Cp,
      classSumVector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (Y.rk (leastLevelForRadius Y j r - j)) d'
        (projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l)) =
      if congrModDisc S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) ((p : Cp) ^ j * Y.cs * x) d' then
        projectedPiece N j eqv EP (Y.rk (n'' - j)) x (fun i => N.B.e (Y.rho n'') i l) else 0 := by
    intro l x hx d'
    have hu := hpieces l x hx
    have huρ := mem_idempotentBundleSections_of_radius_le N hrhon hR'' h2 hu.1
    have hurk := mem_idempotentBundleSections_of_radius_le N hrkn hR'' h3 hu.1
    have hslow := (sectionsOfGrowthLe_of_radius_le N.B (radii_pos' hR'').1 (radii_pos' hrkn).1 hR'' hrkn h3
      (⟨hu.1, hu.2⟩ : _ ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sectionsOfGrowthLe N.B _ _ _)).2
    exact classSumVector_piece N P eqv hW hsec hna hB _ hn1 hn2 huρ hurk hx hslow d'
  have hFe := (idempotent_mul_classProjector N P eqv hW hsec hna hB ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c hr).2
  have hFe' := (idempotent_mul_classProjector N P eqv hW hsec hna hB ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c' hr).2
  have hE : N.B.e (Y.rho n'') * N.B.e r = N.B.e r := (N.B.idempotent_compat _ (Y.rho_mem n'') r hr h1).1
  refine ⟨?_, fun hne => ?_⟩
  · have hcols := mul_cols
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r)
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r) (N.B.e (Y.rho n'')) (fun l => by
        rw [← Matrix.mulVec_mulVec, hK'' l c, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hKu l x (Finset.mem_filter.1 hx).1 c, hpc l x (Finset.mem_filter.1 hx).1 c,
          if_pos (Finset.mem_filter.1 hx).2])
    calc levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
          levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r
        = (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
          levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r * N.B.e (Y.rho n'')) * N.B.e r := by
          rw [Matrix.mul_assoc _ (N.B.e (Y.rho n'')), hE, Matrix.mul_assoc, hFe]
      _ = levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r := by
          rw [hcols, Matrix.mul_assoc, hE, hFe]
  · have hcols := mul_cols
      (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
        levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c' r) 0 (N.B.e (Y.rho n'')) (fun l => by
        rw [← Matrix.mulVec_mulVec, hK'' l c', Matrix.mulVec_sum, Matrix.zero_mulVec]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hKu l x (Finset.mem_filter.1 hx).1 c, hpc l x (Finset.mem_filter.1 hx).1 c, if_neg]
        intro hnc
        exact latticeDiscClassReps_sep S hμ _ c' hc' c hc hne
          (congrModDisc_trans S (congrModDisc_symm S (Finset.mem_filter.1 hx).2) hnc))
    calc levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
          levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c' r
        = (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c r *
          levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) c' r * N.B.e (Y.rho n'')) * N.B.e r := by
          rw [Matrix.mul_assoc _ (N.B.e (Y.rho n'')), hE, Matrix.mul_assoc, hFe']
      _ = 0 := by rw [hcols, Matrix.zero_mul, Matrix.zero_mul]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
