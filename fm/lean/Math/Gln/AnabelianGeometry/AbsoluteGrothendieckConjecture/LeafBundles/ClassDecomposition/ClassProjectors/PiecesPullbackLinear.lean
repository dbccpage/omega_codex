import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PartitionOfIdempotent

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem componentsInCoordinates_subst_smul (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {m k : ℕ} (eqv : Fin m ≃ Fin k × (Fin S.h → Fin (p ^ j))) {c : MvPowerSeries (Fin S.g) Cp}
    (hc : c ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) {v : Fin k → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    componentsInCoordinates Y j eqv (subst (S.powerSeriesFamilyIterate L.pp j) c • v) = c • componentsInCoordinates Y j eqv v := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr0
  have h0 : 0 < Y.rho L.n0 := (radii_pos' (Y.rho_mem _)).1
  have key : ∀ i, isogenyComponents Y j (subst (S.powerSeriesFamilyIterate L.pp j) c * v i) = fun κ => c * isogenyComponents Y j (v i) κ := by
    intro i
    have hvi := (hC _ (hv i)).2.2
    have hh : ∀ κ, isogenyComponents Y j (v i) κ ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
      fun κ => mem_tateAlgebraEqualRadius_of_radius_le h0 hr0 ((hC _ (hv i)).1 κ)
    conv_lhs => rw [hvi]
    exact isogenyComponents_subst_iterate_mul hW j hc _ hh
  funext q
  show isogenyComponents Y j (subst (S.powerSeriesFamilyIterate L.pp j) c * v (eqv q).1) (eqv q).2 =
    c * isogenyComponents Y j (v (eqv q).1) (eqv q).2
  rw [key]

variable (N : leafBundle S L Y) (j : ℕ) {k : ℕ}
    (eqv : Fin k ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))
    (XP : Finset Cp) (EP : Cp → ℝ → Matrix (Fin k) (Fin k) (MvPowerSeries (Fin S.g) Cp))

theorem projectedPiece_subst_smul (hW : W4Norm S) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {c : MvPowerSeries (Fin S.g) Cp} (hc : c ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0))
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (r' : ℝ) (x : Cp) :
    projectedPiece N j eqv EP r' x (subst (S.powerSeriesFamilyIterate L.pp j) c • v) =
      subst (S.powerSeriesFamilyIterate L.pp j) c • projectedPiece N j eqv EP r' x v := by
  unfold projectedPiece
  rw [componentsInCoordinates_subst_smul hW j n hjn hr0 eqv hc hv, Matrix.mulVec_smul]
  funext i
  show isogenyRecombine Y j (fun κ => c * ((EP x r').mulVec (componentsInCoordinates Y j eqv v)) (eqv.symm (i, κ))) =
    subst (S.powerSeriesFamilyIterate L.pp j) c * isogenyRecombine Y j (fun κ => ((EP x r').mulVec (componentsInCoordinates Y j eqv v)) (eqv.symm (i, κ)))
  rw [subst_iterate_mul_isogenyRecombine]

theorem classSumVector_subst_smul (hW : W4Norm S) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {c : MvPowerSeries (Fin S.g) Cp} (hc : c ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0))
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (μ r' : ℝ) (c0 : Cp) :
    classSumVector N j eqv XP EP μ r' c0 (subst (S.powerSeriesFamilyIterate L.pp j) c • v) =
      subst (S.powerSeriesFamilyIterate L.pp j) c • classSumVector N j eqv XP EP μ r' c0 v := by
  unfold classSumVector
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => projectedPiece_subst_smul N j eqv EP hW n hjn hr0 hc hv r' x

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
