import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageAction.LevelFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageContinuity.VectorNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageContinuity.ActionOnFunctions

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ)

include hW in
theorem directImageIdempotent_column_mem_directImageSections {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (x : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    (fun y => directImageIdempotent Y N j r y x) ∈ directImageSections N j r :=
  ⟨fun y => directImageIdempotent_mem N hW j hr y x, mulVec_column_eq_of_mul_eq (directImageIdempotent_mul N hW j hr hr) x⟩

theorem w_expand {r : ℝ} {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ directImageSections N j r) : w = ∑ x, w x • (fun y => directImageIdempotent Y N j r y x) := by
  conv_lhs => rw [← hw.2]
  exact mulVec_eq_sum_smul_columns _ w

theorem rho_expand (σ : N.H) {r : ℝ}
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) :
    directImageAction N j σ w = ∑ x, Y.act σ (w x) • directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) := by
  conv_lhs => rw [w_expand N j hw]
  exact rho_cols N j σ Finset.univ (fun x => w x) (fun x => fun y => directImageIdempotent Y N j r y x)

include hW in
theorem isogenyComponents_zero (κ : Fin S.h → Fin (p ^ j)) : isogenyComponents Y j 0 κ = 0 := by
  have h := isogenyComponents_dec (Y := Y) hW j (fun _ => (0 : MvPowerSeries (Fin S.g) Cp))
    (fun _ => (tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)).zero_mem)
  rw [isogenyRecombine_zero (Y := Y) j] at h
  exact congrFun h κ

include hW in
theorem directImageIdempotent_eq_zero {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (h0 : N.B.e r = 0) : directImageIdempotent Y N j r = 0 := by
  have hn : N.B.e (Y.rho (directImageLevel Y j r)) = 0 := by
    rw [← leafBundle_idempotent_mul_idempotent N hr (Y.rho_mem _), h0, zero_mul]
  unfold directImageIdempotent
  rw [hn]
  funext a b
  simp only [regularRepMatrix, Matrix.zero_apply, zero_mul]
  exact isogenyComponents_zero hW j _

include hW in
theorem eq_zero_of_mem_directImageSections {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (h0 : N.B.e r = 0)
    {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ directImageSections N j r) :
    w = 0 := by
  rw [← hw.2, directImageIdempotent_eq_zero N hW j hr h0, Matrix.zero_mulVec]

include hW in
theorem rho_col_mem {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (σ : N.H)
    (x y : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    directImageAction N j σ (fun y => directImageIdempotent Y N j r y x) y ∈ tateAlgebraEqualRadius Cp S.g r := by
  obtain ⟨-, h2, -, -⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  exact mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hr).1 h2 ((rho_col N hW j hr σ x).2 y)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
