import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.IsometryDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity

namespace AbsoluteGrothendieck.ConstantClassPlane.Bp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]

theorem exists_isAlgebraic_norm_sub_lt₃ (S : W4Base p Cp G) (E : Subfield Cp) (hH : S.H' ≤ E) (hK : S.K' ≤ E) (c : Cp) (ε : ℝ)
    (hε : 0 < ε) : ∃ y : Cp, IsAlgebraic E y ∧ ‖c - y‖ < ε := by
  let A : Subfield Cp := (algebraicClosure E Cp).toSubfield
  have hA : ∀ y, y ∈ A ↔ IsAlgebraic E y := fun y => mem_algebraicClosure_iff
  let L : Subfield Cp := A.topologicalClosure
  have hLc : IsClosed (L : Set Cp) := A.isClosed_topologicalClosure
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let _ : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with
      non_trivial := ⟨⟨(p : Cp)⁻¹, inv_mem (natCast_mem _ p)⟩, by
        show 1 < ‖(p : Cp)⁻¹‖
        rw [norm_inv, S.norm_p, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace L := hLc.completeSpace_coe
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure E Cp).isAlgClosed
  let _ : Algebra A L := (Subfield.inclusion A.le_topologicalClosure).toAlgebra
  have hd : DenseRange (algebraMap A L) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨b, hb, h⟩ := Metric.mem_closure_iff.mp (show (x : Cp) ∈ closure (A : Set Cp) from x.2) δ hδ
    exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, h⟩
  have : IsAlgClosed L := IsAlgClosed.of_denseRange hd
  have hF : S.F' ≤ L := by
    intro x hx
    show x ∈ closure (A : Set Cp)
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨w, hw, h⟩ := S.F'_dense x hx δ hδ
    refine ⟨w, (Subfield.closure_le (t := A)).mpr ?_ hw, by rwa [dist_eq_norm]⟩
    rintro a (ha | ha)
    · exact (hA a).mpr (isAlgebraic_algebraMap (⟨a, hH ha⟩ : E))
    · exact (hA a).mpr (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.isAlgebraic_of_subfield_le hK ha)
  have hc : c ∈ L := by
    rw [← SetLike.mem_coe, ← hLc.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨y, hy, h⟩ := S.dense_alg c δ hδ
    obtain ⟨q, hq0, hq⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.isAlgebraic_of_subfield_le hF hy
    obtain ⟨u, hu⟩ := AbsoluteGrothendieck.ConstantClassPlane.Grp.gr_root L.subtype q hq0 y (by rw [eval_map]; exact hq)
    exact ⟨y, hu ▸ u.2, by rwa [dist_eq_norm]⟩
  obtain ⟨b, hb, h⟩ := Metric.mem_closure_iff.mp (show c ∈ closure (A : Set Cp) from hc) ε hε
  exact ⟨b, (hA b).mp hb, by rwa [← dist_eq_norm]⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Bp
