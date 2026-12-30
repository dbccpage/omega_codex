import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.DerivationLeibnizRule

namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}


theorem mem_range_of_algebraic_over_fieldRange {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] (χ : K →+* Ω) {s : Ω}
    (h : isAlgebraicOverSubfield χ.fieldRange s) : ∃ c, χ c = s := by
  obtain ⟨q, hq0, hqc, hqs⟩ := h
  have hl : q ∈ Polynomial.lifts χ := (Polynomial.lifts_iff_coeff_lifts q).mpr fun n => by
    obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp (hqc n)
    exact ⟨c, hc⟩
  obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts q).mp hl
  have hmem : s ∈ (q'.map χ).roots := (Polynomial.mem_roots hq0).mpr hqs
  rw [(IsAlgClosed.splits q').roots_map_of_ne_zero hq0] at hmem
  obtain ⟨c, -, hc⟩ := Multiset.mem_map.mp hmem
  exact ⟨c, hc⟩

theorem mem_subfield_of_algebraic_of_isAlgClosed {K : Type} [Field K] (C : Subfield K) [IsAlgClosed C] {s : K} (h : isAlgebraicOverSubfield C s) : s ∈ C := by
  obtain ⟨q, hq0, hqc, hqs⟩ := h
  obtain ⟨c, hc⟩ := mem_range_of_algebraic_over_fieldRange C.subtype ⟨q, hq0, fun n => ⟨⟨q.coeff n, hqc n⟩, rfl⟩, hqs⟩
  exact hc ▸ c.2

theorem eq_zero_of_sum_theta_mul_eq_zero {n : ℕ} (G : GaussField₂ p n) (c : Fin n → G.CC) (hc : ∀ j, c j ∈ G.C') (h0 : ∑ j, G.θ j * c j = 0) :
    ∀ j, c j = 0 := by
  have hli := (algebraicIndependent_theta_over_constants G (k := G.C') fun c => c.2).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h3 := hli (fun j => ⟨c j, hc j⟩) (by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h0
    rw [Algebra.smul_def, mul_comm]
    rfl)
  exact fun j => congrArg Subtype.val (h3 j)

end
end AbsoluteGrothendieck.W82.Ff
