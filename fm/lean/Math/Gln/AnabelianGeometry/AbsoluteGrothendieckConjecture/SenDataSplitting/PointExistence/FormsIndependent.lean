import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.LinearForms

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeffs_eq_zero_of_sum_forms_eq_zero {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c0 : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    (hHT : openActionHodgeTateData p d e act c0 up) (zc : Fin (d + 1) → Fin (d + 1 + e) → ℂ_[p])
    (hz : LinearIndependent ℂ_[p] zc)
    (hw : ∀ k, (fun i => c0 k (Pi.single i 1)) ∈ Submodule.span ℂ_[p] (Set.range zc))
    (lc : Fin (d + 1) → ℂ_[p]) (lu : Fin e → ℂ_[p])
    (hl : ∀ a, ∑ j, lc j * ht_C (zc j) a + ∑ l, lu l * up l a = 0) : lc = 0 ∧ lu = 0 := by
  set w : Fin (d + 1) → Fin (d + 1 + e) → ℂ_[p] := fun k i => c0 k (Pi.single i 1) with hwdef
  have hc0 : ∀ k a, c0 k a = ht_C (w k) a := fun k a => apply_eq_linearForm_single (c0 k) (hHT.2.2.1 k) a
  have hind := hHT.2.2.2.2.2.2.2
  have hwi : LinearIndependent ℂ_[p] w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∀ a, ∑ j, g j * c0 j a + ∑ l, (0 : Fin e → ℂ_[p]) l * up l a = 0 := fun a => by
      have e1 : ∑ j, g j * c0 j a = ht_C (∑ j, g j • w j) a := by
        rw [linearForm_sum_smul]; simp only [hc0]
      rw [e1, hg]
      simp [ht_C_apply]
    exact fun i => congrFun (hind g 0 h0).1 i
  have hle : Submodule.span ℂ_[p] (Set.range w) ≤ Submodule.span ℂ_[p] (Set.range zc) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hw k)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hwi, finrank_span_eq_card hz])
  have hv : ∑ j, lc j • zc j ∈ Submodule.span ℂ_[p] (Set.range w) := by
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hv
  have hμ0 := hind μ lu fun a => by
    have e1 : ∑ j, μ j * c0 j a = ∑ j, lc j * ht_C (zc j) a := by
      rw [← linearForm_sum_smul, ← hμ, linearForm_sum_smul]
      simp only [hc0]
    rw [e1]
    exact hl a
  refine ⟨?_, hμ0.2⟩
  have hv0 : ∑ j, lc j • zc j = 0 := by
    rw [← hμ, hμ0.1]
    simp
  funext j
  exact Fintype.linearIndependent_iff.mp hz lc hv0 j

end
end AbsoluteGrothendieck.W71.Ex
