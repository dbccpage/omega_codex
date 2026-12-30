import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_weight_vector_iff_finrank_eigenspace_pos {h : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : Lat p act N) (k : ℤ) :
    (∃ c : Fin h → ℂ_[p], c ≠ 0 ∧ WtF p act k c) ↔
      0 < Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' N) (k : ℂ_[p])) := by
  rw [Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨c, hc, hw⟩
    exact ⟨⟨c, Module.End.mem_eigenspace_iff.2 (hL.2.2.2.2 k c hw)⟩, fun e => hc (congrArg Subtype.val e)⟩
  · rintro ⟨⟨x, hx⟩, hx0⟩
    obtain ⟨c, w, hc, hw⟩ := hL.2.2.2.1
    by_contra hn
    have hne : ∀ j, w j ≠ k := fun j e => hn ⟨c j, hc.ne_zero j, e ▸ hw j⟩
    have hsp : x ∈ Submodule.span ℂ_[p] (Set.range c) := by
      rw [hc.span_eq_top_of_card_eq_finrank' (by simp)]
      exact Submodule.mem_top
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hsp
    have h1 := Module.End.mem_eigenspace_iff.1 hx
    rw [map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    have h2 : ∑ j, (a j * ((w j : ℂ_[p]) - k)) • c j = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Matrix.toLin'_apply, hL.2.2.2.2 _ _ (hw j), smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    have h3 : ∀ j, a j = 0 := fun j =>
      (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hc _ h2 j)).resolve_right
        (sub_ne_zero.2 fun e => hne j (Int.cast_injective e))
    exact hx0 (Subtype.ext (by simp [h3]))

theorem ab_pos : WeightOneOccurs p := by
  intro X M
  have hL : Lat p M.act M.N := ⟨M.p3, M.lat, M.cont, M.ht, M.sen⟩
  have hm := ab_mult X.hyp X.unif M.V_open M.pair M.full hL
  refine ⟨(exists_weight_vector_iff_finrank_eigenspace_pos hL 1).2 (by rw [hm]; simp), fun b hb hc => ?_⟩
  have h1 := (exists_weight_vector_iff_finrank_eigenspace_pos hL _).1 hc
  rw [hm, if_neg (by omega), if_neg (by omega)] at h1
  exact Nat.pos_of_mul_pos_left h1

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
