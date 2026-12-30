import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DualBasesStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem partsHaveDualBases_of (h0 : M0) (hB1 : B1) : PartsHaveDualBases := by
  intro l _ Ω κ F _ _ _ _ b a ε M i hS
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hch, hfb, -⟩ := (h0 l Ω F).2 κ b
  have hff : IsFunField κ (M.Fb i) := (M.rd i).1
  have hX : IsConstantFieldExtension₄ l κ (M.Fb i) κ (M.Fb i) := by
    refine ⟨Fact.out, hch, hκ, hfb, hκ, hff, hff, ⟨?_, ?_⟩, fun c => rfl⟩
    · rw [eq_top_iff]
      intro x _
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
    · intro s hs
      exact hs
  obtain ⟨n, u, u', N, hD, -⟩ := hB1 l κ (M.Fb i) κ (M.Fb i) hX a ε hS ∅ 0 (by simp)
  have e1 : Set.range (algebraMap κ κ) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  have e2 : Set.range (algebraMap (M.Fb i) (M.Fb i)) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [e1, e2] at hD
  exact ⟨n, u, u', N, hD⟩
end PadicSections.G.LocalCurveModels
