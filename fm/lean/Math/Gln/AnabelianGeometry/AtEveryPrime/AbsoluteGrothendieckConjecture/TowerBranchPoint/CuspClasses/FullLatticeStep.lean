import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.FullLatticeStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CappedDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClass

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem depthZeroStepCuspValues_of_in₂_atEveryPrime (h : InAtEveryPrime p) : DepthZeroStepCuspValuesAtEveryPrime p := by
  intro X A M z hn hz
  have hex := h.h.ex.2.2.2 X
  obtain ⟨M0, hM0, hf0⟩ := hex.1 M.V M.ex.1
  obtain ⟨-, -, act, cc, up, U0, hP, -, hB⟩ := M0.ex
  obtain ⟨D, T, hM⟩ := hex.2.1 M.V M0.d M0.e M.R M.b act M0.ab cc up M.ex.1 M.ex.2.1 (hM0 ▸ hP) hB.1
  let M' : ModAtEveryPrime X := ⟨M.V, M0.d, M0.e, M.R, M.b, M0.ab, D, T, hM⟩
  have hf : M'.IsFull := show Full p X.ρ M.V M0.ab from hM0 ▸ hf0
  obtain ⟨π, hπ⟩ := (hex.2.2 M).2.2.2.1 M' le_rfl hf
  obtain ⟨z0, U, hU, hz0⟩ := (hex.2.2 M').2.2.1 A hf
  obtain ⟨z', s, hk, hs, hz'⟩ := (h.step0 X M M' z π rfl hπ).2 A hz ⟨U, hU, fun u hu v hv h0 =>
    eq_zero_of_forall_form_eq_zero_atEveryPrime h.h z0 _ fun j => by
      rw [(hz0 u hu v hv).2 j, h0, show form (z0.c j) (0 : M'.B) = 0 by simp [form],
        show (u : padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] u), mul_zero]⟩
  refine ⟨M', z', s, hk, hf, hz', fun c t y U1 α H hc hF ε hε => ?_⟩
  obtain ⟨-, hcl, w, hw, hval⟩ := (vanishingCuspClass_of_in₂_atEveryPrime h X A M z c t y U1 hn hz hc).2 α H hF
  have hsur : Function.Surjective π := fun a => by
    obtain ⟨v, hv, rfl⟩ := CU.exists_mem_ab_eq₅_atEveryPrime M a
    exact ⟨_, (hπ v hv).symm⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (((h.h.cl X M z).2.2.2.2.2.2.1 _).2.1 w).mp hw
  have hsame := h.same X M M0.d M0.e M0.ab D T π z hM hπ
  refine (h.r4 X M M' z z' s _ w hcl (Submodule.subset_span ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩) ε hε).mono
    fun N ⟨v, hv, hv2⟩ => ⟨v, hv, fun i => ?_⟩
  · rw [hs]
    exact hol_comp_surjective z.β π hsur (h1 i)
  · rw [hs]
    exact (congrArg (fun T1 => ThetaConnection T1 w i) hsame).trans (h2 i)
  · rw [hs, ← h3]
    exact Finset.sum_congr rfl fun r _ => congrArg (fun a => w r * (es (z.β a) - 1)) (hπ _ (M.b r).2).symm
  · have h4 : ∀ a, s.φ (z.G.zp a) = z'.G.zp a := fun a => s.mapCompEmbedding _
    have h5 := congrArg s.φ (hval _ (CU.isHom_ab_apply₅_atEveryPrime M' i))
    simp only [map_sum, map_mul, h4] at h5
    rw [← h5, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun r _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul (hv2 r) ((z'.G.io_norm _).trans_le (norm_zc_le_one₂ (M'.ab (M'.b r) i)))
      (norm_nonneg _) hε.le |>.trans_eq (mul_one ε))
    rw [← norm_mul, sub_mul]
    rfl

end

end AbsoluteGrothendieck.W82.Eg
