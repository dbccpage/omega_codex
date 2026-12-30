import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClass

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hol_comp_surjective {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h h' : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (π : (Fin h' → ℤ_[p]) → Fin h → ℤ_[p]) (hπ : Function.Surjective π) {f : PowerSeries CC} (hf : Hol β f) :
    Hol (fun a => β (π a)) f := fun r hr => by
  classical
  obtain ⟨T, g, h1, h2⟩ := hf r hr
  have hs := Function.rightInverse_surjInv hπ
  refine ⟨T.image (Function.surjInv hπ), fun a => g (π a), ?_, fun a ha => ?_⟩
  · rw [Finset.sum_image (Function.injective_surjInv hπ).injOn, h1]
    exact Finset.sum_congr rfl fun a _ => by simp only [hs a]
  · obtain ⟨a, h3, rfl⟩ := Finset.mem_image.mp ha
    simp only [hs a]
    exact h2 a h3

theorem depthZeroStepCuspValues_of_in₂ (h : In p) : DepthZeroStepCuspValues p := by
  intro X A M z hn hz
  have hex := h.h.ex.2.2.2 X
  obtain ⟨M0, hM0, hf0⟩ := hex.1 M.V M.ex.1
  obtain ⟨-, -, act, cc, up, U0, hP, -, hB⟩ := M0.ex
  obtain ⟨D, T, hM⟩ := hex.2.1 M.V M0.d M0.e M.R M.b act M0.ab cc up M.ex.1 M.ex.2.1 (hM0 ▸ hP) hB.1
  let M' : Mod X := ⟨M.V, M0.d, M0.e, M.R, M.b, M0.ab, D, T, hM⟩
  have hf : M'.IsFull := show Full p X.ρ M.V M0.ab from hM0 ▸ hf0
  obtain ⟨π, hπ⟩ := (hex.2.2 M).2.2.2.1 M' le_rfl hf
  obtain ⟨z0, U, hU, hz0⟩ := (hex.2.2 M').2.2.1 A hf
  obtain ⟨z', s, hk, hs, hz'⟩ := (h.step0 X M M' z π rfl hπ).2 A hz ⟨U, hU, fun u hu v hv h0 =>
    eq_zero_of_forall_form_eq_zero h.h z0 _ fun j => by
      rw [(hz0 u hu v hv).2 j, h0, show form (z0.c j) (0 : M'.B) = 0 by simp [form],
        show (u : padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] u), mul_zero]⟩
  refine ⟨M', z', s, hk, hf, hz', fun c t y U1 α H hc hF ε hε => ?_⟩
  obtain ⟨-, hcl, w, hw, hval⟩ := (vanishingCuspClass_of_in₂ h X A M z c t y U1 hn hz hc).2 α H hF
  have hsur : Function.Surjective π := fun a => by
    obtain ⟨v, hv, rfl⟩ := CU.exists_mem_ab_eq₅ M a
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
    have h5 := congrArg s.φ (hval _ (CU.isHom_ab_apply₅ M' i))
    simp only [map_sum, map_mul, h4] at h5
    rw [← h5, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun r _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul (hv2 r) ((z'.G.io_norm _).trans_le (norm_zc_le_one₂ (M'.ab (M'.b r) i)))
      (norm_nonneg _) hε.le |>.trans_eq (mul_one ε))
    rw [← norm_mul, sub_mul]
    rfl

end
end AbsoluteGrothendieck.W82.Eg
