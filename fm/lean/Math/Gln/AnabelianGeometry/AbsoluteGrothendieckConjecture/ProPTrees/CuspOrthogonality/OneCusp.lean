import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CuspOrthogonality.OpenNormalSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sd_chi {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ}
    {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x) (j0 : Fin g) :
    ∃ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
      χ (α j0) = Multiplicative.ofAdd 1 ∧ ∀ c, χ (x c) = 1 := by
  classical
  have hcomm : ∀ u v : Multiplicative (ZMod p), u * v * u⁻¹ * v⁻¹ = 1 := fun u v => by
    rw [mul_right_comm u v, mul_inv_cancel, one_mul, mul_inv_cancel]
  have hpg : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
    rw [pow_one]; exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  obtain ⟨t, ⟨htl, hta, -, htx⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod p)) hpg
    (fun j => if j = j0 then Multiplicative.ofAdd 1 else 1) (fun _ => 1) (fun _ => 1) (by
      unfold rel; simp only [hcomm]; simp)
  exact ⟨t, htl, by simpa using hta j0, htx⟩

theorem orthogonalityOneCusp_holds : OrthogonalityOneCusp p := by
  intro F _ _ _ _ _ _ g n α β x hF hM D _ _ _ _ _ _ G A B i i' r t c0 hD hn _ c y
  have hc0 : c0 = c := by subst hn; exact Subsingleton.elim _ _
  have hg : 0 < g := by have := hM.2.1; omega
  obtain ⟨χ, hχl, hχa, hχx⟩ := sd_chi p hM ⟨0, hg⟩
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hri' : ∀ z, r (i' z) = z := hD.2.2.2.2.2.2.1
  set H : Subgroup D := (χ.comp r).ker with hHdef
  have hHo : IsOpen (H : Set D) := by
    have : (H : Set D) = r ⁻¹' (χ ⁻¹' {1}) := by
      ext z; simp [H, MonoidHom.mem_ker]
    rw [this]; exact (hχl.isOpen_fiber 1).preimage hr
  have hxH : i (x c) ∈ H := by simp [H, MonoidHom.mem_ker, hri, hχx]
  have haH : i (α ⟨0, hg⟩) ∉ H := by
    intro h
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hri, hχa] at h
    exact one_ne_zero (ofAdd_eq_one.mp h)
  have hvH : i (α ⟨0, hg⟩) * i' (α ⟨0, hg⟩)⁻¹ ∈ H := by simp [H, MonoidHom.mem_ker, hri, hri']
  have hSD : Surf p (⊤ : Subgroup D) := ⟨G, A, B, hD.2.1⟩
  refine ⟨fun W hWn hWo => ?_, fun W hWn hWo => ?_⟩
  · haveI := hWn
    exact sd_desc p hD.1 hSD hWn hWo inferInstance (hWo.inter hHo) inf_le_left (i y) (i (x c))
      (sd_lvl_second p hD c hc0 H _ hxH haH hvH y (W ⊓ H) inferInstance (hWo.inter hHo) inf_le_right)
  · haveI := hWn
    exact sd_desc p hD.1 hSD hWn hWo inferInstance (hWo.inter hHo) inf_le_left (i (x c)) (i y)
      (sd_lvl_first p hD c hc0 H _ hxH haH hvH y (W ⊓ H) inferInstance (hWo.inter hHo) inf_le_right)

end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
