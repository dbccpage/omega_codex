import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterUniqueness.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_diagonal : ST.ordinaryPointDiagonalChar (p := p) := by
  intro C 𝒦 _ E B c i δ hδ b₀ V hV hc
  obtain ⟨hcont, hwt, hfr⟩ := hδ
  have diag : ∀ s t : 𝒦.fixingSubgroup, V (s * t) i i = V s i i * V t i i := fun s t => by
    rw [hV.mul s t, Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hV.tri s i k h, zero_mul]
      · rw [hV.tri t k i h, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h1 : V 1 i i = 1 := by
    rw [hV.wt 1 (by simp [ArtinSoluble.L.HasDeg]) i]
    simp [ArtinAllFields.EF.EveryFieldAutomorphy.toQ]
  let a : 𝒦.fixingSubgroup →* PadicAlgCl p := b₀.f.toMonoidHom.comp δ
  let d : 𝒦.fixingSubgroup →* PadicAlgCl p := ⟨⟨fun s => V s i i, h1⟩, diag⟩
  have ca : Continuous a := b₀.cont hcont
  have cd : Continuous d := (continuous_apply i).comp ((continuous_apply i).comp hV.cont)
  exact DFunLike.congr_fun (ArtinAllFieldsProofs.CharacterExtInertiaFrobenius.char_ext ca cd (fun s hs => (hwt b₀ s hs).trans (hV.wt s hs i).symm)
    fun s hs => (hfr b₀ s hs).trans (hc s hs).symm)

end ArtinAllFieldsProofs.CrystallinePath
