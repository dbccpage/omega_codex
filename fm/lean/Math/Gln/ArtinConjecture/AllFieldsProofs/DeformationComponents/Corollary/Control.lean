import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.CorollaryReduction
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RootSizes.Marks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem cor_control : ST.cor_control (p := p) := by
  intro C 𝒦 _ w₁ I _ G₁ G₂ c _ hctl E E' X ρX N wN ρN zN hD hG₁ x hx
  choose α hα i hi using hx
  obtain ⟨n, hn, hβ⟩ := hD.2 x (fun u => α u (i u)) fun u => ⟨α u, hα u, i u, rfl⟩
  choose β hr hβ₀ hlast hmid using hβ
  have hG := hG₁ n
  rw [hD.1, map_natCast] at hG
  have hV : (fun u s => (ρN u s).map n.f) = fun u => pt ρX (x u) := funext hn
  rw [hV] at hG
  refine hctl _ _ hG (fun u j => ?_) fun u => ?_
  · by_cases hj : j.val + 1 < C.N
    · rw [hmid u j hj]
      exact mul_ne_zero (FrobeniusRootSize.roots_ne (hr u) _) (zpow_ne_zero _ FrobeniusRootSize.p_ne)
    · obtain rfl : j = Fin.last _ := Fin.ext (by have := j.isLt; simp only [Fin.val_last, ArtinAllFields.EF.Const.N] at *; omega)
      rw [hlast u]
      exact mul_ne_zero (FrobeniusRootSize.roots_ne (hr u) _) (zpow_ne_zero _ FrobeniusRootSize.p_ne)
  · rw [FrobeniusRootSize.size_eq C 𝒦 w₁ _ (β u 0) (hlast u), hβ₀ u]
    exact hi u

end ArtinAllFieldsProofs.CrystallinePath
