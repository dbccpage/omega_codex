import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem top_at_smul {X : Ctx p} {M : Mod X} (z : Pt M) (x c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC) :
    z.HasBlockPointAt x (c • y) ↔ z.HasBlockPointAt x y := by
  refine and_congr_right fun _ => forall_congr' fun k => ⟨fun ⟨la, h⟩ => ⟨la * c, fun j => ?_⟩,
    fun ⟨la, h⟩ => ⟨la * c⁻¹, fun j => ?_⟩⟩
  · rw [h j, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · rw [h j, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem vis_smul_of_ne_zero₂ {X : Ctx p} {M : Mod X} (z : Pt M) (c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC)
    (h : z.IsVisible₂ y) : z.IsVisible₂ (c • y) := by
  obtain ⟨h1, XX, h2, h3⟩ := h
  refine ⟨smul_ne_zero hc h1, XX, h2, ?_⟩
  have : z.etaAt XX (c • y) = z.etaAt XX y := by
    funext i k
    classical
    unfold Pt.etaAt
    exact Finset.sum_congr (Finset.filter_congr fun x _ => top_at_smul z x c hc y) fun _ _ => rfl
  rwa [this]

theorem top_eqv_symm {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a b, β (a + b) = β a + β b) {x x' : CC} (e : Eqv β x x') : Eqv β x' x := by
  obtain ⟨a, rfl⟩ := e
  have h0 : β 0 = 0 := by simpa using hβ 0 0
  refine ⟨-a, ?_⟩
  rw [add_assoc, ← hβ, add_neg_cancel, h0, add_zero]

theorem top_eqv_trans {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a b, β (a + b) = β a + β b) {x x' x'' : CC} (e : Eqv β x x') (e' : Eqv β x' x'') : Eqv β x x'' := by
  obtain ⟨a, rfl⟩ := e
  obtain ⟨b, rfl⟩ := e'
  exact ⟨a + b, by rw [hβ, add_assoc]⟩

theorem top_beta_add {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

end
end AbsoluteGrothendieck.LevelTower
