import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.Existence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ConjugatePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.Defs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem visible_comp_automorphism_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (t l : ℕ) (e : CrossedProductAtEveryPrime A) (he : e ∈ Φ.E0) (hN : Φ.N l e = 1)
    (γ : Φ.C l ≃+* Φ.C l) (h1 : ∀ a, ‖γ a‖ = ‖a‖) (h2 : ∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (glAtEveryPrime e • a))
    (h3 : ∀ j, γ ((Φ.z l).G.θ j) = (Φ.z l).G.θ j) (y : Φ.J l → Φ.C l) (hy : (Φ.zt t l).IsVisiblePoint₂ y) :
    (Φ.zt t l).IsVisiblePoint₂ fun j => γ (y j) := by
  have h := Vt.visible_levelMatrix_mulVec₃_atEveryPrime Φ.toApAtEveryPrime hI t l he γ h1 h2 (fun j => by
    rw [h3, hN]; simp [Matrix.one_apply, apply_ite]) hy
  have e1 : ((Φ.N l e).map (Φ.z l).G.io *ᵥ fun j => γ (y j)) = fun j => γ (y j) := by
    rw [hN, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  exact e1 ▸ h

theorem exists_isLimitForm₄_atEveryPrime (hI : InAtEveryPrime p) (hDec : WeightZeroOneDecompositionAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (l : ℕ) :
    ∃ δ Ch Cht, IsLimitForm₄AtEveryPrime Φ l δ Ch Cht := by
  choose δt Cht h1 h2 h3 h4 h5 using fun t => exists_unscaled_curve_form_atEveryPrime hI hG Φ l t
  obtain ⟨U, hU, -, hUe⟩ := (hNL X A Φ.toApAtEveryPrime.toScAtEveryPrime l).2.2.2.1
  obtain ⟨K, hK, hKf⟩ := hDec.2 (U ⊓ A.G1) (hU.inter A.G1_open)
  have hfix : ∀ t m, ∀ u ∈ U ⊓ A.G1, u • (Cht t).coeff m = (Cht t).coeff m := by
    intro t m u hu
    obtain ⟨φ, f1, f2, f3, f4⟩ := (hI.emb _ _ (Φ.z l).G (Φ.z l).G u 1 1
      (fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp)
      (fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp) (mul_one _)).1
    have f5 : ∀ k, φ ((Φ.z l).G.θ k) = (Φ.z l).G.θ k := fun k => by
      rw [f3]; simp [Matrix.one_apply, apply_ite]
    let γ : Φ.C l ≃+* Φ.C l := RingEquiv.ofBijective φ ⟨φ.injective, f4 (mul_one _)⟩
    have hγ : ∀ a, γ a = φ a := fun _ => rfl
    obtain ⟨e1, e2⟩ := hUe (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr ⟨u, hu.2⟩) (one_mem _) hu.1
    obtain ⟨e3, e4⟩ := hUe (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr ⟨u⁻¹, inv_mem hu.2⟩) (one_mem _) (inv_mem hu.1)
    refine h5 t u γ f2 f5 (visible_comp_automorphism_atEveryPrime hI Φ t l _ e1 e2 γ f1 f2 f5) (visible_comp_automorphism_atEveryPrime hI Φ t l _ e3 e4 γ.symm
      (fun a => by rw [← f1 (γ.symm a), ← hγ, RingEquiv.apply_symm_apply]) (fun a => ?_) fun j => ?_) m
    · rw [RingEquiv.symm_apply_eq, hγ, f2]
      exact congrArg _ (Dc.padicAbsGalois_smul_inv_smul u a).symm
    · rw [RingEquiv.symm_apply_eq, hγ, f5]
  obtain ⟨δ, Ch, d1, d2, d3, d4⟩ := exists_ultralimit_form_atEveryPrime hI K hK _ _ δt Cht h1 (fun t => (h4 t ℂ_[p]).1.2.1) h2 h3
    fun t m => hKf _ (hfix t m)
  exact ⟨δ, Ch, Cht, d2, d3, d4, d1.mono fun t ht => ht ▸ h4 t⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end
