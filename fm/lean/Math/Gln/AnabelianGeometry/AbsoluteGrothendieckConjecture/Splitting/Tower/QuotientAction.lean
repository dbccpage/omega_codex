import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.FloorExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.L0 (form)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem tw_ypair (hA : isJointlyContinuousAction p H0 F ρ) {W : Subgroup F} (Y : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W))
    {H : Subgroup (padicInertiaSubgroup p)} (ho : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H W)
    {h : ℕ} (ab : F → Fin h → ℤ_[p]) (hab : ∀ i, IsHom p W fun y => ab y i) (hon : ∀ a, ∃ v ∈ W, ab v = a)
    (hYab : ∀ φ : ContinuousPadicComplexHoms p W, φ ∈ Y ↔ ∃ c, ∀ v : W, (φ : W → ℂ_[p]) v = form c (ab v))
    (hY2 : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ l, IsHom p W l → ∀ φ φ' : ContinuousPadicComplexHoms p W,
      (∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
      (∀ v : W, (φ' : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l (ρ σ v))) → φ ∈ Y → φ' ∈ Y) :
    ∃ act : OpenInertiaAction p h, Pair p ρ W act ab ∧ act.G ≤ H := by
  classical
  choose u hu hue using fun j => hon (Pi.single j 1)
  have hac : ∀ (σ : H0) y, SenOperatorOnFunctions.ac p ρ (σ : padicInertiaSubgroup p) y = ρ σ y := fun σ y => by simp [SenOperatorOnFunctions.ac]
  let M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p] := fun σ i j => ab (SenOperatorOnFunctions.ac p ρ σ (u j)) i
  have hM : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ W, ab (ρ σ v) = (M σ).mulVec (ab v) := by
    intro σ hσ v hv
    funext i
    have hl : IsHom p W fun y => ab (ρ σ y) i := by
      refine ⟨(hab i).1.comp (hA.comp (Continuous.prodMk_right σ)).continuousOn
        fun y hy => (hK σ hσ y).2 hy, fun x hx y hy => ?_⟩
      simp only [map_mul]
      exact (hab i).2 _ ((hK σ hσ x).2 hx) _ ((hK σ hσ y).2 hy)
    let φ : ContinuousPadicComplexHoms p W := ab_Phi hab (Pi.single i 1)
    have hφ : ∀ w : W, (φ : W → ℂ_[p]) w = GaussFieldAbelConverse.zc p (ab w i) := fun w => by
      show form _ (ab w) = _
      simp [form, Pi.single_apply]
    have hφ'h : isContinuousHomToCp p W fun w : W => GaussFieldAbelConverse.zc p (ab (ρ σ w) i) := by
      refine ⟨continuous_padicInt_toCp.comp hl.1.domRestrict, fun x y => ?_⟩
      show GaussFieldAbelConverse.zc p (ab (ρ σ ((x : F) * y)) i) = GaussFieldAbelConverse.zc p (ab (ρ σ x) i) + GaussFieldAbelConverse.zc p (ab (ρ σ y) i)
      have e := hl.2 _ x.2 _ y.2
      simp only at e
      rw [e, map_add]
    let φ' : ContinuousPadicComplexHoms p W := ⟨fun w : W => GaussFieldAbelConverse.zc p (ab (ρ σ w) i), hφ'h⟩
    have hmem := hY2 σ hσ (fun y => ab y i) (hab i) φ φ' hφ (fun w => rfl)
      ((hYab φ).2 ⟨Pi.single i 1, fun w => rfl⟩)
    obtain ⟨c, hc⟩ := (hYab φ').1 hmem
    have hcj : ∀ j, c j = GaussFieldAbelConverse.zc p (ab (ρ σ (u j)) i) := fun j => by
      have := hc ⟨u j, hu j⟩
      simp only [hue j] at this
      rw [show (φ' : W → ℂ_[p]) ⟨u j, hu j⟩ = GaussFieldAbelConverse.zc p (ab (ρ σ (u j)) i) from rfl] at this
      simpa [form, Pi.single_apply] using this.symm
    have h1 := hc ⟨v, hv⟩
    rw [show (φ' : W → ℂ_[p]) ⟨v, hv⟩ = GaussFieldAbelConverse.zc p (ab (ρ σ v) i) from rfl] at h1
    simp only [form, hcj, ← map_mul, ← map_sum] at h1
    have h2 := padicInt_eq_zero_of_coe_complex_eq_zero (sub_eq_zero.2 h1 |> fun e => by rw [← map_sub] at e; exact e)
    rw [sub_eq_zero] at h2
    rw [h2]
    simp only [M, Matrix.mulVec, dotProduct, hac]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 : M 1 = 1 := by
    ext i j : 2
    have := hac 1 (u j)
    rw [map_one, MulAut.one_apply, OneMemClass.coe_one] at this
    simp only [M, this, hue, Matrix.one_apply, Pi.single_apply]
  have hmul : ∀ σ ∈ H, ∀ τ ∈ H, M (σ * τ) = M σ * M τ := by
    intro σ hσ τ hτ
    ext i j : 2
    have e1 := hac (⟨σ, hH0 hσ⟩ * ⟨τ, hH0 hτ⟩) (u j)
    have e2 := hac ⟨τ, hH0 hτ⟩ (u j)
    have e3 := congrFun (hM ⟨σ, hH0 hσ⟩ hσ _ ((hK ⟨τ, hH0 hτ⟩ hτ _).2 (hu j))) i
    rw [map_mul, MulAut.mul_apply] at e1
    rw [← e1, ← e2] at e3
    exact e3
  refine ⟨CleanQuotientHodgeTate.cl_act p H ho M h1 hmul, ⟨hH0, hK, hab, hon, fun σ hσ v hv i => ?_⟩, le_rfl⟩
  rw [hM σ hσ v hv]
  exact (CleanQuotientHodgeTate.cl_act_int (G := H) (hG := ho) (h1 := h1) (hmul := hmul) hσ (ab v) i).symm

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
