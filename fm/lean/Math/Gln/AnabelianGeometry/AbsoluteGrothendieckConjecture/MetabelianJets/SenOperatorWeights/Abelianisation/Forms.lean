import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem continuous_padicInt_coeff_map : Continuous (GaussFieldAbelConverse.zc p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

theorem ab_form_hom (hab : ∀ i, IsHom p V fun y => ab y i) (c : Fin h → ℂ_[p]) :
    isContinuousHomToCp p V fun v : V => form c (ab v) := by
  refine ⟨continuous_finsetSum _ fun i _ => (continuous_padicInt_coeff_map.comp (hab i).1.domRestrict).mul continuous_const,
    fun u v => ?_⟩
  simp only [form, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hab i).2 _ u.2 _ v.2
  simp only at this
  rw [Subgroup.coe_mul, this, map_add, add_mul]

theorem abelianisation_action_equivariant (hP : Pair p ρ V act ab) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {v : F} (hv : v ∈ V) :
    ab (ρ σ v) = acZ p act σ (ab v) := funext fun j => OpenGroupFoxCalculus.abelianCoords_action_eq_sum hP σ hσ hv j

theorem ab_eig (hP : Pair p ρ V act ab) {w : ℤ} {c : Fin h → ℂ_[p]} (hc : WtF p act w c) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      isCyclotomicEigenHom p ρ V H w fun v : V => form c (ab v) := by
  obtain ⟨H, ho, hle, hc⟩ := hc
  refine ⟨H, ho, hle, ab_form_hom hP.2.2.1 c, fun σ hσ u hu => ?_⟩
  show form c (ab (ρ σ u)) = cyclotomicCharPow p σ w * _
  rw [abelianisation_action_equivariant hP σ (hle hσ) u.2, hc σ hσ, W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  rfl

theorem ab_wt (hP : Pair p ρ V act ab) (w : ℤ) (c : Fin h → ℂ_[p]) :
    WtF p act w c ↔ (fun v : V => form c (ab v)) ∈ HomsOfWeight₂ p ρ V w := by
  constructor
  · intro hc
    obtain ⟨H, ho, hle, he⟩ := ab_eig hP hc
    exact ⟨H, ho, hle.trans hP.1, he⟩
  · rintro ⟨H, ho, hle, -, he⟩
    refine ⟨H ⊓ act.G, ho.inter act.G_open, inf_le_right, fun σ hσ a => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    have h1 := he ⟨σ, hle hσ.1⟩ hσ.1 ⟨v, hv⟩ ((hP.2.1 ⟨σ, hle hσ.1⟩ hσ.2 v).2 hv)
    rw [← W71.Ex.cyclotomicCharPow_eq_chi_zpow, ← abelianisation_action_equivariant hP ⟨σ, hle hσ.1⟩ hσ.2 hv]
    exact h1

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem ab_dual (hG : GalHypS p H0 F ρ) (hV : IsOpen (V : Set F)) :
    ∃ (n : ℕ) (g : Fin n → V) (π : F → Fin n → ℤ_[p]), (∀ i, IsHom p V fun y => π y i) ∧
      (∀ i j, π (g j) i = if j = i then 1 else 0) ∧ (∀ a, ∃ v ∈ V, π v = a) ∧
      (∀ l, IsHom p V l → ∀ x ∈ V, l x = ∑ i, l (g i) * π x i) ∧
      ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ = fun v : V => form (fun i => φ (g i)) (π v) := by
  classical
  obtain ⟨γ, a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV
  obtain ⟨π, hπ, he, hrep⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_dual_homs p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_surf p hS)
  let E : Fin γ ⊕ Fin γ ≃ Fin (γ + γ) := finSumFinEquiv
  have he' : ∀ i j : Fin (γ + γ), π (E.symm i) (Sum.elim a b (E.symm j) : V) = if j = i then 1 else 0 := by
    intro i j
    rw [he]
    simp
  refine ⟨γ + γ, fun j => Sum.elim a b (E.symm j), fun y i => π (E.symm i) y, fun i => hπ _, he',
    fun x => ?_, fun l hl x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨v, hv, hvx⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_coords_eq_of_dual_homs p hV π hπ he (fun i => x (E i))
    exact ⟨v, hv, funext fun i => (hvx _).trans (congrArg x (E.apply_symm_apply i))⟩
  · rw [hrep l hl x hx]
    exact (E.symm.sum_comp fun i => l (Sum.elim a b i : V) * π i x).symm
  · have h1 := ab_form_hom (V := V) (ab := fun y i => π (E.symm i) y) (fun i => hπ _)
      (fun i => φ (Sum.elim a b (E.symm i)))
    have h2 : ∀ j : Fin (γ + γ), φ (Sum.elim a b (E.symm j)) -
        form (fun i => φ (Sum.elim a b (E.symm i))) (fun i => π (E.symm i) (Sum.elim a b (E.symm j) : V)) = 0 := by
      intro j
      simp [form, he', apply_ite (GaussFieldAbelConverse.zc p)]
    have h3 := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf V hV a b hS _ ((ContinuousPadicComplexHoms p V).sub_mem (x := φ) hφ h1)
      (fun i => by simpa using h2 (E (Sum.inl i))) (fun i => by simpa using h2 (E (Sum.inr i)))
    exact sub_eq_zero.mp h3

theorem ab_fac (hG : GalHypS p H0 F ρ) (hV : IsOpen (V : Set F)) (hab : ∀ i, IsHom p V fun y => ab y i)
    (hon : ∀ a : Fin h → ℤ_[p], ∃ v ∈ V, ab v = a)
    (hfull : ∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ) :
    ∃ c : Fin h → ℂ_[p], φ = fun v : V => form c (ab v) := by
  classical
  obtain ⟨n, g, π, hπ, -, hs, hrep, hz⟩ := ab_dual hG hV
  let C : Matrix (Fin h) (Fin n) ℤ_[p] := fun j i => ab (g i) j
  have hC : ∀ v ∈ V, ab v = C.mulVec (π v) := by
    intro v hv
    funext j
    rw [hrep _ (hab j) v hv]
    simp [C, Matrix.mulVec, dotProduct]
  have hbij : Function.Bijective (Matrix.mulVecLin C) := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨v, hv, hvx⟩ := hs (x - y)
      have h0 : ab v = 0 := by
        rw [hC v hv, hvx, Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hxy
      funext i
      have := hfull v hv h0 _ (hπ i)
      simp only [hvx] at this
      simpa [sub_eq_zero] using this
    · obtain ⟨v, hv, hvz⟩ := hon z
      exact ⟨π v, by rw [Matrix.mulVecLin_apply, ← hC v hv, hvz]⟩
  let D := LinearMap.toMatrix' (LinearEquiv.ofBijective _ hbij).symm.toLinearMap
  have hD : ∀ v ∈ V, π v = D.mulVec (ab v) := by
    intro v hv
    rw [LinearMap.toMatrix'_mulVec, hC v hv]
    exact ((LinearEquiv.ofBijective _ hbij).symm_apply_apply (π v)).symm
  refine ⟨fun j => ∑ i, GaussFieldAbelConverse.zc p (D i j) * φ (g i), (hz φ hφ).trans (funext fun v => ?_)⟩
  rw [hD v v.2]
  simp only [form, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
