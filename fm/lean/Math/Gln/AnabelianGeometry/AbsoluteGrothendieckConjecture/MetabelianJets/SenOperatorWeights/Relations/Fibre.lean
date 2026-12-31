import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.HomomorphismDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.ConstantTerms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.Main

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_mul_augmentation_eq_zero_of_mem_span {A C ι : Type} [CommRing A] [CommRing C] {R : ℕ} (ε : A →+* C) (ψ : Fin R → C)
    (w : ι → Fin R → A) (hw : ∀ k, ∑ r, ψ r * ε (w k r) = 0) (m : Fin R → A)
    (hm : m ∈ Submodule.span A (Set.range w)) : ∑ r, ψ r * ε (m r) = 0 := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact hw k
  | zero => simp
  | add x y _ _ h1 h2 => simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  | smul a x _ h1 =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm (ψ _), ← Finset.mul_sum, h1, mul_zero]

theorem relationModuleFibreAtOne_holds : relationModuleFibreAtOne p := by
  classical
  rintro X V h R f act ab b D U q ⟨hV, hP, hfull, hb, hF, hq⟩ ψ
  obtain ⟨π, hπ, he, hrep⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_dual_homs p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p hb)
  have hε : ∀ y ∈ V.comap X.pr, ∀ r, MvPowerSeries.constantCoeff (D y r) = π r y := fun y hy r =>
    constantCoeff_foxDerivation_eq_coord hb (a := fun y => ab (X.pr y)) hF.1 (fun r => by simpa using hF.2.1 r) hF.2.2.2.1 hπ he hy r
  have hab : ∀ y ∈ V.comap X.pr, ∀ i, ab (X.pr y) i = ∑ r, ab (X.pr (b r)) i * π r y :=
    fun y hy i => hrep _ (isHom_ab_comp_pr X hP i) y hy
  have hk : ∀ z, X.pr z = 1 → z ∈ V.comap X.pr := fun z hz => by
    rw [Subgroup.mem_comap, hz]; exact V.one_mem
  have hw : ∀ k, X.pr (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) = 1 := fun k => by simp [pr_surfaceRelator_eq_one X]
  constructor
  · intro hψ
    have hzc : Continuous (GaussFieldAbelConverse.zc p) := (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p)
      (fun a : ℤ_[p] => padicComplex_norm_algebraMap (a : ℚ_[p]))).continuous
    let φ : V.comap X.pr → ℂ_[p] := fun y => ∑ r, ψ r * GaussFieldAbelConverse.zc p (π r y)
    have hφ : isContinuousHomToCp p (V.comap X.pr) φ :=
      ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hzc.comp (hπ i).1.domRestrict), fun u w => by
        have e : ∀ i, π i ((u * w : V.comap X.pr) : X.Ph) = π i u + π i w := fun i => (hπ i).2 _ u.2 _ w.2
        simp only [φ, e, map_add, mul_add, Finset.sum_add_distrib]⟩
    have hker : ∀ y : V.comap X.pr, X.pr y = 1 → φ y = 0 := fun y hy => by
      have := sum_mul_augmentation_eq_zero_of_mem_span ((GaussFieldAbelConverse.zc p).comp (MvPowerSeries.constantCoeff (σ := Fin h) (R := ℤ_[p]))) ψ _ hψ _
        (foxDerivation_ker_pr_mem_span_relations X V hV hP hF hq y hy)
      simpa only [RingHom.comp_apply, hε y y.2] using this
    have hlin : ∀ t : Fin R → ℤ_[p], (∀ i, ∑ r, ab (X.pr (b r)) i * t r = 0) →
        ∑ r, ψ r * GaussFieldAbelConverse.zc p (t r) = 0 := fun t ht => by
      obtain ⟨y, hy, hyt⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_coords_eq_of_dual_homs p (isOpen_comap_pr X hV) π hπ he t
      have h0 : ab (X.pr y) = 0 := funext fun i => by
        rw [hab y hy i]; simpa only [hyt, Pi.zero_apply] using ht i
      have := complexHom_eq_zero_of_ker_pr_of_padicHom_pr_eq_zero X hV hφ hker ⟨y, hy⟩ (hfull _ hy h0)
      simpa only [φ, hyt] using this
    have hs : ∀ i : Fin h, ∃ y ∈ V.comap X.pr, ab (X.pr y) = Pi.single i 1 := fun i => by
      obtain ⟨v, hv, hvi⟩ := hP.2.2.2.1 (Pi.single i 1)
      obtain ⟨y, rfl⟩ := X.lift.2.2.2.1 v
      exact ⟨y, hv, hvi⟩
    choose s hsW hs1 using hs
    refine ⟨fun i => ∑ r, ψ r * GaussFieldAbelConverse.zc p (π r (s i)), fun r0 => ?_⟩
    have := hlin (fun r => (if r = r0 then 1 else 0) - ∑ i, ab (X.pr (b r0)) i * π r (s i)) fun j => by
      have e : ∀ i, ∑ r, ab (X.pr (b r)) j * (ab (X.pr (b r0)) i * π r (s i)) =
          ab (X.pr (b r0)) i * (Pi.single i 1 : Fin h → ℤ_[p]) j := fun i => by
        rw [← hs1 i, hab _ (hsW i) j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [e, Pi.single_apply]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, apply_ite (GaussFieldAbelConverse.zc p), map_one, map_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sum, map_mul, Finset.mul_sum,
      sub_eq_zero] at this
    rw [this, Finset.sum_comm]
    simp only [form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  · rintro ⟨c, hc⟩ k
    simp only [hc, hε _ (hk _ (hw k))]
    rw [← form_eq_sum_of_eq_sum_mul c _ _ _ (hab _ (hk _ (hw k))), hw k, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1]
    simp [form]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
