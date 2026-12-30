import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Isomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem sg_tp_generators (Y : ClosedProPSurfaceGroup p) : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, isProPSurfaceGroup_surfaceSystem_top Y.sf⟩
theorem fullTowerOfCompleteCurve_generators (Y : ClosedProPSurfaceGroup p) : fullTowerOfCompleteCurve p Y.Q (tp Y.a) (tp Y.b) :=
  fullTowerOfCompleteCurve_of_semilinearStable p _ _ _ (rep_of p _ _) (towerMapsRestrictExtend_holds _ _) (fullTowerSemilinearStable_of p _ _ _ (rep_of p _ _))
theorem lift_unique_of_constants_and_group (T : BranchedGaloisCover (Qb p) Y.Q) (hF : T.IsFreeOnPlacesWithGenus Y.g) {σ τ τ' κ B B'} (h : T.LiesOverWithActionFixing σ τ κ B) (h' : T.LiesOverWithActionFixing σ τ' κ B') : τ = τ' := by
  classical
  have hS : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) := by
    intro B B'
    obtain ⟨⟨R⟩, -⟩ := rep_of p (Qb p) Y.Q T
    obtain ⟨G1, ρ, _, _, hG, -, hl⟩ := fullTowerOfCompleteCurve_generators Y (sg_tp_generators Y) T R (B ∪ B') hF
    obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 G1 hG
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, h1, h2, h3⟩ := hl ⟨σ, hc σ hσ⟩
    exact ⟨τ, τ, _, ⟨h1, h2, fun z hz => h3 z (Finset.mem_union_left _ hz)⟩,
      ⟨h1, h2, fun z hz => h3 z (Finset.mem_union_right _ hz)⟩, trivial⟩
  have hU := (iso_holds_surface p Y.Q _ _ (sg_tp_generators Y) T T hF hF hS).unique
    (y₁ := { (τ.trans τ'.symm).toRingHom with
      commutes' := fun c => by
        show τ'.symm (τ _) = _
        rw [h.1, ← h'.1, RingEquiv.symm_apply_apply] })
    (y₂ := AlgHom.id _ _) (fun d z => by
      show τ'.symm (τ _) = T.af d (τ'.symm (τ z))
      rw [RingEquiv.symm_apply_eq, h.2.1, h'.2.1, RingEquiv.apply_symm_apply]) (fun _ _ => rfl)
  ext z
  have : τ'.symm (τ z) = z := DFunLike.congr_fun hU z
  exact (RingEquiv.symm_apply_eq _).1 this
theorem exists_lift_action (Z : Ac Y) (T : BranchedGaloisCover (Qb p) Y.Q) (hO : Z.ActsOnTowerNearOne ⊤ T) (hl : ∀ e, ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) ∅) :
    ∃ t : Z.E →* RingAut T.KK, (∀ e, T.LiesOverWithActionFixing (Z.pr e) (t e) (Z.κ e) ∅) ∧ (∀ q, t (Z.j q) = T.af q) ∧ ∀ z, IsOpen {e | t e z = z} := by
  choose t ht using hl
  have hm : ∀ e e', t (e * e') = t e * t e' := fun e e' => lift_unique_of_constants_and_group T hO.1 (ht _) (B' := ∅) ⟨fun c => by
      show t e (t e' _) = _
      rw [(ht e').1, (ht e).1, map_mul]; rfl, fun d z => by
      show t e (t e' _) = T.af _ (t e (t e' z))
      rw [(ht e').2.1, (ht e).2.1, map_mul]; rfl, by simp⟩
  refine ⟨MonoidHom.mk' t hm, ht, fun q => lift_unique_of_constants_and_group T hO.1 (ht _) (B' := ∅) ⟨fun c => ?_, fun d z => ?_, by simp⟩, fun z => ?_⟩
  · rw [T.lin.1, (Z.inn 1 q).2]; rfl
  · have : Z.κ (Z.j q) d = q * d * q⁻¹ := Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
    rw [this, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]; simp
  · obtain ⟨U, hU⟩ := hO.2 {z}
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (H₂ := (MulAction.stabilizer (RingAut T.KK) z).comap (MonoidHom.mk' t hm)) (fun e he => ?_) U.isOpen
    obtain ⟨τ, hτ⟩ := hU e trivial he
    show t e z = z
    rw [lift_unique_of_constants_and_group T hO.1 (ht e) hτ]
    exact hτ.2.2 z (by simp)
theorem exists_ringAut_action_on_fixedField (Z : Ac Y) (hE : Z.IsExactOpenImage) (T : BranchedGaloisCover (Qb p) Y.Q) (R : TowerInAlgebraicClosure₂ T) (t : Z.E →* RingAut T.KK) (ht : ∀ e, T.LiesOverWithActionFixing (Z.pr e) (t e) (Z.κ e) ∅)
    (hj : ∀ q, t (Z.j q) = T.af q) : ∃ a : Z.pr.range →* RingAut R.M, ∀ e m, R.j (a (Z.pr.rangeRestrict e) m) = t e (R.j m) := by
  have hi : Function.Injective R.j := R.j.toRingHom.injective
  have h1 : ∀ e m, ∃ m', R.j m' = t e (R.j m) := fun e m => (R.fix _).2 fun d => by
    obtain ⟨d', rfl⟩ := (Z.κ e).surjective d
    rw [← (ht e).2.1, (R.fix _).1 ⟨m, rfl⟩]
  choose f hf using h1
  let a0 : Z.E → RingAut R.M := fun e =>
    { toFun := f e
      invFun := f e⁻¹
      left_inv := fun m => hi (by rw [hf, hf, ← RingAut.mul_apply, ← map_mul]; simp)
      right_inv := fun m => hi (by rw [hf, hf, ← RingAut.mul_apply, ← map_mul]; simp)
      map_mul' := fun m m' => hi (by simp only [hf, map_mul])
      map_add' := fun m m' => hi (by simp only [hf, map_add]) }
  have ha : ∀ e m, R.j (a0 e m) = t e (R.j m) := hf
  let a1 : Z.E →* RingAut R.M := MonoidHom.mk' a0 fun e e' => RingEquiv.ext fun m => hi (by
    rw [RingAut.mul_apply, ha, ha, ha, map_mul, RingAut.mul_apply])
  refine ⟨Z.pr.rangeRestrict.liftOfSurjective Z.pr.rangeRestrict_surjective ⟨a1, fun e he => ?_⟩, fun e m => ?_⟩
  · rw [MonoidHom.ker_rangeRestrict, hE.1] at he
    obtain ⟨q, rfl⟩ := he
    refine RingEquiv.ext fun m => hi ?_
    show R.j (a0 _ m) = R.j m
    rw [ha, hj, (R.fix _).1 ⟨m, rfl⟩]
  · rw [MonoidHom.liftOfRightInverse_comp_apply]; exact ha e m
end
theorem lb_CI : ExtensionDictionary → TowerActionIsCurve := by
  intro hD p _ Y Z φ hE hφ T hO hl
  have hc := (hD p Y Z φ hE hφ).1
  obtain ⟨t, ht, hj, ho⟩ := exists_lift_action Z T hO hl
  obtain ⟨⟨R⟩, -⟩ := rep_of p (Qb p) Y.Q T
  obtain ⟨a, ha⟩ := exists_ringAut_action_on_fixedField Z hE T R t ht hj
  obtain ⟨-, -, -, ε, -, ⟨hg, -, -, -, -, hk, -, -, hε, -⟩, -⟩ := fullTowerOfCompleteCurve_generators Y (sg_tp_generators Y) T R ∅ hO.1
  have hi : Function.Injective R.j := R.j.toRingHom.injective
  let π := φ.toMonoidHom.comp R.π
  have hπ : ∀ γ, π γ = 1 ↔ R.π γ = 1 := fun γ => φ.map_eq_one_iff
  have hm : ∀ w, w ∈ CrossedProductExtension.Fx π ↔ w ∈ Set.range R.ι := fun w => by
    rw [R.img, IntermediateField.mem_fixedField_iff]
    exact forall_congr' fun γ => by rw [MonoidHom.mem_ker, hπ]
  let ψ : T.KK ≃+* CrossedProductExtension.Fx π := RingEquiv.ofBijective (R.ι.codRestrict (CrossedProductExtension.Fx π) fun z => (hm _).2 ⟨z, rfl⟩)
    ⟨RingHom.injective _, fun w => by
      obtain ⟨z, hz⟩ := (hm w).1 w.2
      exact ⟨z, Subtype.ext hz⟩⟩
  have hψ : ∀ z, (ψ z : AlgebraicClosure R.M) = R.ι z := fun _ => rfl
  have hψj : ∀ m, algebraMap R.M (CrossedProductExtension.Fx π) m = ψ (R.j m) := fun m => Subtype.ext (by rw [hψ, R.ovr]; rfl)
  let Φ : Z.E →* RingAut (CrossedProductExtension.Fx π) := MonoidHom.mk' (fun e => (ψ.symm.trans (t e)).trans ψ) fun e e' => RingEquiv.ext fun z => by
    show ψ (t (e * e') (ψ.symm z)) = ψ (t e (ψ.symm (ψ (t e' (ψ.symm z)))))
    rw [RingEquiv.symm_apply_apply, map_mul, RingAut.mul_apply]
  have hΦ : ∀ e z, Φ e (ψ z) = ψ (t e z) := fun e z => by
    show ψ (t e (ψ.symm (ψ z))) = _
    rw [RingEquiv.symm_apply_apply]
  have hΦo : ∀ z, IsOpen {e | Φ e z = z} := fun z => by
    obtain ⟨z, rfl⟩ := ψ.surjective z
    simpa only [hΦ, ψ.injective.eq_iff] using ho z
  refine ⟨R.M, _, _, inferInstance, _, inferInstance, Fin.elim0, ∅, π, a, ε, Φ, hg, fun c => c.elim0, by simp,
    hc.comp R.cont, φ.surjective.comp R.surj, fun γ => (hπ γ).trans (hk γ), fun σ => ⟨fun s => hi ?_, fun c => c.elim0⟩,
    (injective_iff_map_eq_one _).2 fun e he => ?_, hΦo, fun γ z => ?_, fun e m => ?_, fun S hS => CrossedProductExtension.ProfiniteSections.artinSurjectivity_holds _ _ Φ hΦo S fun z hz => ?_,
    hε, fun c => c.elim0⟩
  · obtain ⟨e, rfl⟩ := Z.pr.rangeRestrict_surjective σ
    rw [ha, R.j.commutes, R.j.commutes, (ht e).1]; rfl
  · have h1 : ∀ z, t e z = z := fun z => ψ.injective (by rw [← hΦ, he]; rfl)
    have h2 : e ∈ Z.pr.ker := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective (by rw [← (ht e).1, h1]; rfl)
    rw [hE.1] at h2
    obtain ⟨q, rfl⟩ := h2
    have : q = 1 := T.inj (by rw [← hj, map_one]; exact RingEquiv.ext h1)
    rw [this, map_one]
  · obtain ⟨z, rfl⟩ := ψ.surjective z
    have : Z.pr.rangeRestrict.ker.subtype (π γ) = Z.j (R.π γ) := hφ _
    rw [this, hΦ, hj, hψ, hψ, R.eqv]
  · rw [hψj, hψj, hΦ, ha]
  · obtain ⟨z, rfl⟩ := ψ.surjective z
    have h1 : ∀ e, t e z = z := fun e => ψ.injective (by rw [← hΦ, hz])
    obtain ⟨m, rfl⟩ := (R.fix z).2 fun d => by rw [← hj, h1]
    rw [← hψj]
    refine hS m fun σ => hi ?_
    obtain ⟨e, rfl⟩ := Z.pr.rangeRestrict_surjective σ
    rw [ha, h1]
end ProPGrothendieck.SurfaceActionWeightCriterion
