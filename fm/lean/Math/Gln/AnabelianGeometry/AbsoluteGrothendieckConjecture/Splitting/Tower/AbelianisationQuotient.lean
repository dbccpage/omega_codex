import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.FloorExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.L0 (form)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem tw_Phi_inj {W : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p W fun y => ab y i)
    (hon : ∀ a : Fin h → ℤ_[p], ∃ v ∈ W, ab v = a) : Function.Injective (ab_Phi hab) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => ?_
  obtain ⟨v, hv, e⟩ := hon (Pi.single i 1)
  have h1 : form c (ab v) = 0 := congrFun (congrArg Subtype.val hc) ⟨v, hv⟩
  rw [e] at h1
  simpa [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)] using h1

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_abelianisation_quotient_for_rational_forms (hG : GalHypS p H0 F ρ) {W : Subgroup F} (hW : IsOpen (W : Set F)) (Y : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W))
    (hY : Y ≤ Submodule.span ℂ_[p] {φ | φ ∈ Y ∧ ∃ l, IsHom p W l ∧ ∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)}) :
    ∃ (h : ℕ) (ab : F → Fin h → ℤ_[p]), (∀ i, IsHom p W fun y => ab y i) ∧ (∀ a, ∃ v ∈ W, ab v = a) ∧
      h = Module.finrank ℂ_[p] Y ∧ ∀ φ : ContinuousPadicComplexHoms p W, φ ∈ Y ↔ ∃ c, ∀ v : W, (φ : W → ℂ_[p]) v = form c (ab v) := by
  classical
  have : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p W) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG W hW
  let T : Set (ContinuousPadicComplexHoms p W) := {φ | φ ∈ Y ∧ ∃ l, IsHom p W l ∧ ∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)}
  have hYT : Y = Submodule.span ℂ_[p] T := le_antisymm hY (Submodule.span_le.2 fun φ hφ => hφ.1)
  obtain ⟨b, hbT, hbsp, hli⟩ := exists_linearIndependent ℂ_[p] T
  have hfin : b.Finite := hli.setFinite
  let _ : Fintype b := hfin.fintype
  choose l hl using fun x : b => (hbT x.2).2
  obtain ⟨n, gg, π, hπ, -, hs, hrep, -⟩ := ab_dual hG hW
  let L : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (b → ℤ_[p]) := Matrix.mulVecLin (fun j i => l j (gg i))
  have hLπ : ∀ v ∈ W, ∀ j, L (π v) j = l j v := fun v hv j => by
    rw [hrep _ (hl j).1 v hv]
    rfl
  let R := LinearMap.range L
  have : Module.IsTorsionFree ℤ_[p] R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective (fun _ _ => rfl)
  let bR := Module.finBasis ℤ_[p] R
  let h := Module.finrank ℤ_[p] R
  let f : Fin h → (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] :=
    fun i => (Finsupp.lapply i) ∘ₗ bR.repr.toLinearMap ∘ₗ L.rangeRestrict
  have hf : ∀ i, Continuous (f i) := fun i => by
    have e : ⇑(f i) = fun x => ∑ j, x j • f i (fun k => if j = k then 1 else 0) :=
      funext fun x => LinearMap.pi_apply_eq_sum_univ (f i) x
    rw [e]
    fun_prop
  have hπv : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y := fun x hx y hy =>
    funext fun i => (hπ i).2 x hx y hy
  have hπc : ContinuousOn π W := continuousOn_pi.2 fun i => (hπ i).1
  let ab : F → Fin h → ℤ_[p] := fun y i => f i (π y)
  have hab : ∀ i, IsHom p W fun y => ab y i := fun i =>
    ⟨(hf i).comp_continuousOn hπc, fun x hx y hy => by simp only [ab]; rw [hπv x hx y hy, map_add]⟩
  have hon : ∀ a, ∃ v ∈ W, ab v = a := fun a => by
    obtain ⟨x, hx⟩ := L.surjective_rangeRestrict (bR.repr.symm (Finsupp.equivFunOnFinite.symm a))
    obtain ⟨v, hv, hvx⟩ := hs x
    exact ⟨v, hv, funext fun i => by simp [ab, f, hvx, hx]⟩
  have hkey : ∀ v ∈ W, ∀ j, l j v = ∑ i, ab v i * (bR i : b → ℤ_[p]) j := fun v hv j => by
    have e1 : L (π v) = ((L.rangeRestrict (π v) : R) : b → ℤ_[p]) := rfl
    have e2 : ((L.rangeRestrict (π v) : R) : b → ℤ_[p]) = ∑ i, ab v i • ((bR i : R) : b → ℤ_[p]) := by
      conv_lhs => rw [← bR.sum_repr (L.rangeRestrict (π v))]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rfl
    rw [← hLπ v hv j, e1, e2, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  let Φ := ab_Phi hab
  have hΦ := tw_Phi_inj hab hon
  have hle : Y ≤ LinearMap.range Φ := by
    rw [hYT, ← hbsp, Submodule.span_le]
    intro x hx
    refine ⟨fun i => GaussFieldAbelConverse.zc p ((bR i : b → ℤ_[p]) ⟨x, hx⟩), Subtype.ext (funext fun v => ?_)⟩
    show form _ (ab v) = (x : W → ℂ_[p]) v
    rw [(hl ⟨x, hx⟩).2 v, hkey v v.2 ⟨x, hx⟩, map_sum]
    simp only [form, map_mul]
  have hr1 : Module.finrank ℂ_[p] (LinearMap.range Φ) = h := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_fin_fun]
  have hr2 : h ≤ Module.finrank ℂ_[p] Y := by
    have h1 : h ≤ Fintype.card b := by
      have := Submodule.finrank_le R
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have h2 : Module.finrank ℂ_[p] Y = Fintype.card b := by
      rw [hYT, ← hbsp, finrank_span_set_eq_card hli, Set.toFinset_card]
    omega
  have hEq : Y = LinearMap.range Φ :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hr1]; exact hr2)
  refine ⟨h, ab, hab, hon, ?_, fun φ => ?_⟩
  · have := Submodule.finrank_mono hle
    rw [hr1] at this
    omega
  · rw [hEq]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, fun v => rfl⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext (funext fun v => (hc v).symm)⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
