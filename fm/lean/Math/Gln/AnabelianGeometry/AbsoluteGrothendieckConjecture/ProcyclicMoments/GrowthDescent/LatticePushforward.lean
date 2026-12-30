import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {ι : Type}

def pullbackExtendZero (W : Subgroup F) (hW : IsOpen (W : Set F)) (J : F → Lat p ι) (hJ : ContinuousOn J W)
    (g : LocallyConstant (Lat p ι) ℂ_[p]) : LocallyConstant F ℂ_[p] where
  toFun := fun x => by classical exact if x ∈ W then g (J x) else 0
  isLocallyConstant := by
    classical
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    have hWc : IsClosed (W : Set F) := W.isClosed_of_isOpen hW
    have exists_place_above₆ : ∀ y', IsOpen ((W : Set F) ∩ J ⁻¹' (g ⁻¹' {y'})) := fun y' =>
      hJ.isOpen_inter_preimage hW (g.isLocallyConstant.isOpen_fiber y')
    by_cases hy : y = 0
    · have : (fun x => if x ∈ W then g (J x) else 0) ⁻¹' {y} =
          (W : Set F)ᶜ ∪ ((W : Set F) ∩ J ⁻¹' (g ⁻¹' {y})) := by
        ext x
        by_cases hx : x ∈ W <;> simp [hx, hy]
      rw [this]
      exact hWc.isOpen_compl.union (exists_place_above₆ y)
    · have : (fun x => if x ∈ W then g (J x) else 0) ⁻¹' {y} =
          ((W : Set F) ∩ J ⁻¹' (g ⁻¹' {y})) := by
        ext x
        by_cases hx : x ∈ W
        · simp [hx]
        · simp [hx, Ne.symm hy]
      rw [this]
      exact exists_place_above₆ y

theorem pullbackExtendZero_apply (W : Subgroup F) (hW : IsOpen (W : Set F)) (J : F → Lat p ι)
    (hJ : ContinuousOn J W) (g : LocallyConstant (Lat p ι) ℂ_[p]) (x : F) [Decidable (x ∈ W)] :
    pullbackExtendZero p W hW J hJ g x = if x ∈ W then g (J x) else 0 := by
  simp only [pullbackExtendZero, LocallyConstant.coe_mk]
  congr 1

def latticePushforward (Q : Dist p F) (W : Subgroup F) (hW : IsOpen (W : Set F)) (J : F → Lat p ι)
    (hJ : ContinuousOn J W) : Dist p (Lat p ι) where
  toFun := fun g => (W.index : ℂ_[p]) * Q (pullbackExtendZero p W hW J hJ g)
  map_add' := by
    classical
    intro g g'
    have : pullbackExtendZero p W hW J hJ (g + g') = pullbackExtendZero p W hW J hJ g + pullbackExtendZero p W hW J hJ g' := by
      ext x
      simp only [pullbackExtendZero_apply, LocallyConstant.coe_add, Pi.add_apply]
      split_ifs <;> simp
    rw [this, map_add, mul_add]
  map_smul' := by
    classical
    intro a g
    have : pullbackExtendZero p W hW J hJ (a • g) = a • pullbackExtendZero p W hW J hJ g := by
      ext x
      simp only [pullbackExtendZero_apply, LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [this, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

theorem latticePushforward_apply (Q : Dist p F) (W : Subgroup F) (hW : IsOpen (W : Set F)) (J : F → Lat p ι)
    (hJ : ContinuousOn J W) (g : LocallyConstant (Lat p ι) ℂ_[p]) :
    latticePushforward p Q W hW J hJ g = (W.index : ℂ_[p]) * Q (pullbackExtendZero p W hW J hJ g) := rfl

theorem pushD_hasPadicIntFourier (Q : Dist p F) (W : Subgroup F) (hW : IsOpen (W : Set F)) (J : F → Lat p ι)
    (hJ : ContinuousOn J W) (hhom : ∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y)
    (hI : HasIntegralCharacterTransform p Q W) : HasPadicIntFourier p (latticePushforward p Q W hW J hJ) := by
  classical
  intro ψ hψ0 hψ
  have hJ1 : J 1 = 0 := by
    have := hhom 1 W.one_mem 1 W.one_mem
    simpa using this
  rw [latticePushforward_apply]
  apply hI
  refine ⟨fun x hx => ?_, ?_, fun x hx y hy => ?_⟩
  · rw [pullbackExtendZero_apply, if_neg hx]
  · rw [pullbackExtendZero_apply, if_pos W.one_mem, hJ1, hψ0]
  · rw [pullbackExtendZero_apply, pullbackExtendZero_apply, pullbackExtendZero_apply, if_pos (W.mul_mem hx hy), if_pos hx, if_pos hy,
      hhom x hx y hy, hψ]

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
