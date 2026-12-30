import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.KernelField

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F}
  {M : Type} [Field M] {Ω : Type} [Field Ω] [Algebra M Ω] {s : G1 →* RingAut Ω} {π : (Ω ≃ₐ[M] Ω) →* F}
  (hM : ∀ (σ : G1) (z : M), ∃ z' : M, s σ (algebraMap M Ω z) = algebraMap M Ω z')
  (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (hπ : Function.Surjective π)

def semidirectMap (s : G1 →* RingAut Ω) (e : F ⋊[ρ1] G1) (w : Ω) : Ω := kernelQuotientLift hπ e.left (s e.right w)

include hM hc in
theorem semidirectMap_mem_kernelFixedField (e : F ⋊[ρ1] G1) {w : Ω} (hw : w ∈ kernelFixedField π) : semidirectMap hπ s e w ∈ kernelFixedField π :=
  algEquiv_apply_mem_kernelFixedField π _ (section_apply_mem_kernelFixedField hM hc _ hw)

include hM hc in
theorem semidirectMap_mul (e e' : F ⋊[ρ1] G1) {w : Ω} (hw : w ∈ kernelFixedField π) :
    semidirectMap hπ s (e * e') w = semidirectMap hπ s e (semidirectMap hπ s e' w) := by
  have hw2 : s (e.right * e'.right) w ∈ kernelFixedField π := section_apply_mem_kernelFixedField hM hc _ hw
  have key : semidirectMap hπ s e (semidirectMap hπ s e' w) =
      (kernelQuotientLift hπ e.left * semilinearConj hM e.right (kernelQuotientLift hπ e'.left)) (s (e.right * e'.right) w) := by
    rw [AlgEquiv.mul_apply, semilinearConj_apply₂, section_mul_apply, section_inv_apply_apply]
    rfl
  rw [key]
  unfold semidirectMap
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  apply apply_eq_of_mem_kernelFixedField_of_map_eq π _ hw2
  rw [map_mul, semilinearConj_pi hM hc]
  simp only [kernelQuotientLift_pi]

theorem semidirectMap_one {w : Ω} (hw : w ∈ kernelFixedField π) : semidirectMap (ρ1 := ρ1) hπ s 1 w = w := by
  unfold semidirectMap
  rw [SemidirectProduct.one_left, SemidirectProduct.one_right, semilinear_action_one_apply]
  exact (apply_eq_of_mem_kernelFixedField_of_map_eq π (by rw [kernelQuotientLift_pi, map_one]) hw).trans (AlgEquiv.one_apply w)

def semidirectFixedFieldHom (e : F ⋊[ρ1] G1) : kernelFixedField π →+* kernelFixedField π where
  toFun z := ⟨semidirectMap hπ s e z, semidirectMap_mem_kernelFixedField hM hc hπ e z.2⟩
  map_one' := Subtype.ext (by simp [semidirectMap])
  map_mul' x y := Subtype.ext (by simp [semidirectMap])
  map_zero' := Subtype.ext (by simp [semidirectMap])
  map_add' x y := Subtype.ext (by simp [semidirectMap])

theorem semidirectFixedFieldHom_val (e : F ⋊[ρ1] G1) (z : kernelFixedField π) : (semidirectFixedFieldHom hM hc hπ e z : Ω) = semidirectMap hπ s e z := rfl

theorem semidirectFixedFieldHom_mul (e e' : F ⋊[ρ1] G1) : semidirectFixedFieldHom hM hc hπ (e * e') = (semidirectFixedFieldHom hM hc hπ e).comp (semidirectFixedFieldHom hM hc hπ e') :=
  RingHom.ext fun z => Subtype.ext (semidirectMap_mul hM hc hπ e e' z.2)

theorem semidirectFixedFieldHom_one : semidirectFixedFieldHom (p := p) hM hc hπ (1 : F ⋊[ρ1] G1) = RingHom.id _ :=
  RingHom.ext fun z => Subtype.ext (semidirectMap_one hπ z.2)

def semidirectFixedFieldAut (e : F ⋊[ρ1] G1) : RingAut (kernelFixedField π) :=
  RingEquiv.ofRingHom (semidirectFixedFieldHom hM hc hπ e) (semidirectFixedFieldHom hM hc hπ e⁻¹)
    (by rw [← semidirectFixedFieldHom_mul, mul_inv_cancel, semidirectFixedFieldHom_one]) (by rw [← semidirectFixedFieldHom_mul, inv_mul_cancel, semidirectFixedFieldHom_one])

def semidirectFixedFieldAction : (F ⋊[ρ1] G1) →* RingAut (kernelFixedField π) where
  toFun := semidirectFixedFieldAut hM hc hπ
  map_one' := by
    refine RingEquiv.ext fun z => ?_
    show semidirectFixedFieldHom hM hc hπ 1 z = z
    rw [semidirectFixedFieldHom_one]; rfl
  map_mul' e e' := by
    refine RingEquiv.ext fun z => ?_
    show semidirectFixedFieldHom hM hc hπ (e * e') z = semidirectFixedFieldHom hM hc hπ e (semidirectFixedFieldHom hM hc hπ e' z)
    rw [semidirectFixedFieldHom_mul]; rfl

theorem semidirectFixedFieldAction_val (e : F ⋊[ρ1] G1) (z : kernelFixedField π) :
    (semidirectFixedFieldAction hM hc hπ e z : Ω) = kernelQuotientLift hπ e.left (s e.right z) := rfl

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
