import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.InducedClassFunctions

open MulAction LinearMap
open scoped Classical IsMulCommutative

noncomputable section
namespace GeneralLinearForms.Deligne.BrauerDimensionZero
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) {A : Subgroup Γ}

theorem trace_restrict {e f : Module.End ℂ V} (he : e * e = e) (h : ∀ x ∈ range e, f x ∈ range e) : trace ℂ _ (f.restrict h) = trace ℂ V (f * e) := by
  rw [show f * e = (range e).subtype ∘ₗ f.restrict h ∘ₗ e.rangeRestrict from rfl, trace_comp_comm']
  congr 1
  ext ⟨_, x, rfl⟩
  exact congrArg f (LinearMap.congr_fun he x).symm

@[ext] structure Dual (A : Subgroup Γ) where
  hom : A →* Circle
instance [A.Normal] : MulAction Γ (Dual A) where
  smul g ξ := ⟨ξ.hom.comp (MulAut.conjNormal g⁻¹).toMonoidHom⟩
  one_smul ξ := Dual.ext (MonoidHom.ext fun a => congrArg ξ.hom (by simp))
  mul_smul g h ξ := Dual.ext (MonoidHom.ext fun a => congrArg ξ.hom (by simp))
theorem smul_self [A.Normal] (a : A) (ξ : Dual A) : a.1 • ξ = ξ :=
  Dual.ext (MonoidHom.ext fun b => show ξ.hom (a⁻¹ * b * a⁻¹⁻¹) = _ by simp)

variable [Fintype Γ]
def dualEquiv [IsMulCommutative A] : Dual A ≃ AddChar (Additive A) ℂ :=
  (show Dual A ≃ (A →* Circle) from ⟨Dual.hom, .mk, fun _ => rfl, fun _ => rfl⟩).trans ((AddChar.toMonoidHomEquiv (A := Additive A)).symm.trans AddChar.circleEquivComplex.toEquiv)
instance [IsMulCommutative A] : Fintype (Dual A) := .ofEquiv _ dualEquiv.symm
theorem sum_dual [IsMulCommutative A] (a : A) : ∑ ξ : Dual A, (ξ.hom a : ℂ) = if a = 1 then (Fintype.card A : ℂ) else 0 :=
  (dualEquiv.sum_comp fun ψ => ψ (.ofMul a)).trans (by simp [AddChar.sum_apply_eq_ite])

def proj (ξ : Dual A) : Module.End ℂ V := (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (ξ.hom a⁻¹ : ℂ) • ρ a
omit [FiniteDimensional ℂ V] in
theorem sum_proj [IsMulCommutative A] : ∑ ξ : Dual A, proj ρ ξ = 1 := by
  simp only [proj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, sum_dual, -map_inv, smul_smul]
omit [FiniteDimensional ℂ V] in
theorem mul_proj (a : A) (ξ : Dual A) : ρ a * proj ρ ξ = (ξ.hom a : ℂ) • proj ρ ξ := by
  rw [proj, mul_smul_comm, smul_comm (ξ.hom a : ℂ), Finset.mul_sum, Finset.smul_sum (r := (ξ.hom a : ℂ))]
  exact congrArg _ (Fintype.sum_equiv (.mulLeft a) _ _ fun b => by simp [smul_smul, mul_comm (ξ.hom a : ℂ)])
omit [FiniteDimensional ℂ V] in
theorem proj_proj (ξ : Dual A) : proj ρ ξ * proj ρ ξ = proj ρ ξ := by
  nth_rw 1 [proj]
  simp [Finset.sum_mul, mul_proj, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]

variable [A.Normal]
omit [FiniteDimensional ℂ V] in
theorem proj_smul (g : Γ) (ξ : Dual A) : ρ g * proj ρ ξ = proj ρ (g • ξ) * ρ g := by
  rw [proj, proj, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← (MulAut.conjNormal g⁻¹).toEquiv.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, map_inv, map_inv (g • ξ).hom]
  exact congrArg (_ • ρ ·) (by simp [mul_assoc])
def weight (ξ : Dual A) : Representation ℂ (stabilizer Γ ξ) (range (proj ρ ξ)) :=
  Representation.subrepresentation (ρ.comp (stabilizer Γ ξ).subtype) _ fun g => by
    rintro _ ⟨x, rfl⟩
    exact ⟨ρ g x, (LinearMap.congr_fun ((proj_smul ρ g ξ).trans (by rw [g.2])) x).symm⟩
omit [FiniteDimensional ℂ V] in
theorem weight_apply (ξ : Dual A) (g : stabilizer Γ ξ) (h : g.1 ∈ A) : weight ρ ξ g = (ξ.hom ⟨g, h⟩ : ℂ) • 1 := by
  ext ⟨_, x, rfl⟩
  exact LinearMap.congr_fun (mul_proj ρ ⟨g, h⟩ ξ) x

theorem character_mem [IsMulCommutative A] {S : AddSubgroup (Γ → ℂ)} (h : ∀ ξ : Dual A, Automorphic.ind (weight ρ ξ).character ∈ S) : ρ.character ∈ S := by
  convert InducedClassFunctions.fixed_mem (S := S) (φ := fun (ξ : Dual A) g => trace ℂ V (ρ g * proj ρ ξ)) (fun g ξ u _ => ?_) fun ξ => ?_ using 2 with g
  · rw [Finset.sum_filter_of_ne fun ξ _ n => Dual.ext (MonoidHom.ext fun a => Circle.ext (mul_right_cancel₀ n ?_)), ← map_sum, ← Finset.mul_sum, sum_proj, mul_one]
    · rfl
    · rw [← smul_eq_mul, ← smul_eq_mul (ξ.hom a : ℂ), ← map_smul, ← map_smul, ← mul_smul_comm (ξ.hom a : ℂ), ← mul_proj, proj_smul ρ a, smul_self, ← mul_assoc, trace_mul_comm _ _ (ρ a),
        proj_smul, ← mul_assoc, mul_proj, smul_mul_assoc]
  · rw [mul_assoc g, map_mul ρ, mul_assoc, trace_mul_comm, mul_assoc, ← proj_smul, ← mul_assoc, ← map_mul ρ, inv_mul_cancel_right]
  · convert h ξ using 3 with g
    exact (trace_restrict (proj_proj ρ ξ) fun x m => (weight ρ ξ g ⟨x, m⟩).2).symm

end GeneralLinearForms.Deligne.BrauerDimensionZero
