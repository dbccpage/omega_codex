import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
open Matrix
namespace ProPGrothendieck.GrothendieckReductions.S
variable {k A : Type} [Field k] [Ring A] [Algebra k A] (α β : A →ₐ[k] M2 k) {y z : A} (hy : α y = !![0, 1; 0, 0]) (hz : α z = !![0, 0; 1, 0])
include hy hz
theorem kernelCondition [CharZero k] (θ : A → M2 k) (h0 : ∀ x, α x = 0 → θ x = -β x) (hm : ∀ x x', θ (x * x') = θ x' * θ x) {x x' : A} (e : α x = α x') : β x = β x' := by
  have a : ∀ b, α b = 0 → ∀ c, β b * β c = θ c * β b := fun b o c => neg_injective (by rw [← map_mul, ← h0 _ (by rw [map_mul, o, zero_mul]), hm, h0 b o, mul_neg])
  have c : ∀ b, α b = 0 → β b * β ((y * z - z * y) * (y * z - z * y)) = 0 := fun b o => by
    have : β b * β (y * z - z * y) = 0 := by rw [map_sub, mul_sub, a b o, hm, map_mul, ← mul_assoc, a b o, mul_assoc (θ z) (β b), a b o, mul_assoc, sub_self]
    rw [map_mul, ← mul_assoc, this, zero_mul]
  have d : α ((y * z - z * y) * (y * z - z * y) - 1) = 0 := by
    simp only [map_sub, map_mul, map_one, hy, hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  generalize (y * z - z * y) * (y * z - z * y) = h at c d
  have f := a _ d (h - 1)
  rw [h0 _ d, neg_mul, eq_neg_iff_add_eq_zero, ← two_smul k, smul_eq_zero_iff_right two_ne_zero] at f
  nth_rw 2 [map_sub] at f
  rw [mul_sub, c _ d, map_one, mul_one, zero_sub, neg_eq_zero, map_sub, map_one, sub_eq_zero] at f
  have := c (x - x') (by rw [map_sub, e, sub_self])
  rwa [f, mul_one, map_sub, sub_eq_zero] at this
theorem exists_intertwiner_ne_zero (h : ∀ {x x'}, α x = α x' → β x = β x') : ∃ Y : M2 k, Y ≠ 0 ∧ ∀ x, Y * α x = β x * Y := by
  obtain ⟨v, hv⟩ : ∃ v, β (y * z) *ᵥ v ≠ 0 := by
    by_contra! o
    have e : β (y * z) = 0 := ext_iff_mulVec.2 fun v => by rw [o, zero_mulVec]
    have := h (x := 1) (x' := y * z + z * (y * z) * y) (by
      simp only [map_add, map_mul, map_one, hy, hz]
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    rw [map_add, map_mul β _ y, map_mul β z, e, map_one] at this
    simp at this
  obtain ⟨Y, hY⟩ : ∃ Y : M2 k, ∀ w, Y *ᵥ w = β (w 0 • (y * z) + w 1 • z) *ᵥ v := ⟨of fun i => ![(β (y * z) *ᵥ v) i, (β z *ᵥ v) i], fun w => by
    rw [map_add, map_smul, map_smul, add_mulVec, smul_mulVec, smul_mulVec]
    generalize β (y * z) *ᵥ v = a
    generalize β z *ᵥ v = b
    ext i
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]⟩
  refine ⟨Y, fun e => hv (by simpa [e] using (hY ![1, 0]).symm), fun x => ext_iff_mulVec.2 fun w => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hY, hY, mulVec_mulVec, ← map_mul]
  refine congrArg (· *ᵥ v) (h ?_)
  simp only [map_add, map_mul, map_smul, hy, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulVec, dotProduct, mul_apply, Fin.sum_univ_two]
omit hy hz in
theorem firstReduction_of_hypothesis (ni : NI) : BR := by
  intro G k _ _ _ _ ρ r n c
  have ir := (ni G k ρ _).1 n
  let α := MonoidAlgebra.lift k _ G ρ
  let β := MonoidAlgebra.lift k _ G r
  have ha : ∀ g, α (MonoidAlgebra.of k G g) = ρ g := MonoidAlgebra.lift_of ρ
  have hb : ∀ g, β (MonoidAlgebra.of k G g) = r g := MonoidAlgebra.lift_of r
  clear_value α β
  have sj : Function.Surjective α := fun a => by
    have := IR.span_eq_top_of_irreducible_monoid (K := k) (S := Set.range fun g => toLin' (ρ g)) ⟨1, by simp [Module.End.one_eq_id]⟩ (by
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact ⟨g * h, by simp only [map_mul, toLin'_mul]; rfl⟩) fun W o => ir W fun g _ x m => o _ ⟨g, rfl⟩ x m
    obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (toLin'.toLinearMap ∘ₗ α.toLinearMap))).2 (by
      rintro _ ⟨g, rfl⟩
      exact ⟨_, congrArg toLin' (ha g)⟩) (this.ge (Submodule.mem_top (x := toLin' a)))
    exact ⟨x, toLin'.injective e⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : MonoidAlgebra k G →ₗ[k] M2 k, ∀ x, θ x = (α x).trace • 1 - β x :=
    ⟨LinearMap.toSpanSingleton k _ 1 ∘ₗ traceLinearMap _ k k ∘ₗ α.toLinearMap - β.toLinearMap, fun _ => rfl⟩
  have g1 : ∀ g, θ (MonoidAlgebra.of k G g) = (ρ g).det • r g⁻¹ := fun g => by
    have := congrArg (· * r g⁻¹) (c g)
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, mul_one, map_one, one_mul, zero_mul] at this
    rw [hθ, ha, hb, ← neg_sub]
    exact neg_eq_of_add_eq_zero_right this
  obtain ⟨y, hy⟩ := sj !![0, 1; 0, 0]
  obtain ⟨z, hz⟩ := sj !![0, 0; 1, 0]
  obtain ⟨Y, y0, hY⟩ := exists_intertwiner_ne_zero α β hy hz (kernelCondition α β hy hz θ (fun x o => by simp [hθ, o]) fun x x' => x.induction_on (motive := fun x => θ (x * x') = θ x' * θ x)
    (fun g => x'.induction_on (motive := fun x' => θ (MonoidAlgebra.of k G g * x') = θ x' * θ (MonoidAlgebra.of k G g)) (fun h => by rw [← map_mul, g1, g1, g1, _root_.mul_inv_rev, map_mul, map_mul, det_mul, smul_mul_smul_comm, mul_comm (ρ g).det])
      (fun a b u v => by rw [mul_add, map_add, map_add, add_mul, u, v]) fun t a u => by rw [mul_smul_comm, map_smul, map_smul, u, smul_mul_assoc])
    (fun a b u v => by rw [add_mul, map_add, map_add, mul_add, u, v]) fun t a u => by rw [smul_mul_assoc, map_smul, map_smul, u, mul_smul_comm])
  replace hY : ∀ g, Y * ρ g = r g * Y := fun g => ha g ▸ hb g ▸ hY _
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 ((ir (LinearMap.ker (toLin' Y)) fun g _ x (m : Y *ᵥ x = 0) => by
    show Y *ᵥ _ = 0
    rw [mulVec_mulVec, hY, ← mulVec_mulVec, m, mulVec_zero]).resolve_right fun e => y0 (toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 e))) : Function.Injective Y.mulVec)
  exact ⟨u⁻¹.1, u⁻¹.isUnit, fun g => by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← hY, Units.inv_mul_cancel_left]⟩
end ProPGrothendieck.GrothendieckReductions.S
