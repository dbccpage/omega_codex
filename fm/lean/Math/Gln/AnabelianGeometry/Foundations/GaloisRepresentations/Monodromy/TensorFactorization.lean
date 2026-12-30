import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Moments
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
section
variable {E a b c : Type} [Field E] [Fintype b]
theorem linearMap_apply_eq_zero_of_span_eq_top {V : Type} [AddCommGroup V] [Module E V] {S : Set (Matrix b b E)} (hS : Submodule.span E S = ⊤) (f : Matrix b b E →ₗ[E] V) (h : ∀ M ∈ S, f M = 0) (M) : f M = 0 :=
  (Submodule.span_le (p := LinearMap.ker f)).2 h (hS ▸ trivial)
theorem eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero {S : Set (Matrix b b E)} (hS : Submodule.span E S = ⊤) {A : Matrix a b E} {B : Matrix b c E} (h : ∀ M ∈ S, A * M * B = 0) : A = 0 ∨ B = 0 := by
  by_contra n
  simp only [not_or, ← Matrix.ext_iff, not_forall] at n
  obtain ⟨⟨i, j, p⟩, k, l, q⟩ := n
  have := linearMap_apply_eq_zero_of_span_eq_top hS ⟨⟨fun M => A * M * B, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩ h (single j k 1)
  have := congrFun (congrFun this i) l
  simp [mul_apply, single, ite_and] at this
  tauto
theorem exists_left_inverse_of_mulVec_injective [Fintype a] [DecidableEq b] {P : Matrix a b E} (h : ∀ v, P *ᵥ v = 0 → v = 0) : ∃ P' : Matrix b a E, P' * P = 1 := by
  obtain ⟨g, hg⟩ := (toLin' P).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by simp [toLin'_mul, hg])⟩
end
theorem fac_holds : Fac := by
  rintro E G _ _ _ _ N hN d e ρ σ hρ hσ ⟨u, u0, hu⟩
  let U : Submodule E (Matrix (Fin d) (Fin e) E) := ⟨⟨⟨{u | ∀ x ∈ N, ρ x * u = u * σ x}, fun a b x hx => by
    rw [Matrix.mul_add, Matrix.add_mul, a x hx, b x hx]⟩, by simp⟩, fun r _ a x hx => by simp [a x hx]⟩
  let T : G →* Module.End E U :=
    { toFun g := ⟨⟨fun v => ⟨ρ g * v.1 * σ g⁻¹, fun x hx => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, Matrix.mul_assoc _ _ (σ x), ← map_mul, show x * g = g * (g⁻¹ * x * g) by group,
          map_mul ρ g, Matrix.mul_assoc (ρ g), v.2 _ (hN.conj_mem' x hx g), ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (σ g⁻¹), ← map_mul, mul_inv_cancel_right]⟩,
        fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])⟩, fun _ _ => Subtype.ext (by simp)⟩
      map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
      map_mul' a b := LinearMap.ext fun v => Subtype.ext (by simp [Matrix.mul_assoc]) }
  have hT : ∀ g v, ρ g * v.1 = (T g v).1 * σ g := fun g v => by
    show _ = ρ g * v.1 * σ g⁻¹ * σ g
    rw [Matrix.mul_assoc, ← map_mul]; simp
  let b := Module.finBasis E U
  let P : Matrix (Fin d) (Fin e × Fin _) E := of fun i j => (b j.2).1 i j.1
  obtain ⟨P', hP⟩ := exists_left_inverse_of_mulVec_injective (P := P) fun v hv => by
    have := linearMap_apply_eq_zero_of_span_eq_top hσ (V := Fin d → E) ⟨⟨fun M => ∑ k, ((b k).1 * M) *ᵥ fun j => v (j, k), fun _ _ => by
      simp [Matrix.mul_add, add_mulVec, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.smul_sum, smul_mulVec]⟩ (by
        rintro _ ⟨x, hx, rfl⟩
        show ∑ k, ((b k).1 * σ x) *ᵥ (fun j => v (j, k)) = _
        simp only [← (b _).2 x hx, ← mulVec_mulVec, ← mulVec_sum]
        refine (congrArg (ρ x *ᵥ ·) ?_).trans (mulVec_zero _)
        rw [← hv]; ext i
        simp [mulVec, dotProduct, P, Fintype.sum_prod_type_right])
    ext ⟨j, k⟩
    refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => v (j, k)) ?_ k
    ext i l
    have := congrFun (this (single l j 1)) i
    simpa [mulVec, dotProduct, mul_apply, single, ite_and, Matrix.sum_apply, mul_comm] using this
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp T, P, P', fun x hx => ?_, ?_, hP, fun g => ?_⟩
  · have : T x = 1 := LinearMap.ext fun v => Subtype.ext (by
      show ρ x * v.1 * σ x⁻¹ = v.1
      rw [v.2 x hx, Matrix.mul_assoc, ← map_mul]; simp)
    rw [MonoidHom.comp_apply, this, map_one]
  · have h1 : (P * P' - 1) * P = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, hP]; simp
    have h2 : ∀ v : U, (P * P' - 1) * v.1 = 0 := fun v => by
      have : ∀ k, (P * P' - 1) * (b k).1 = 0 := fun k => by ext i j; exact congrFun (congrFun h1 i) (j, k)
      rw [← b.sum_repr v]; simp [-Module.Basis.sum_repr, Matrix.mul_sum, this]
    refine sub_eq_zero.1 ((eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hρ ?_).resolve_right u0)
    rintro _ ⟨g, rfl⟩
    rw [Matrix.mul_assoc, hT g ⟨u, hu⟩, ← Matrix.mul_assoc, h2, Matrix.zero_mul]
  · ext i ⟨j, k⟩
    refine (congrFun (congrFun (hT g (b k)) i) j).trans ?_
    rw [← b.sum_repr (T g (b k))]
    simp [-Module.Basis.sum_repr, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, P, Finset.sum_mul, LinearMap.toMatrixAlgEquiv_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
