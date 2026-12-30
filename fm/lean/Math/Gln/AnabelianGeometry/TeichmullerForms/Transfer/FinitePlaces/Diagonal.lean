import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.TraceDerivation
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Different
open scoped IntermediateField.algebraAdjoinAdjoin

variable {W : Type} [Field W] [Algebra Qbar W] {d n : ℕ} {x : Fin d → W} {a b δ Δ : W}

theorem regular_iff_points : b ∈ regular x ↔ ∀ z : Point W, (∀ i, x i ∈ z.ring) → b ∈ z.ring :=
  (Point.isIntegral_iff (Set.finite_range x)).trans (by simp [Set.range_subset_iff])

theorem regular_le {z : Point W} (hx : ∀ i, x i ∈ z.ring) : regular x ≤ z.subalgebra :=
  fun _ hb => regular_iff_points.1 hb z hx

theorem adjoin_le_regular : Algebra.adjoin Qbar (Set.range x) ≤ regular x :=
  fun b hb => isIntegral_algebraMap (x := (⟨b, hb⟩ : Algebra.adjoin Qbar (Set.range x)))

theorem x_mem_regular (i : Fin d) : x i ∈ regular x := adjoin_le_regular (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem mem_adjoin_iff : b ∈ Algebra.adjoin Qbar (Set.range x) ↔
    ∃ Q : MvPolynomial (Fin d) Qbar, MvPolynomial.aeval x Q = b := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

theorem map_mem_regular (Ω : Type) [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω]
    (hb : b ∈ regular x) : algebraMap W Ω b ∈ regular (algebraMap W Ω ∘ x) :=
  regular_iff_points.2 fun z hz => regular_iff_points.1 hb (z.comap (IsScalarTower.toAlgHom Qbar W Ω)) hz

theorem trace_def : trace x b = Algebra.trace (IntermediateField.adjoin Qbar (Set.range x)) W b := rfl

theorem trace_mem : trace x b ∈ IntermediateField.adjoin Qbar (Set.range x) := SetLike.coe_mem _

theorem trace_mul (ha : a ∈ IntermediateField.adjoin Qbar (Set.range x)) :
    trace x (a * b) = a * trace x b :=
  congrArg Subtype.val ((Algebra.trace (IntermediateField.adjoin Qbar (Set.range x)) W).map_smul ⟨a, ha⟩ b)

theorem trace_polynomial_mul (ha : a ∈ Algebra.adjoin Qbar (Set.range x)) :
    trace x (a * b) = a * trace x b := trace_mul (IntermediateField.algebra_adjoin_le_adjoin _ _ ha)

theorem traceDual_iff :
    δ ∈ traceDual x ↔ ∀ b ∈ regular x, trace x (b * δ) ∈ Algebra.adjoin Qbar (Set.range x) := by
  simp [traceDual]

structure IsDiagonal (x : Fin d → W) (Δ : W) (f g : Fin n → W) : Prop where
  left : ∀ k, f k ∈ regular x
  right : ∀ k, g k ∈ regular x
  eq : ∀ δ, Δ * δ = ∑ k, f k * trace x (g k * δ)

theorem exists_isDiagonal (h : InDifferent x Δ) : ∃ (n : ℕ) (f g : Fin n → W), IsDiagonal x Δ f g :=
  let ⟨n, f, g, h, h'⟩ := h
  ⟨n, f, g, fun k => (h k).1, fun k => (h k).2, h'⟩

theorem IsDiagonal.mul_mem {f g : Fin n → W} (h : IsDiagonal x Δ f g) (hδ : δ ∈ traceDual x) :
    Δ * δ ∈ regular x :=
  h.eq δ ▸ sum_mem fun k _ =>
    (regular x).mul_mem (h.left k) (adjoin_le_regular (traceDual_iff.1 hδ _ (h.right k)))

theorem IsDiagonal.value_trace {f g a : Fin n → W} (h : IsDiagonal x Δ f g) {z : Point W}
    (hx : ∀ i, x i ∈ z.ring) (hz : z Δ ≠ 0) (ha : ∀ k, a k ∈ Algebra.adjoin Qbar (Set.range x))
    (hza : ∀ k, z (a k) = z (f k) / z Δ) (hδ : δ ∈ traceDual x) :
    z (trace x ((∑ k, a k * g k) * δ)) = z δ := by
  have h1 (k) : trace x (g k * δ) ∈ z.ring :=
    regular_le hx (adjoin_le_regular (traceDual_iff.1 hδ _ (h.right k)))
  have h2 (k) : a k ∈ z.ring := regular_le hx (adjoin_le_regular (ha k))
  have h3 (k) : f k ∈ z.ring := regular_le hx (h.left k)
  have h4 := z.value_div (regular_le hx (h.mul_mem hδ)) hz
  rw [mul_div_cancel_left₀ _ (z.ne_zero_of_value_ne_zero hz)] at h4
  simp only [Finset.sum_mul, map_sum, mul_assoc, trace_polynomial_mul (ha _)]
  rw [h4, h.eq, z.value_sum _ fun k _ => z.ring.mul_mem _ _ (h2 k) (h1 k),
    z.value_sum _ fun k _ => z.ring.mul_mem _ _ (h3 k) (h1 k), Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [z.value_mul (h2 k) (h1 k), z.value_mul (h3 k) (h1 k), hza]
  ring

variable (C : Coordinates W d)

theorem factorial_adjoin : UniqueFactorizationMonoid (Algebra.adjoin Qbar (Set.range C.x)) :=
  (algebraicIndependent C).aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance

variable [Algebra.EssFiniteType Qbar W]

theorem isSeparable_adjoin : Algebra.IsSeparable (IntermediateField.adjoin Qbar (Set.range C.x)) W := by
  have := finiteDimensional C
  have : CharZero W := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  infer_instance

theorem trace_mem_adjoin (hb : b ∈ regular C.x) : trace C.x b ∈ Algebra.adjoin Qbar (Set.range C.x) := by
  have := finiteDimensional C
  have := factorial_adjoin C
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace
    (R := Algebra.adjoin Qbar (Set.range C.x)) (L := IntermediateField.adjoin Qbar (Set.range C.x)) hb)
  rw [trace_def, ← ha]
  exact a.2

theorem regular_mem_traceDual (hb : b ∈ regular C.x) : b ∈ traceDual C.x :=
  traceDual_iff.2 fun _ h => trace_mem_adjoin C (mul_mem h hb)

theorem deriv_mem_traceDual (hb : b ∈ regular C.x) (i : Fin d) : C.D i b ∈ traceDual C.x := by
  have := finiteDimensional C
  have := factorial_adjoin C
  have := isSeparable_adjoin C
  have hD : ∀ a ∈ Algebra.adjoin Qbar (Set.range C.x), C.D i a ∈ Algebra.adjoin Qbar (Set.range C.x) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; rw [C.D_x]; split_ifs <;> simp
    | algebraMap => simp
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul _ _ h₁ h₂ h h' => rw [Derivation.leibniz]; exact add_mem (mul_mem h₁ h') (mul_mem h₂ h)
  refine traceDual_iff.2 fun g hg => ?_
  obtain ⟨a, ha⟩ := exists_eq_trace_mul_derivation (A := Algebra.adjoin Qbar (Set.range C.x))
    (K := IntermediateField.adjoin Qbar (Set.range C.x)) (C.D i) (fun a => ⟨⟨_, hD _ a.2⟩, rfl⟩) hb hg
  rw [trace_def, ← ha]
  exact a.2

theorem eq_of_trace_mul (h : ∀ δ, trace C.x (a * δ) = trace C.x (b * δ)) : a = b := by
  have := finiteDimensional C
  have := isSeparable_adjoin C
  refine sub_eq_zero.1 ((traceForm_nondegenerate (IntermediateField.adjoin Qbar (Set.range C.x)) W).1 _
    fun δ => ?_)
  rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero]
  exact Subtype.ext (h δ)

theorem exists_ne_zero : ∃ Δ ∈ Algebra.adjoin Qbar (Set.range C.x), Δ ≠ 0 ∧ InDifferent C.x Δ := by
  classical
  have := finiteDimensional C
  have := isSeparable_adjoin C
  let e := Module.finBasis (IntermediateField.adjoin Qbar (Set.range C.x)) W
  obtain ⟨a, ha, h⟩ := exists_integral_multiples (Algebra.adjoin Qbar (Set.range C.x))
    (IntermediateField.adjoin Qbar (Set.range C.x)) (Finset.univ.image e ∪ Finset.univ.image e.traceDual)
  refine ⟨a * a, mul_mem a.2 a.2, by simpa using ha, _, fun k => a * e.traceDual k, fun k => a * e k,
    fun k => ⟨h _ (by simp), h _ (by simp)⟩, fun δ => ?_⟩
  conv_lhs => rw [← e.traceDual.sum_repr δ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc _ (e k), trace_polynomial_mul a.2, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply,
    trace_def, mul_comm δ, IntermediateField.smul_def, smul_eq_mul]
  ring

namespace IsDiagonal
variable {C} {f g : Fin n → W} (h : IsDiagonal C.x Δ f g)
include h

theorem mem : Δ ∈ regular C.x := by simpa using h.mul_mem (regular_mem_traceDual C (one_mem _))

theorem symm : IsDiagonal C.x Δ g f := by
  refine ⟨h.right, h.left, fun δ => eq_of_trace_mul C fun ε => ?_⟩
  rw [mul_right_comm, h.eq]
  simp only [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (f k), mul_comm (g k) (trace _ _), mul_assoc, mul_assoc, trace_mul trace_mem,
    trace_mul trace_mem, mul_comm]

theorem sum_eq : ∑ k, f k * g k = Δ := by
  have := finiteDimensional C
  refine eq_of_trace_mul C fun b => congrArg Subtype.val ?_
  let K := IntermediateField.adjoin Qbar (Set.range C.x)
  have h1 : Algebra.lmul K W (Δ * b) = ∑ k, (Algebra.traceForm K W (g k * b)).smulRight (f k) := by
    ext δ
    rw [LinearMap.sum_apply]
    change Δ * b * δ = ∑ k, trace C.x (g k * b * δ) * f k
    rw [mul_assoc, h.eq]
    simp only [mul_assoc, mul_comm (f _)]
  change Algebra.trace K W _ = Algebra.trace K W _
  rw [Algebra.trace_apply K (Δ * b), h1, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.trace_smulRight, Algebra.traceForm_apply, mul_rotate]

theorem mul_sub {R : Type} [CommRing R] (φ ψ : regular C.x →+* R)
    (hφ : ∀ b : regular C.x, b.1 ∈ Algebra.adjoin Qbar (Set.range C.x) → φ b = ψ b) (b : regular C.x) :
    φ ⟨Δ, h.mem⟩ * (∑ k, φ ⟨f k, h.left k⟩ * ψ ⟨g k, h.right k⟩) * (ψ b - φ b) = 0 := by
  have key (b : regular C.x) : φ ⟨Δ, h.mem⟩ * φ b * ∑ k, φ ⟨f k, h.left k⟩ * ψ ⟨g k, h.right k⟩ =
      ψ ⟨Δ, h.mem⟩ * ψ b * ∑ k, φ ⟨f k, h.left k⟩ * ψ ⟨g k, h.right k⟩ := by
    have hT (k l) := trace_mem_adjoin C
      ((regular C.x).mul_mem (h.right l) ((regular C.x).mul_mem b.2 (h.left k)))
    let T (k l) : regular C.x := ⟨_, adjoin_le_regular (hT k l)⟩
    have h1 (k) : ⟨Δ, h.mem⟩ * b * ⟨f k, h.left k⟩ = ∑ l, ⟨f l, h.left l⟩ * T k l := by
      ext; push_cast; rw [mul_assoc, h.eq]
    have h2 (l) : ⟨Δ, h.mem⟩ * b * ⟨g l, h.right l⟩ = ∑ k, ⟨g k, h.right k⟩ * T k l := by
      ext; push_cast; rw [mul_assoc, h.symm.eq]
      exact Finset.sum_congr rfl fun k _ => congrArg (g k * trace C.x ·) (by ring)
    calc _ = ∑ k, φ (⟨Δ, h.mem⟩ * b * ⟨f k, h.left k⟩) * ψ ⟨g k, h.right k⟩ := by
          simp only [Finset.mul_sum, map_mul, mul_assoc]
      _ = ∑ l, φ ⟨f l, h.left l⟩ * ψ (⟨Δ, h.mem⟩ * b * ⟨g l, h.right l⟩) := by
          simp only [h1, h2]
          simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hφ (T k l) (hT k l)]; ring
      _ = _ := by
          simp only [Finset.mul_sum, map_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  rw [map_one, map_one] at h1
  linear_combination ψ b * h1 - key b

end IsDiagonal
end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Different
