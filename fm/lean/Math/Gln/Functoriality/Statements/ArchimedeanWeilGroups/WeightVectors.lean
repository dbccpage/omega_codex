import Gln.Functoriality.Statements.ArchimedeanWeilGroups.CharacterIndependence
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.WeightVectorBasis
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence
variable {F : Type} [Field F] {τ : F →+* ℂ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
def IsWeilWeightVector (ρ : Representation ℂ (W τ) V) (p : ℤ × ℂ) (v : V) : Prop := ∀ z : ℂˣ, ρ (toW τ z) v = complexQuasiCharacter p.1 p.2 z • v
variable {ρ : Representation ℂ (W τ) V} {ι : Type} [Fintype ι] {b : Module.Basis ι ℂ V} {w : ι → ℤ × ℂ}
theorem repr_w (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) (z : ℂˣ) (v : V) (a : ι) :
    b.repr (ρ (toW τ z) v) a = complexQuasiCharacter (w a).1 (w a).2 z * b.repr v a := by
  have : (b.coord a) ∘ₗ ρ (toW τ z) = complexQuasiCharacter (w a).1 (w a).2 z • b.coord a := b.ext fun i => by
    simp only [LinearMap.comp_apply, hb i z, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  exact LinearMap.congr_fun this v
theorem coord_zero (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) {a : ι} (h : w a ≠ p) :
    b.repr v a = 0 := by
  by_contra n
  have : ∀ z : ℂˣ, complexQuasiCharacter (w a).1 (w a).2 z = complexQuasiCharacter p.1 p.2 z := fun z => by
    have := repr_w hb z v a
    rw [hv z, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ n this).symm
  exact h (Prod.ext (eq_of_complexChar_eq this).1 (eq_of_complexChar_eq this).2)
theorem agree (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) (f g : V →ₗ[ℂ] V')
    (h : ∀ a, w a = p → f (b a) = g (b a)) : f v = g v := by
  rw [← b.sum_repr v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases q : w a = p
  · rw [map_smul, map_smul, h a q]
  · simp [coord_zero hb hv q]
theorem trace_eq (b : Module.Basis ι ℂ V) (f : V →ₗ[ℂ] V) : LinearMap.trace ℂ V f = ∑ a, b.repr (f (b a)) a := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]
theorem trace_C (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) (z : ℂˣ) :
    LinearMap.trace ℂ V (ρ (toW τ z)) = ∑ a, 1 * complexQuasiCharacter (w a).1 (w a).2 z := by
  rw [trace_eq b]
  exact Finset.sum_congr rfl fun a _ => by rw [repr_w hb]; simp
theorem diag_ex (h : Diag ρ) : ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V) (w : ι → ℤ × ℂ),
    ∀ a, IsWeilWeightVector ρ (w a) (b a) := by
  obtain ⟨ι, i, b, l, u, h⟩ := h
  exact ⟨ι, i, b, fun a => (l a, u a), fun a z => h _ _ a rfl⟩
variable {j : W τ}
theorem j_mul_toWeilGroup (hj : j.1 = quatJUnit) (z : ℂˣ) : j * toW τ z = toW τ (star z) * j :=
  Subtype.ext (by simp only [Subgroup.coe_mul, hj, toWeilGroup_val]; exact j_mul z)
theorem j_j (hj : j.1 = quatJUnit) : j * j = toW τ (-1) :=
  Subtype.ext (by simp only [Subgroup.coe_mul, hj, toWeilGroup_val]; exact j_sq)
theorem IsWeilWeightVector.flip (hj : j.1 = quatJUnit) {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) : IsWeilWeightVector ρ (-p.1, p.2) (ρ j v) := fun z => by
  have := j_mul_toWeilGroup hj (star z)
  rw [star_star] at this
  rw [← Module.End.mul_apply, ← map_mul, ← this, map_mul, Module.End.mul_apply, hv, map_smul, complexChar_units_star]
theorem IsWeilWeightVector.flip' (hj : j.1 = quatJUnit) {p : ℤ × ℂ} {v : V} (hv : IsWeilWeightVector ρ p v) : IsWeilWeightVector ρ (-p.1, p.2) (ρ j⁻¹ v) := fun z => by
  have : toW τ z * j⁻¹ = j⁻¹ * toW τ (star z) := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← j_mul_toWeilGroup hj, inv_mul_cancel_left]
  rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hv, map_smul, complexChar_units_star]
def IsSignedWeightVector (ρ : Representation ℂ (W τ) V) (j : W τ) (p : ℤ × ℂ) (s : ℂ) (v : V) : Prop :=
  IsWeilWeightVector ρ p v ∧ Sgn p.1 s ∧ (p.1 = 0 → ρ j v = s • v)
theorem normal (hj : j.1 = quatJUnit) (h : Diag ρ) : ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V) (w : ι → ℤ × ℂ)
    (s : ι → ℂ), ∀ a, IsSignedWeightVector ρ j (w a) (s a) (b a) := by
  obtain ⟨ι, i, b, w, hb⟩ := diag_ex h
  let S : Set V := {v | ∃ p s, IsSignedWeightVector ρ j p s v}
  have hS : Submodule.span ℂ S = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    by_cases q : (w a).1 = 0
    · have f := (hb a).flip hj
      have e : (-(w a).1, (w a).2) = w a := Prod.ext (by simp [q]) rfl
      rw [e] at f
      have jj : ρ j (ρ j (b a)) = b a := by
        rw [← Module.End.mul_apply, ← map_mul, j_j hj, hb a, q, complexChar_zero_neg_one, one_smul]
      have m1 : b a + ρ j (b a) ∈ S := ⟨w a, 1, fun z => by rw [map_add, hb a, f, smul_add], .inl ⟨q, .inl rfl⟩,
        fun _ => by rw [map_add, jj, one_smul, add_comm]⟩
      have m2 : b a - ρ j (b a) ∈ S := ⟨w a, -1, fun z => by rw [map_sub, hb a, f, smul_sub], .inl ⟨q, .inr rfl⟩,
        fun _ => by rw [map_sub, jj, neg_one_smul, neg_sub]⟩
      have : b a = (1 / 2 : ℂ) • ((b a + ρ j (b a)) + (b a - ρ j (b a))) := by module
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span m1) (Submodule.subset_span m2))
    · exact Submodule.subset_span ⟨w a, 0, hb a, .inr ⟨q, rfl⟩, fun h => absurd h q⟩
  obtain ⟨t, ht, sp, li⟩ := exists_linearIndependent ℂ S
  haveI := Module.Finite.of_basis b
  let c : Module.Basis t ℂ V := Module.Basis.mk li (by rw [Subtype.range_coe, sp, hS])
  haveI : Finite t := Module.Finite.finite_basis c
  choose p s H using fun a : t => ht a.2
  exact ⟨t, Fintype.ofFinite t, c, p, s, fun a => by simpa [c] using H a⟩
theorem trace_J (hj : j.1 = quatJUnit) {s : ι → ℂ} (hb : ∀ a, IsSignedWeightVector ρ j (w a) (s a) (b a)) (z : ℂˣ) :
    LinearMap.trace ℂ V (ρ (toW τ z * j)) = ∑ a, s a * complexQuasiCharacter (w a).1 (w a).2 z := by
  rw [trace_eq b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Module.End.mul_apply, repr_w fun a => (hb a).1, mul_comm]
  congr 1
  rcases (hb a).2.1 with ⟨q, -⟩ | ⟨q, r⟩
  · simp [(hb a).2.2 q]
  · rw [r]
    refine coord_zero (fun a => (hb a).1) ((hb a).1.flip hj) fun e => q ?_
    have := congrArg Prod.fst e
    simp only at this
    omega
end ArchimedeanWeilGroup.WeightVectorBasis
end
