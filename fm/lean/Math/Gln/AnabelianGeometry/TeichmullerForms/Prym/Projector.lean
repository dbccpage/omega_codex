import Gln.AnabelianGeometry.TeichmullerForms.Prym.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym

namespace Projector
open MonoidAlgebra HopfAlgebra

theorem exists_intCast_eq_trace {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℚ}
    (hA : IsIntegral ℤ A) : ∃ m : ℤ, m = A.trace := by
  refine IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff (algebraMap ℚ ℂ).toIntAlgHom (algebraMap ℚ ℂ).injective).1 ?_)
  obtain ⟨q, hq, hA⟩ := hA.map (algebraMap ℚ ℂ).toIntAlgHom.mapMatrix
  rw [AddMonoidHom.map_trace, Matrix.trace_eq_sum_roots_charpoly]
  refine .multiset_sum fun r hr => ⟨q, hq, ?_⟩
  have := spectrum.subset_polynomial_aeval _ (q.map (algebraMap ℤ ℂ))
    ⟨r, Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hr), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval (A.map _) q = 0 from hA, spectrum.mem_iff,
    sub_zero] at this
  rw [← Polynomial.eval_map]
  by_contra h
  exact this ((Ne.isUnit h).map _)

variable {G : Type} [Group G]

noncomputable def normElement (γ : G) : MonoidAlgebra ℚ G :=
  ∑ j ∈ Finset.range (Nat.card G), single (γ ^ j) 1

theorem antipode_normElement (γ : G) : antipode ℚ (normElement γ) = normElement γ⁻¹ := by
  simp [normElement]

theorem single_mul_normElement (δ γ : G) (r : ℚ) :
    single δ r * normElement γ = normElement (δ * γ * δ⁻¹) * single δ r := by
  simp [normElement, Finset.mul_sum, Finset.sum_mul]

theorem coeff_antipode (x : MonoidAlgebra ℚ G) (γ : G) : (antipode ℚ x).coeff γ = x.coeff γ⁻¹ := by
  classical
  induction x using induction_linear <;> simp [*, Finsupp.single_apply, inv_eq_iff_eq_inv]

theorem antipode_antipode (x : MonoidAlgebra ℚ G) : antipode ℚ (antipode ℚ x) = x := by
  ext
  simp [coeff_antipode]

variable [Fintype G]

theorem exists_idempotent (Λ : Subgroup G) [hΛ : Λ.Normal] : ∃ e : MonoidAlgebra ℚ G,
    IsIdempotentElem e ∧ antipode ℚ e = e ∧ (∀ x, Commute x e) ∧ (∀ γ ∉ Λ, normElement γ * e = 0) ∧
      1 - e ∈ Ideal.span (normElement '' (Λ : Set G)ᶜ) := by
  obtain ⟨f, hf, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (.span (normElement '' (Λ : Set G)ᶜ))
  obtain ⟨e, rfl⟩ : ∃ e, f = 1 - e := ⟨1 - f, by simp⟩
  have he := IsIdempotentElem.one_sub_iff.1 hf
  have mem := hI.ge (Ideal.mem_span_singleton_self _)
  have left (γ) (hγ : γ ∉ Λ) : normElement γ * e = 0 := by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hI.le (Ideal.subset_span ⟨γ, hγ, rfl⟩))
    rw [← hy, mul_assoc, he.one_sub_mul_self, mul_zero]
  have right (γ) (hγ : γ ∉ Λ) : antipode ℚ e * normElement γ = 0 := by
    simpa [antipode_mul_antidistrib, antipode_normElement] using congr(antipode ℚ $(left γ⁻¹ (by simpa)))
  have key {x} (hx : x ∈ Ideal.span (normElement '' (Λ : Set G)ᶜ)) (y) : antipode ℚ e * y * x = 0 := by
    induction hx using Submodule.span_induction generalizing y with
    | mem x hx =>
      obtain ⟨γ, hγ, rfl⟩ := hx
      induction y using induction_linear with
      | zero => simp
      | add _ _ h h' => simp [mul_add, add_mul, h, h']
      | single δ r =>
        rw [mul_assoc, single_mul_normElement, ← mul_assoc,
          right _ fun h => hγ (by simpa using hΛ.mem_comm h), zero_mul]
    | zero => simp
    | add _ _ _ _ h h' => simp [mul_add, h, h']
    | smul a _ _ h => simpa [mul_assoc] using h (y * a)
  replace key (y) : antipode ℚ e * y = antipode ℚ e * y * e := by simpa [mul_sub, sub_eq_zero] using key mem y
  have comm (y) : y * e = antipode ℚ e * y := by
    rw [key]
    simpa [antipode_mul_antidistrib, antipode_antipode, mul_assoc] using congr(antipode ℚ $(key (antipode ℚ y)))
  have self : antipode ℚ e = e := by simpa using (comm 1).symm
  exact ⟨e, he, self, fun y => (comm y).trans (by rw [self]), left, mem⟩

theorem exists_intCast_eq_coeff {e : MonoidAlgebra ℚ G} (he : IsIdempotentElem e) (hc : ∀ x, Commute x e)
    (γ : G) : ∃ m : ℤ, m = Nat.card G * e.coeff γ := by
  classical
  have : IsIntegral ℤ (single γ⁻¹ 1 * e) := by
    refine .of_pow (Nat.card_pos (α := G)) ?_
    rw [(hc _).mul_pow, he.pow_eq Nat.card_pos.ne', single_pow, pow_card_eq_one', one_pow, ← one_def, one_mul]
    exact ⟨.X ^ 2 - .X, by monicity!, by simp [sq, he.eq]⟩
  obtain ⟨m, hm⟩ := exists_intCast_eq_trace (this.map (Algebra.leftMulMatrix (basis G ℚ)))
  refine ⟨m, hm.trans ?_⟩
  simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, basis_apply]
  simp [basis]

end Projector

variable {G : Type} [Group G] [Fintype G] (Λ : Subgroup G)

structure IsProjector (a : G → ℤ) : Prop where
  inv : ∀ γ, a γ⁻¹ = a γ
  comm : ∀ γ γ', a (γ * γ') = a (γ' * γ)
  convolution : ∀ γ, ∑ γ', a γ' * a (γ'⁻¹ * γ) = Nat.card G * a γ
  mem_iff : ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] (u : M), u ∈ prymPart Λ R M ↔ ∑ γ, a γ • γ • u = Nat.card G • u

open Projector MonoidAlgebra in
theorem exists_isProjector [Λ.Normal] : ∃ a, IsProjector Λ a := by
  obtain ⟨e, he, self, central, zero, mem⟩ := exists_idempotent Λ
  choose a ha using exists_intCast_eq_coeff he central
  refine ⟨a, fun γ => ?_, fun γ γ' => ?_, fun γ => ?_, fun R M _ _ _ _ _ _ u => ?_⟩
  · rw [← Int.cast_inj (α := ℚ), ha, ha, ← coeff_antipode, self]
  · rw [← Int.cast_inj (α := ℚ), ha, ha]
    simpa using congr($((central (single γ⁻¹ 1)).eq).coeff γ')
  · have := congr($(he.eq).coeff γ)
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)] at this
    qify
    simp only [ha, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let := Module.compHom M (algebraMap ℚ R)
  let ρ := (Representation.ofDistribMulAction ℚ G M).asAlgebraHom
  have norm (γ) : ∑ j ∈ Finset.range (Nat.card G), γ ^ j • u = ρ (normElement γ) u := by
    simp [ρ, normElement, -map_pow]
  have sum : ∑ γ, a γ • γ • u = (Nat.card G : ℚ) • ρ e u := by
    simp [ρ, Representation.asAlgebraHom_def, lift_apply, Finsupp.sum_fintype, Finset.smul_sum,
      ← Int.cast_smul_eq_zsmul ℚ, ha, mul_smul]
  rw [mem_prymPart, sum, ← Nat.cast_smul_eq_nsmul ℚ, smul_right_inj (by simp)]
  simp only [norm]
  refine ⟨fun h => ?_, fun h γ hγ => by simpa [h] using congr(ρ $(zero γ hγ) u)⟩
  have key {x} (hx : x ∈ Ideal.span (normElement '' (Λ : Set G)ᶜ)) : ρ x u = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, hγ, rfl⟩ := hx; exact h γ hγ
    | zero => simp
    | add _ _ _ _ h h' => simp [h, h']
    | smul _ _ _ h => simp [h]
  exact Eq.symm (by simpa [sub_eq_zero] using key mem)

variable {Λ} in
theorem IsProjector.sum_mem {a : G → ℤ} (h : IsProjector Λ a) (R : Type) {M : Type} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (u : M) :
    ∑ γ, a γ • γ • u ∈ prymPart Λ R M := by
  have (δ : G) : δ • ∑ γ, a γ • γ • u = ∑ γ, a (δ⁻¹ * γ) • γ • u := by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (.mulLeft δ) _ _ fun γ => by simp [mul_smul, smul_comm δ (a γ)]
  simp only [h.mem_iff, this]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h.convolution]
  simp only [mul_smul, natCast_zsmul]

end MainClauses.AnabelianReciprocity.Forms.Prym
