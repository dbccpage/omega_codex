import Gln.AnabelianGeometry.CoveringTowers.First.ScalarLevel

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix PowerSeries First.ScalarLevel

variable {ι R F H : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Group H]

namespace Averaging

theorem mul_single_mul (u v : Matrix ι ι R) (i j : ι) :
    u * single i j 1 * v = ∑ q : ι × ι, (u q.1 i * v j q.2) • single q.1 q.2 (1 : R) := by
  rw [matrix_eq_sum_single (u * single i j 1 * v), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [smul_single]
  congr 1
  simp [Matrix.mul_apply, single_apply, ite_and]

def partialTranspose (θ : Module.End R (Matrix ι ι R)) : Module.End R (Matrix ι ι R) :=
  ∑ q : ι × ι, LinearMap.mulLeftRight R (θ (single q.1 q.2 1), single q.2 q.1 1)

theorem partialTranspose_apply (θ : Module.End R (Matrix ι ι R)) (A : Matrix ι ι R) :
    partialTranspose θ A = ∑ q : ι × ι, θ (single q.1 q.2 1) * A * single q.2 q.1 1 :=
  LinearMap.sum_apply ..

theorem sum_apply_mul_single (θ : Module.End R (Matrix ι ι R)) (u v A : Matrix ι ι R) :
    ∑ q : ι × ι, θ (u * single q.1 q.2 1 * v) * A * single q.2 q.1 1 =
      ∑ q : ι × ι, θ (single q.1 q.2 1) * A * (v * single q.2 q.1 1 * u) := by
  simp only [mul_single_mul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Fintype.sum_equiv (.prodComm ι ι) _ _ fun r => by
    rw [mul_comm]; rfl

def hom (σ σ' : H →* Matrix ι ι R) : Representation R H (Matrix ι ι R) where
  toFun e := LinearMap.mulLeftRight R (σ' e, σ e⁻¹)
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc]

theorem hom_apply (σ σ' : H →* Matrix ι ι R) (e : H) (A : Matrix ι ι R) :
    hom σ σ' e A = σ' e * A * σ e⁻¹ := rfl

theorem inv_mul_cancel_map (σ : H →* Matrix ι ι R) (e : H) : σ e⁻¹ * σ e = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem hom_partialTranspose {σ σ' : H →* Matrix ι ι R} {θ : Module.End R (Matrix ι ι R)}
    (hθ : ∀ e x, θ (σ e * x * σ e⁻¹) = σ' e * θ x * σ' e⁻¹) (e : H) (A : Matrix ι ι R) :
    hom σ σ' e (partialTranspose θ A) = partialTranspose θ (hom σ σ' e A) := by
  have h := congrArg (· * σ e⁻¹) (sum_apply_mul_single θ (σ e) (σ e⁻¹) (σ' e * A))
  have h₁ (x : Matrix ι ι R) : σ' e⁻¹ * (σ' e * x) = x := by rw [← mul_assoc, inv_mul_cancel_map, one_mul]
  have h₂ : σ e * σ e⁻¹ = 1 := mul_eq_one_comm.1 (inv_mul_cancel_map σ e)
  simp only [hθ] at h
  simpa only [hom_apply, partialTranspose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, h₁, h₂,
    mul_one] using h

theorem apply_eq_of_mem_commutator {V : Type} [AddCommGroup V] [Module R V] {r : Representation R H V} {v : V}
    (h : ∀ e, ∃ c : R, r e v = c • v) {e : H} (he : e ∈ commutator H) : r e v = v := by
  choose c hc using h
  rw [commutator_eq_closure] at he
  induction he using Subgroup.closure_induction with
  | mem e he =>
    obtain ⟨a, b, rfl⟩ := he
    have : r a⁻¹ (r b⁻¹ v) = r b⁻¹ (r a⁻¹ v) := by simp only [hc, map_smul, smul_comm (c a⁻¹)]
    simp [commutatorElement_def, this]
  | one => simp
  | mul a b _ _ ha hb => simp [ha, hb]
  | inv a _ ha => simpa using congrArg (r a⁻¹) ha.symm

theorem trace_eq_of_isUnit {σ σ' : H →* Matrix ι ι R} {A : Matrix ι ι R} (hA : IsUnit A)
    (h : ∀ e, ∃ c : R, hom σ σ' e A = c • A) {e : H} (he : e ∈ commutator H) :
    (σ' e).trace = (σ e).trace := by
  obtain ⟨A, rfl⟩ := hA
  have h₁ := congrArg (· * σ e) (apply_eq_of_mem_commutator h he)
  simp only [hom_apply, mul_assoc, inv_mul_cancel_map, mul_one] at h₁
  rw [← trace_units_conj A (σ e), ← h₁, Units.mul_inv_cancel_right]

theorem reduce_partialTranspose {θ : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧)} (h : ∀ x, reduce (θ x) = reduce x)
    (A : Matrix ι ι F⟦X⟧) : reduce (partialTranspose θ A) = (reduce A).trace • 1 := by
  have hs (i j : ι) : reduce (single i j (1 : F⟦X⟧)) = single i j 1 := by simp [reduce]
  simp only [partialTranspose_apply, map_sum, map_mul, h, hs, single_mul_mul_single, Fintype.sum_prod_type]
  rw [← sum_single_one, Finset.smul_sum]
  simp [Matrix.trace, Finset.sum_smul]

theorem exists_eigenvector (hι : (Fintype.card ι : F) ≠ 0) {σ σ' : H →* Matrix ι ι F⟦X⟧}
    {θ : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧)} (h₁ : ∀ x, reduce (θ x) = reduce x)
    (hθ : ∀ e x, θ (σ e * x * σ e⁻¹) = σ' e * θ x * σ' e⁻¹) (n : ℕ) :
    ∃ A, reduce A = 1 ∧ ∀ e, ∃ (c : F⟦X⟧) (B : Matrix ι ι F⟦X⟧), hom σ σ' e A = c • A + (X ^ n : F⟦X⟧) • B := by
  induction n with
  | zero => exact ⟨1, map_one _, fun e => ⟨0, hom σ σ' e 1, by simp⟩⟩
  | succ n ih =>
    obtain ⟨A, hA, h⟩ := ih
    obtain ⟨u, hu⟩ : ∃ u : F⟦X⟧, reduce (u • partialTranspose θ A) = 1 :=
      ⟨C (Fintype.card ι : F)⁻¹, by simp [reduce_partialTranspose h₁, hA, hι]⟩
    refine ⟨_, hu, fun e => ?_⟩
    obtain ⟨c, B, hB⟩ := h e
    obtain ⟨B', hB'⟩ := exists_of_reduce_eq (M := partialTranspose θ B)
      (N := (C (reduce B).trace : F⟦X⟧) • u • partialTranspose θ A)
      (by rw [reduce_smul, hu, reduce_partialTranspose h₁, constantCoeff_C])
    refine ⟨c + X ^ n * u * C (reduce B).trace, u • B', ?_⟩
    rw [map_smul, hom_partialTranspose hθ, hB, map_add, map_smul, map_smul, hB']
    simp only [smul_add, smul_smul, ← add_assoc, ← add_smul]
    ring_nf

def involution : Module.End R (Matrix (ι ⊕ ι) (ι ⊕ ι) R) where
  toFun x := -(J ι R * xᵀ * J ι R)
  map_add' _ _ := by simp only [transpose_add, mul_add, add_mul, neg_add]
  map_smul' _ _ := by simp

theorem involution_apply (x : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : involution x = -(J ι R * xᵀ * J ι R) := rfl

private theorem J_mul_J_mul (x : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : J ι R * (J ι R * x) = -x := by
  rw [← mul_assoc, J_squared, neg_one_mul]

@[simp]
theorem involution_one : involution (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = 1 := by
  simp [involution_apply, J_squared]

theorem involution_mul (x y : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : involution (x * y) = involution y * involution x := by
  simp [involution_apply, mul_assoc, J_mul_J_mul]

@[simp]
theorem involution_involution (x : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : involution (involution x) = x := by
  simp [involution_apply, mul_assoc, J_mul_J_mul, J_squared]

@[simp]
theorem trace_involution (x : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : (involution x).trace = x.trace := by
  rw [involution_apply, trace_neg, trace_mul_comm, J_mul_J_mul, trace_neg, neg_neg, trace_transpose]

theorem reduce_involution (x : Matrix (ι ⊕ ι) (ι ⊕ ι) F⟦X⟧) :
    reduce (involution x) = involution (reduce x) := by
  have h : reduce (J ι F⟦X⟧) = J ι F := by simp [reduce]
  simp only [involution_apply, map_neg, map_mul, h]
  rfl

end Averaging

open Averaging

theorem trace_eq_of_intertwines (hι : (Fintype.card ι : F) ≠ 0) {σ σ' : H →* Matrix ι ι F⟦X⟧}
    (θ : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧)) (h₁ : ∀ x, reduce (θ x) = reduce x)
    (hθ : ∀ e x, θ (σ e * x * σ e⁻¹) = σ' e * θ x * σ' e⁻¹) {e : H} (he : e ∈ commutator H) :
    (σ' e).trace = (σ e).trace := by
  suffices h : ∀ n, X ^ n ∣ (σ' e).trace - (σ e).trace from
    sub_eq_zero.1 (PowerSeries.ext fun n => X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self)
  intro n
  obtain ⟨A, hA, h⟩ := exists_eigenvector hι h₁ hθ n
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det]
    exact (isUnit_iff_isUnit_det (reduce A)).1 (hA ▸ isUnit_one)
  let q := Ideal.Quotient.mk (Ideal.span {(X ^ n : F⟦X⟧)})
  have hq : q (X ^ n) = 0 := Ideal.Quotient.mk_singleton_self _
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  refine trace_eq_of_isUnit (σ := q.mapMatrix.toMonoidHom.comp σ) (σ' := q.mapMatrix.toMonoidHom.comp σ')
    (hu.map q.mapMatrix) (fun e => ?_) he
  obtain ⟨c, B, hB⟩ := h e
  refine ⟨q c, show q.mapMatrix (σ' e) * q.mapMatrix A * q.mapMatrix (σ e⁻¹) = _ from ?_⟩
  rw [← map_mul, ← map_mul, ← hom_apply, hB]
  ext i j
  simp [-map_pow, hq]

theorem trace_eq_inv_of_intertwines (hι : (Fintype.card (ι ⊕ ι) : F) ≠ 0)
    {σ σ' : H →* Matrix (ι ⊕ ι) (ι ⊕ ι) F⟦X⟧} (θ : Module.End F⟦X⟧ (Matrix (ι ⊕ ι) (ι ⊕ ι) F⟦X⟧))
    (h₁ : ∀ x, reduce (θ x) = -(J ι F * (reduce x)ᵀ * J ι F))
    (hθ : ∀ e x, θ (σ e * x * σ e⁻¹) = σ' e * θ x * σ' e⁻¹) {e : H} (he : e ∈ commutator H) :
    (σ' e).trace = (σ e⁻¹).trace := by
  let τ : H →* Matrix (ι ⊕ ι) (ι ⊕ ι) F⟦X⟧ :=
    ⟨⟨fun e => involution (σ e⁻¹), by simp⟩, fun a b => by simp [involution_mul]⟩
  refine (trace_eq_of_intertwines hι (σ := τ) (θ * involution) (fun x => ?_) (fun e x => ?_) he).trans
    (trace_involution _)
  · rw [Module.End.mul_apply, h₁, ← involution_apply, reduce_involution, involution_involution]
  · simp [τ, involution_mul, ← mul_assoc, hθ]

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
