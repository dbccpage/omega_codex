import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Defs
namespace ArtinAllFields.EisensteinContinuation₃.ConeAux
open Matrix
variable {Λ K U n : Type} [CommRing Λ] [CommRing K] [Fintype n] [DecidableEq n]

theorem der_det (d : Derivation ℤ Λ Λ) (A : Matrix n n Λ) : d A.det = trace (A.adjugate * A.map d) := by
  have h (i : n) : (A.adjugate * A.map d) i i = (A.updateCol i fun j => d (A j i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
  have prod (f : n → Λ) (s : Finset n) : d (∏ i ∈ s, f i) = ∑ i ∈ s, ∏ j ∈ s, if j = i then d (f i) else f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha, d.leibniz, ih, smul_eq_mul, if_true, Finset.mul_sum]
      rw [add_comm, mul_comm]
      congr 1
      · congr 1
        exact Finset.prod_congr rfl fun j hj => (if_neg (by grind)).symm
      · exact Finset.sum_congr rfl fun j hj => by rw [if_neg (by grind)]
  simp only [trace, diag, h, det_apply, map_sum, Units.smul_def, map_zsmul, prod, Finset.smul_sum, updateCol_apply]
  rw [Finset.sum_comm]
  simp +contextual

def pairing (z : Λ →+* K) (C C' : Matrix n n K) : Matrix n n Λ × Matrix n n Λ →ₛₗ[z] K where
  toFun v := trace (C * v.1.map z + C' * v.2.map z)
  map_add' v w := by simp [Matrix.map_add, mul_add]; ring
  map_smul' r v := by simp [Matrix.map_smul', mul_add]

def tangent (der : U → Derivation ℤ Λ Λ) (B B' : Matrix n n Λ) : Submodule Λ (Matrix n n Λ × Matrix n n Λ) :=
  .span Λ ((Set.range fun X => (0, B * X)) ∪ (Set.range fun X => (0, X * B)) ∪
    (Set.range fun X => (B * X, B' * X)) ∪ (Set.range fun X => (X * B, X * B')) ∪
    Set.range fun a => (B.map (der a), B'.map (der a)))

variable {der : U → Derivation ℤ Λ Λ} {B B' : Matrix n n Λ}

theorem tangent_le {z : Λ →+* K} {C C' : Matrix n n K} : tangent der B B' ≤ LinearMap.ker (pairing z C C') ↔
    C' * B.map z = 0 ∧ B.map z * C' = 0 ∧ C' * B'.map z + C * B.map z = 0 ∧ B'.map z * C' + B.map z * C = 0 ∧
    ∀ a, trace (C * (B.map (der a)).map z + C' * (B'.map (der a)).map z) = 0 := by
  have key (M : Matrix n n K) : M = 0 ↔ ∀ X : Matrix n n Λ, trace (M * X.map z) = 0 :=
    ⟨by rintro rfl; simp, fun h => by ext i j; simpa [trace_mul_single] using h (single j i 1)⟩
  simp only [tangent, Submodule.span_le, Set.union_subset_iff, Set.range_subset_iff, and_assoc, key,
    SetLike.mem_coe, LinearMap.mem_ker]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))) <;> refine forall_congr' fun X => ?_ <;>
    simp [pairing, ← mul_assoc, trace_mul_cycle _ (X.map z), add_comm, add_mul]

theorem versal_uniform [IsDomain K] {z : Λ →+* K} (h : Versal z der B B') :
    ∃ s, z s ≠ 0 ∧ ∀ (K' : Type) [CommRing K'] (z' : Λ →+* K') (C C' : Matrix n n K'),
      tangent der B B' ≤ LinearMap.ker (pairing z' C C') → ∀ i j, C i j * z' s = 0 ∧ C' i j * z' s = 0 := by
  have h : ∀ C C', tangent der B B' ≤ LinearMap.ker (pairing z C C') → C = 0 ∧ C' = 0 := fun C C' e =>
    let ⟨a, b, c, d, e⟩ := tangent_le.1 e; h C C' a b c d e
  generalize tangent der B B' = T at h ⊢
  suffices ∃ s, z s ≠ 0 ∧ ∀ v, s • v ∈ T by
    obtain ⟨s, hs, H⟩ := this
    exact ⟨s, hs, fun K' _ z' C C' le i j =>
      ⟨by simpa [pairing, trace_mul_single] using le (H (single j i 1, 0)),
       by simpa [pairing, trace_mul_single] using le (H (0, single j i 1))⟩⟩
  by_contra no
  have pr := RingHom.ker_isPrime z
  obtain ⟨ℓ, hT, v, hv⟩ : ∃ ℓ : Matrix n n Λ × Matrix n n Λ →ₗ[Λ] (RingHom.ker z).ResidueField,
      (∀ v ∈ T, ℓ v = 0) ∧ ∃ v, ℓ v ≠ 0 := by
    have : Nontrivial (TensorProduct Λ (RingHom.ker z).ResidueField (_ ⧸ T)) :=
      (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨_, pr⟩).1
        (Module.mem_support_iff_of_finite.2 fun s hs => by_contra fun e => no ⟨s, e, fun v =>
          (Submodule.Quotient.mk_eq_zero T).1 (Module.mem_annihilator.1 hs (T.mkQ v))⟩)
    have dual (F M : Type) [Field F] [Algebra Λ F] [AddCommGroup M] [Module Λ M]
        (_ : Nontrivial (TensorProduct Λ F M)) : ∃ f : M →ₗ[Λ] F, f ≠ 0 := by
      have := (LinearMap.liftBaseChangeEquiv (R := Λ) (M := M) (N := F) F).toEquiv.nontrivial
      exact exists_ne 0
    obtain ⟨f, hf⟩ := dual _ _ this
    obtain ⟨⟨v⟩, hv⟩ := DFunLike.ne_iff.1 hf
    exact ⟨f ∘ₗ T.mkQ, fun v hv => by simp [(Submodule.Quotient.mk_eq_zero T).2 hv], v, hv⟩
  obtain ⟨b, b0, c, hc⟩ : ∃ b ≠ 0, ∃ c : (n × n) ⊕ (n × n) → Λ, ∀ k, algebraMap Λ _ (c k) =
      b * ℓ (Sum.elim (fun i => (single i.2 i.1 1, 0)) (fun i => (0, single i.2 i.1 1)) k) := by
    generalize (Sum.elim _ _ : (n × n) ⊕ (n × n) → Matrix n n Λ × Matrix n n Λ) = e
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Λ ⧸ RingHom.ker z)) fun k => ℓ (e k)
    choose c hc using hb
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left c
    exact ⟨_, (IsLocalization.map_units _ b).ne_zero, c, fun k => (hc k).trans (Algebra.smul_def _ _)⟩
  have key (v) : pairing z (of fun i j => z (c (.inl (i, j)))) (of fun i j => z (c (.inr (i, j)))) v = 0 ↔ ℓ v = 0 := by
    have e : v = ∑ i, ∑ j, (v.1 j i • (single j i 1, 0) + v.2 j i • (0, single j i 1)) := by
      rw [Finset.sum_comm]
      ext : 1 <;> simp [Prod.fst_sum, Prod.snd_sum, ← matrix_eq_sum_single]
    have : b * ℓ v = algebraMap Λ _ (∑ i, ∑ j, (c (.inl (i, j)) * v.1 j i + c (.inr (i, j)) * v.2 j i)) := by
      conv_lhs => rw [e]
      simp only [map_sum, map_add, map_smul, map_mul, hc, Finset.mul_sum, Sum.elim_inl, Sum.elim_inr]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Algebra.smul_def]; ring
    rw [← mul_eq_zero_iff_left b0, this, Ideal.algebraMap_residueField_eq_zero]
    simp [pairing, trace, mul_apply, Finset.sum_add_distrib]
  obtain ⟨h1, h2⟩ := h _ _ fun v hv => (key v).2 (hT v hv)
  exact hv ((key v).1 (by simp [h1, h2, pairing]))

theorem versal_adjugate {𝔶 : Ideal Λ} [𝔶.IsPrime] (h : Versal (Ideal.Quotient.mk 𝔶) der B B') {N : Ideal Λ}
    (h0 : B.det ∈ N) (h1 : ∀ a, der a B.det ∈ N) (i j : n) : MemAt 𝔶 N (B.adjugate i j) := by
  obtain ⟨s, hs, H⟩ := versal_uniform h
  refine ⟨s, mt Ideal.Quotient.eq_zero_iff_mem.2 hs, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h0 ⊢
  rw [mul_comm]
  refine (H _ (Ideal.Quotient.mk N) (B.adjugate.map (Ideal.Quotient.mk N)) 0
    (tangent_le.2 ⟨zero_mul _, mul_zero _, ?_, ?_, fun a => ?_⟩) i j).1
  · rw [← Matrix.map_mul, adjugate_mul]; ext; simp [h0]
  · rw [← Matrix.map_mul, mul_adjugate]; ext; simp [h0]
  · rw [zero_mul, add_zero, ← Matrix.map_mul, ← AddMonoidHom.map_trace, ← der_det]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h1 a)

end ArtinAllFields.EisensteinContinuation₃.ConeAux
