module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Forms
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.TransversalProductsRadical

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

private theorem C_mul_mem_of_C_mul_mem {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem exists_C_mul_mem_radical {α : Type*} (F : α → modularRing g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.Index ℤ)
    (hW : ∀ f, aeval P.allGen (W f) = c * algebraMap (BaseRing g) (BaseField g) (F f).1)
    {y : modularRing g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.Index ℤ}
    (hq : aeval P.allGen q = algebraMap (BaseRing g) (BaseField g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.ideal ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.exists_aeval_eq (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with hLdef
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.Index ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with hHdef
  have hH : ∀ i ∈ a.support, aeval P.allGen (H i) =
      L * algebraMap (BaseRing g) (BaseField g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [hHdef, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : modularRing g M →+* BaseField g :=
    (algebraMap (BaseRing g) (BaseField g)).comp (modularRing g M).val.toRingHom
  have hφ : ∀ z : modularRing g M, φ z = algebraMap (BaseRing g) (BaseField g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.Index ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with hQdef
  have hQ : Q ∈ P.ideal := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.allGen (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : BaseField g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [hQdef, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.ideal ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [hQdef, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem exists_mem_radical (hrad : TransversalRadical g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.Index ℤ)
    (hW : ∀ f, aeval P.allGen (W f) = c * algebraMap (BaseRing g) (BaseField g) (frameForm M f))
    (D : (Fin g → Characteristic g M) → MvPolynomial P.Index ℤ)
    (hD : ∀ E, aeval P.allGen (D E) = c * algebraMap (BaseRing g) (BaseField g) (gradientForm M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.Index ℤ)
    (hch : ∀ k, ∃ n : (Characteristic g 2 → Characteristic g M) → ℤ,
      (∀ σ, n σ ≠ 0 → IsParityTransversal σ) ∧
        aeval P.allGen (ch k) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.ideal ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.ideal ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → modularRing g M := fun k => ∑ σ, (n k σ : modularRing g M) * transversalElement M σ
  have hy : ∀ k, aeval P.allGen (ch k) = algebraMap (BaseRing g) (BaseField g) (y k).1 := by
    intro k
    rw [hnq k, chiCombinationForm]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (modularRing g M)),
      (∀ σ, IsParityTransversal σ → transversalElement M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have hWk : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.ideal ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.exists_C_mul_mem_radical (fun f => ⟨frameForm M f, frameForm_mem_modularRing M f⟩) hc W hW
      (hmem k _ fun σ hσ => (hrad.1 σ hσ).1) (hy k)
  have hDk : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.ideal ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.exists_C_mul_mem_radical (fun E => ⟨gradientForm M E, gradientForm_mem_modularRing M E⟩) hc D hD
      (hmem k _ fun σ hσ => (hrad.1 σ hσ).2) (hy k)
  choose NW hNW hNWm using hWk
  choose ND hND hNDm using hDk
  refine ⟨∏ k, NW k * ND k, Finset.prod_pos fun k _ => Nat.mul_pos (hNW k) (hND k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => NW k * ND k) (Finset.mem_univ k)
  constructor
  · have h := C_mul_mem_of_C_mul_mem (ND k * e) (hNWm k)
    rwa [← mul_assoc, ← he] at h
  · have h := C_mul_mem_of_C_mul_mem (NW k * e) (hNDm k)
    rwa [← mul_assoc, mul_comm (ND k), ← he] at h

end ThetaPresentation

end AbcNumberFields.ThetaHeights
