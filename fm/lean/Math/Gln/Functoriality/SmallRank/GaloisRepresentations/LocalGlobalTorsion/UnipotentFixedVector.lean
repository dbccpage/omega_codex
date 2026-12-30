import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.PowerSumsPositiveCharacteristic
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section

open Matrix

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {K : Type} [Field K]

theorem sq_aux (p q r a b c : K) (hN : p ^ 2 + q * r = 0) (hM : a ^ 2 + b * c = 0)
    (hT : c * q + 2 * a * p + b * r = 0) : a * q - b * p = 0 ∧ c * q + a * p = 0 := by
  constructor
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination q ^ 2 * hM + b ^ 2 * hN - b * q * hT)
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination c * q * hT + p ^ 2 * hM - b * c * hN)

theorem mulVec_fixed_of_trace_mul_eq_two (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.trace = 2) (hAd : A.det = 1) (hB : B.trace = 2)
    (hBd : B.det = 1) (hAB : (A * B).trace = 2) : B *ᵥ ![A 0 1, 1 - A 0 0] = ![A 0 1, 1 - A 0 0] := by
  rw [trace_fin_two] at hA hB
  have h11 : A 1 1 = 2 - A 0 0 := by linear_combination hA
  have g11 : B 1 1 = 2 - B 0 0 := by linear_combination hB
  rw [det_fin_two, h11] at hAd
  rw [det_fin_two, g11] at hBd
  rw [trace_fin_two] at hAB
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, g11] at hAB
  obtain ⟨s1, s2⟩ := sq_aux (A 0 0 - 1) (A 0 1) (A 1 0) (B 0 0 - 1) (B 0 1) (B 1 0)
    (by linear_combination -hAd) (by linear_combination -hBd) (by linear_combination hAB)
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, g11]
  · linear_combination s1
  · linear_combination s2

theorem fixv' (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.trace = 2) (hAd : A.det = 1) (hB : B.trace = 2)
    (hBd : B.det = 1) (hAB : (A * B).trace = 2) (h01 : A 0 1 = 0) (h10 : A 1 0 ≠ 0) :
    B *ᵥ ![0, 1] = ![0, 1] := by
  rw [trace_fin_two] at hA hB
  rw [det_fin_two, h01] at hAd
  rw [det_fin_two] at hBd
  rw [trace_fin_two] at hAB
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h01] at hAB
  have a00 : A 0 0 = 1 := by
    have : (A 0 0 - 1) ^ 2 = 0 := by linear_combination A 0 0 * hA - hAd
    linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have a11 : A 1 1 = 1 := by linear_combination hA - a00
  rw [a00, a11] at hAB
  have b01 : B 0 1 = 0 := by
    have : A 1 0 * B 0 1 = 0 := by linear_combination hAB - hB
    exact (mul_eq_zero.1 this).resolve_left h10
  rw [b01] at hBd
  have b11 : B 1 1 = 1 := by
    have : (B 1 1 - 1) ^ 2 = 0 := by linear_combination B 1 1 * hB - hBd
    linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, b01, b11]

theorem exists_fixed_line_of_unipotent (S : Set (Matrix (Fin 2) (Fin 2) K)) (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (htr : ∀ A ∈ S, A.trace = 2) (hdet : ∀ A ∈ S, A.det = 1) (A₀ : Matrix (Fin 2) (Fin 2) K) (h0 : A₀ ∈ S)
    (hne : A₀ ≠ 1) : ∃ v : Fin 2 → K, v ≠ 0 ∧ (∀ B ∈ S, B *ᵥ v = v) ∧
      ∀ u : Fin 2 → K, A₀ *ᵥ u = u → ∃ c : K, u = c • v := by
  have hA := htr _ h0
  have hAd := hdet _ h0
  by_cases hq : A₀ 0 1 = 0
  · have ht := hA; have hd := hAd
    rw [trace_fin_two] at ht; rw [det_fin_two, hq] at hd
    have a00 : A₀ 0 0 = 1 := by
      have : (A₀ 0 0 - 1) ^ 2 = 0 := by linear_combination A₀ 0 0 * ht - hd
      linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have a11 : A₀ 1 1 = 1 := by linear_combination ht - a00
    have h10 : A₀ 1 0 ≠ 0 := by
      intro h; apply hne; ext i j; fin_cases i <;> fin_cases j <;> simp [a00, a11, hq, h]
    refine ⟨![0, 1], by simp, fun B hB => fixv' A₀ B hA hAd (htr B hB) (hdet B hB) (htr _ (hmul _ h0 _ hB)) hq h10,
      fun u hu => ⟨u 1, ?_⟩⟩
    have h0' := congrFun hu 1
    simp [mulVec, dotProduct, Fin.sum_univ_two, a11] at h0'
    have hu0 : u 0 = 0 := h0'.resolve_left h10
    ext i; fin_cases i <;> simp [hu0]
  · refine ⟨![A₀ 0 1, 1 - A₀ 0 0], fun h => hq (by simpa using congrFun h 0),
      fun B hB => mulVec_fixed_of_trace_mul_eq_two A₀ B hA hAd (htr B hB) (hdet B hB) (htr _ (hmul _ h0 _ hB)), fun u hu => ⟨u 0 / A₀ 0 1, ?_⟩⟩
    have h0' := congrFun hu 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0'
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linear_combination h0'

theorem dedekind_exists_eq_of_sum_four_characters_eq {M : Type} [Monoid M] (h : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (m : K) ≠ 0) (x y : Fin 4 → (M →* K))
    (hs : ∀ g, ∑ i, x i g = ∑ i, y i g) : ∃ j, y j = x 0 := by
  classical
  by_contra hne
  simp only [ne_eq, not_exists] at hne
  have li := linearIndependent_iff'.1 (linearIndependent_monoidHom M K)
  let s : Finset (M →* K) := Finset.univ.image x ∪ Finset.univ.image y
  let g : (M →* K) → K := fun f => (∑ i, if x i = f then (1 : K) else 0) - ∑ i, if y i = f then (1 : K) else 0
  have key : ∀ (z : Fin 4 → (M →* K)), (∀ i, z i ∈ s) → ∀ m : M,
      ∑ f ∈ s, (∑ i, if z i = f then (1 : K) else 0) * f m = ∑ i, z i m := by
    intro z hz m
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]; simp [hz i]
  have hsum : ∑ f ∈ s, g f • (f : M → K) = 0 := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, sub_mul, Finset.sum_sub_distrib]
    rw [key x (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
      key y (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hs, sub_self]
  have h0 := li s g hsum (x 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hy : (∑ i, if y i = x 0 then (1 : K) else 0) = 0 := Finset.sum_eq_zero fun i _ => if_neg (hne i)
  simp only [g, hy, sub_zero] at h0
  rw [Finset.sum_boole] at h0
  refine h _ ?_ ?_ h0
  · exact Finset.card_pos.2 ⟨0, by simp⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open Matrix Polynomial

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {K : Type} [Field K]

theorem ch2 (A : Matrix (Fin 2) (Fin 2) K) : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem trace_pow_add_two₂ (A : Matrix (Fin 2) (Fin 2) K) (m : ℕ) :
    (A ^ (m + 2)).trace = A.trace * (A ^ (m + 1)).trace - A.det * (A ^ m).trace := by
  have : A ^ (m + 2) = A.trace • A ^ (m + 1) - A.det • A ^ m := by
    rw [pow_add, sq, ch2, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
  rw [this, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

theorem tr0 (A : Matrix (Fin 2) (Fin 2) K) : (A ^ 0).trace = 2 := by
  rw [pow_zero, trace_one]; simp

theorem eq_two_mul_and_eq_two_and_eq_one_of_powerSums (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b e t : K) (ht0 : t ≠ 0) (ht : t ^ 2 = 1 → t = 1)
    (E1 : a + b = 2 * t + 2) (E2 : (a ^ 2 - 2 * t ^ 2) + (b ^ 2 - 2 * e) = 2 * t ^ 2 + 2)
    (E3 : (a * (a ^ 2 - 2 * t ^ 2) - t ^ 2 * a) + (b * (b ^ 2 - 2 * e) - e * b) = 2 * t ^ 3 + 2)
    (E4 : (a * (a * (a ^ 2 - 2 * t ^ 2) - t ^ 2 * a) - t ^ 2 * (a ^ 2 - 2 * t ^ 2)) +
      (b * (b * (b ^ 2 - 2 * e) - e * b) - e * (b ^ 2 - 2 * e)) = 2 * t ^ 4 + 2) :
    a = 2 * t ∧ b = 2 ∧ e = 1 := by
  have S2 : a * b + t ^ 2 + e = t ^ 2 + 4 * t + 1 := by
    have : (2 : K) * (a * b + t ^ 2 + e - (t ^ 2 + 4 * t + 1)) = 0 := by
      linear_combination (a + b + 2 * t + 2) * E1 - E2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · linear_combination h
  have S3 : a * e + b * t ^ 2 = 2 * t ^ 2 + 2 * t := by
    have : (3 : K) * (a * e + b * t ^ 2 - (2 * t ^ 2 + 2 * t)) = 0 := by
      linear_combination (a + b) * S2 + (t ^ 2 + 4 * t + 1) * E1 - (a + b) * E2 - (2 * t ^ 2 + 2) * E1 + E3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h3
    · linear_combination h
  have S4 : t ^ 2 * e = t ^ 2 := by
    have : (2 : K) * (2 * (t ^ 2 * e - t ^ 2)) = 0 := by
      linear_combination (a + b) * S3 + (2 * t ^ 2 + 2 * t) * E1 - (a ^ 2 - 2 * t ^ 2 + b ^ 2 - 2 * e) * S2 -
        (t ^ 2 + 4 * t + 1) * E2 + (a + b) * E3 + (2 * t ^ 3 + 2) * E1 - E4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2
    · linear_combination h
  have he : e = 1 := by
    have : t ^ 2 * (e - 1) = 0 := by linear_combination S4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) ht0
    · linear_combination h
  subst he
  by_cases h1 : t ^ 2 = 1
  · have t1 := ht h1
    subst t1
    have : (a - 2) ^ 2 = 0 := by linear_combination a * E1 - S2
    have ha := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact ⟨by linear_combination ha, by linear_combination E1 - ha, rfl⟩
  · have : (a - 2 * t) * (1 - t ^ 2) = 0 := by linear_combination S3 - t ^ 2 * E1
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨by linear_combination h, by linear_combination E1 - h, rfl⟩
    · exact absurd (by linear_combination -h) h1

theorem pw (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (A B : Matrix (Fin 2) (Fin 2) K) (t : K) (ht0 : t ≠ 0)
    (ht : t ^ 2 = 1 → t = 1) (hd : A.det = t ^ 2)
    (hp : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (A ^ m).trace + (B ^ m).trace = 2 * t ^ m + 2) :
    A.trace = 2 * t ∧ B.trace = 2 ∧ B.det = 1 := by
  have q2 : ∀ X : Matrix (Fin 2) (Fin 2) K, (X ^ 2).trace = X.trace ^ 2 - 2 * X.det := fun X => by
    have := trace_pow_add_two₂ X 0; simp only [zero_add, pow_one] at this; rw [this, tr0]; ring
  have q3 : ∀ X : Matrix (Fin 2) (Fin 2) K,
      (X ^ 3).trace = X.trace * (X.trace ^ 2 - 2 * X.det) - X.det * X.trace := fun X => by
    have := trace_pow_add_two₂ X 1; simp only [pow_one] at this; rw [this, q2]
  have q4 : ∀ X : Matrix (Fin 2) (Fin 2) K, (X ^ 4).trace =
      X.trace * (X.trace * (X.trace ^ 2 - 2 * X.det) - X.det * X.trace) - X.det * (X.trace ^ 2 - 2 * X.det) :=
    fun X => by have := trace_pow_add_two₂ X 2; rw [this, q3, q2]
  have e1 := hp 1 le_rfl (by norm_num)
  have e2 := hp 2 (by norm_num) (by norm_num)
  have e3 := hp 3 (by norm_num) (by norm_num)
  have e4 := hp 4 (by norm_num) (by norm_num)
  simp only [pow_one] at e1
  rw [q2, q2, hd] at e2
  rw [q3, q3, hd] at e3
  rw [q4, q4, hd] at e4
  exact eq_two_mul_and_eq_two_and_eq_one_of_powerSums h2 h3 _ _ _ t ht0 ht (by linear_combination e1) (by linear_combination e2)
    (by linear_combination e3) (by linear_combination e4)

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open Matrix Polynomial

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {K : Type} [Field K]

theorem isRoot_charpoly_fin_two_iff (A : Matrix (Fin 2) (Fin 2) K) (x : K) : A.charpoly.IsRoot x ↔ x ^ 2 - A.trace * x + A.det = 0 := by
  rw [charpoly_fin_two]; simp [Polynomial.IsRoot]

theorem tri (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) K, P * Q = 1 ∧ Q * P = 1 ∧ ∀ i, P i 0 = v i := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h => hv (by ext i; fin_cases i <;> simp [h0, h])
    refine ⟨!![v 0, 1; v 1, 0], !![0, (v 1)⁻¹; 1, -(v 0) * (v 1)⁻¹], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    · intro i; fin_cases i <;> simp
  · refine ⟨!![v 0, 0; v 1, 1], !![(v 0)⁻¹, 0; -(v 1) * (v 0)⁻¹, 1], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
    · intro i; fin_cases i <;> simp

theorem conj_tri {P Q A : Matrix (Fin 2) (Fin 2) K} (hQP : Q * P = 1) (v : Fin 2 → K) (hPv : ∀ i, P i 0 = v i)
    (c : K) (hA : A *ᵥ v = c • v) : (Q * A * P) 1 0 = 0 ∧ (Q * A * P) 0 0 = c := by
  have hPe : P *ᵥ Pi.single 0 1 = v := by
    ext i; simp [mulVec, dotProduct, Pi.single_apply, hPv]
  have key : (Q * A * P) *ᵥ Pi.single 0 1 = c • Pi.single 0 1 := by
    rw [← mulVec_mulVec, hPe, ← mulVec_mulVec, hA, mulVec_smul, ← hPe, mulVec_mulVec, hQP, one_mulVec]
  have h1 := congrFun key 1
  have h0 := congrFun key 0
  simp [mulVec, dotProduct, Pi.single_apply] at h1 h0
  exact ⟨h1, h0⟩

theorem chars {Γ : Type} [Monoid Γ] (M : Submonoid Γ) (R : Γ → Matrix (Fin 2) (Fin 2) K)
    (hR : ∀ g ∈ M, ∀ h ∈ M, R (g * h) = R g * R h) (hR1 : R 1 = 1) (v : Fin 2 → K) (hv : v ≠ 0)
    (hst : ∀ g ∈ M, ∃ c : K, R g *ᵥ v = c • v) :
    ∃ l1 l2 : M →* K, (∀ g : M, (R g).trace = l1 g + l2 g) ∧
      (∀ g : M, (R g).charpoly.IsRoot (l1 g) ∧ (R g).charpoly.IsRoot (l2 g)) ∧
      ∀ g : M, ∀ c : K, R g *ᵥ v = c • v → l1 g = c := by
  obtain ⟨P, Q, hPQ, hQP, hPv⟩ := tri v hv
  let T : Γ → Matrix (Fin 2) (Fin 2) K := fun g => Q * R g * P
  have hT : ∀ g ∈ M, T g 1 0 = 0 := fun g hg => by
    obtain ⟨c, hc⟩ := hst g hg; exact (conj_tri hQP v hPv c hc).1
  have hTm : ∀ g ∈ M, ∀ h ∈ M, T (g * h) = T g * T h := fun g hg h hh => by
    simp only [T, hR g hg h hh]
    rw [show Q * R g * P * (Q * R h * P) = Q * R g * (P * Q) * R h * P by simp only [Matrix.mul_assoc], hPQ,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hT1 : T 1 = 1 := by simp only [T, hR1, Matrix.mul_one, hQP]
  have htr : ∀ g, (T g).trace = (R g).trace := fun g => by
    simp only [T]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hdt : ∀ g, (T g).det = (R g).det := fun g => by
    simp only [T, det_mul]; rw [mul_comm Q.det, mul_assoc, ← det_mul, hQP, det_one, mul_one]
  have m00 : ∀ g h : M, T ((g * h : M) : Γ) 0 0 = T g 0 0 * T h 0 0 := fun g h => by
    rw [Submonoid.coe_mul, hTm _ g.2 _ h.2]; simp [Matrix.mul_apply, Fin.sum_univ_two, hT h h.2]
  have m11 : ∀ g h : M, T ((g * h : M) : Γ) 1 1 = T g 1 1 * T h 1 1 := fun g h => by
    rw [Submonoid.coe_mul, hTm _ g.2 _ h.2]; simp [Matrix.mul_apply, Fin.sum_univ_two, hT g g.2]
  refine ⟨⟨⟨fun g => T g 0 0, by simp [hT1]⟩, m00⟩, ⟨⟨fun g => T g 1 1, by simp [hT1]⟩, m11⟩, ?_, ?_, ?_⟩
  · intro g; show (R g).trace = T g 0 0 + T g 1 1; rw [← htr, trace_fin_two]
  · intro g
    show (R g).charpoly.IsRoot (T g 0 0) ∧ (R g).charpoly.IsRoot (T g 1 1)
    rw [isRoot_charpoly_fin_two_iff, isRoot_charpoly_fin_two_iff, ← htr, ← hdt, trace_fin_two, det_fin_two, hT g g.2]
    constructor <;> ring
  · intro g c hc; exact (conj_tri hQP v hPv c hc).2

theorem eig [IsAlgClosed K] (A : Matrix (Fin 2) (Fin 2) K) : ∃ v : Fin 2 → K, v ≠ 0 ∧ ∃ c : K, A *ᵥ v = c • v := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root A.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  rw [isRoot_charpoly_fin_two_iff, trace_fin_two, det_fin_two] at hα
  have hd : (α • (1 : Matrix (Fin 2) (Fin 2) K) - A).det = 0 := by
    rw [det_fin_two]; simp; linear_combination hα
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨v, hv, α, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open Matrix Polynomial

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {K : Type} [Field K]

theorem hom_one {Γ : Type} [Group Γ] (H : Subgroup Γ) (θ : Γ → K) (hθ : ∀ g ∈ H, ∀ h ∈ H, θ (g * h) = θ g * θ h)
    (hθ0 : ∀ g ∈ H, θ g ≠ 0) : θ 1 = 1 := by
  have e1 := hθ 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e1
  exact mul_left_cancel₀ (hθ0 1 (one_mem _)) (e1.symm.trans (mul_one _).symm)

theorem line [IsAlgClosed K] {Γ : Type} [Group Γ] (H I : Subgroup Γ) (hIH : I ≤ H) (φ : Γ) (hφ : φ ∈ H)
    (hnor : ∀ i ∈ I, φ⁻¹ * i * φ ∈ I) (R : Γ → Matrix (Fin 2) (Fin 2) K)
    (hR : ∀ g ∈ H, ∀ h ∈ H, R (g * h) = R g * R h) (θ : Γ → K) (hθ : ∀ g ∈ H, ∀ h ∈ H, θ (g * h) = θ g * θ h)
    (hθ0 : ∀ g ∈ H, θ g ≠ 0) (htr : ∀ i ∈ I, (R i).trace = 2 * θ i) (hdt : ∀ i ∈ I, (R i).det = θ i ^ 2) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ (∀ i ∈ I, R i *ᵥ v = θ i • v) ∧ ∃ c : K, R φ *ᵥ v = c • v := by
  have hφi : φ⁻¹ ∈ H := inv_mem hφ
  have hθc : ∀ i ∈ I, θ (φ⁻¹ * i * φ) = θ i := by
    intro i hi
    have hiH := hIH hi
    have h1 : θ φ⁻¹ * θ φ = 1 := by
      rw [← hθ _ hφi _ hφ, inv_mul_cancel]; exact hom_one H θ hθ hθ0
    rw [hθ _ (mul_mem hφi hiH) _ hφ, hθ _ hφi _ hiH]
    linear_combination θ i * h1
  by_cases hall : ∃ i ∈ I, (θ i)⁻¹ • R i ≠ 1
  · obtain ⟨i₁, hi₁, hne⟩ := hall
    let S : Set (Matrix (Fin 2) (Fin 2) K) := {A | ∃ i ∈ I, A = (θ i)⁻¹ • R i}
    have hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S := by
      rintro A ⟨i, hi, rfl⟩ B ⟨j, hj, rfl⟩
      refine ⟨i * j, mul_mem hi hj, ?_⟩
      rw [hR _ (hIH hi) _ (hIH hj), hθ _ (hIH hi) _ (hIH hj), mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have htr1 : ∀ A ∈ S, A.trace = 2 := by
      rintro A ⟨i, hi, rfl⟩
      rw [trace_smul, htr i hi, smul_eq_mul]; field_simp [hθ0 i (hIH hi)]
    have hdt1 : ∀ A ∈ S, A.det = 1 := by
      rintro A ⟨i, hi, rfl⟩
      rw [det_smul, hdt i hi]; simp; field_simp [hθ0 i (hIH hi)]
    obtain ⟨v, hv, hfix, huniq⟩ := exists_fixed_line_of_unipotent S hmul htr1 hdt1 _ ⟨i₁, hi₁, rfl⟩ hne
    have hRi : ∀ i ∈ I, R i *ᵥ v = θ i • v := fun i hi => by
      have h := hfix _ ⟨i, hi, rfl⟩
      rw [smul_mulVec] at h
      calc R i *ᵥ v = θ i • ((θ i)⁻¹ • (R i *ᵥ v)) := by
            rw [smul_smul, mul_inv_cancel₀ (hθ0 i (hIH hi)), one_smul]
        _ = θ i • v := by rw [h]
    refine ⟨v, hv, hRi, huniq _ ?_⟩
    have hj := hnor i₁ hi₁
    have e : R i₁ * R φ = R φ * R (φ⁻¹ * i₁ * φ) := by
      rw [← hR _ (hIH hi₁) _ hφ, ← hR _ hφ _ (hIH hj)]; congr 1; group
    rw [smul_mulVec, mulVec_mulVec, e, ← mulVec_mulVec, hRi _ hj, mulVec_smul, hθc i₁ hi₁, smul_smul,
      inv_mul_cancel₀ (hθ0 _ (hIH hi₁)), one_smul]
  · simp only [not_exists, not_and, not_not] at hall
    obtain ⟨v, hv, c, hc⟩ := eig (R φ)
    refine ⟨v, hv, fun i hi => ?_, c, hc⟩
    have e : R i = θ i • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← hall i hi, smul_smul, mul_inv_cancel₀ (hθ0 i (hIH hi)), one_smul]
    rw [e, smul_mulVec, one_mulVec]

theorem stab {Γ : Type} [Group Γ] (H I : Subgroup Γ) (φ : Γ) (hsub : ∀ g ∈ Submonoid.closure (insert φ (I : Set Γ)), g ∈ H)
    (T : Γ → Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) (τ : Γ → K) (hT : ∀ g ∈ H, ∀ h ∈ H, T (g * h) = T g * T h)
    (hT1 : T 1 = 1) (hI : ∀ i ∈ I, T i *ᵥ u = τ i • u) (hφ : ∃ c : K, T φ *ᵥ u = c • u) :
    ∀ g ∈ Submonoid.closure (insert φ (I : Set Γ)), ∃ c : K, T g *ᵥ u = c • u := by
  intro g hg
  induction hg using Submonoid.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact hφ
    · exact ⟨τ y, hI y hy⟩
  | one => exact ⟨1, by rw [hT1, one_mulVec, one_smul]⟩
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨b, hb⟩ := ihz
    exact ⟨b * a, by rw [hT _ (hsub y hy) _ (hsub z hz), ← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul]⟩

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open Matrix Polynomial

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {K : Type} [Field K]

theorem hom_pow {Γ A : Type} [Monoid Γ] [Monoid A] (H : Submonoid Γ) (R : Γ → A)
    (hR : ∀ g ∈ H, ∀ h ∈ H, R (g * h) = R g * R h) (hR1 : R 1 = 1) (i : Γ) (hi : i ∈ H) (m : ℕ) :
    R (i ^ m) = R i ^ m := by
  induction m with
  | zero => simp [hR1]
  | succ m ih => rw [pow_succ, hR _ (pow_mem hi m) _ hi, ih, pow_succ]

theorem res_main [IsAlgClosed K] (hK : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (m : K) ≠ 0) {Γ : Type} [Group Γ]
    (H I : Subgroup Γ) (hIH : I ≤ H) (φ : Γ) (hφ : φ ∈ H) (hnor : ∀ i ∈ I, φ⁻¹ * i * φ ∈ I)
    (R S : Γ → Matrix (Fin 2) (Fin 2) K) (hR : ∀ g ∈ H, ∀ h ∈ H, R (g * h) = R g * R h)
    (hS : ∀ g ∈ H, ∀ h ∈ H, S (g * h) = S g * S h) (hR1 : R 1 = 1) (hS1 : S 1 = 1)
    (θ : Γ → K) (hθ : ∀ g ∈ H, ∀ h ∈ H, θ (g * h) = θ g * θ h) (hθ0 : ∀ g ∈ H, θ g ≠ 0)
    (hθ2 : ∀ i ∈ I, θ i ^ 2 = 1 → θ i = 1) (i₀ : Γ) (hi₀ : i₀ ∈ I) (hθi₀ : θ i₀ ≠ 1)
    (hdet : ∀ i ∈ I, (R i).det = θ i ^ 2) (x : Fin 4 → Γ → K)
    (hxm : ∀ k, ∀ g ∈ Submonoid.closure (insert φ (I : Set Γ)), ∀ h ∈ Submonoid.closure (insert φ (I : Set Γ)),
      x k (g * h) = x k g * x k h) (hx1 : ∀ k, x k 1 = 1)
    (hxI : ∀ i ∈ I, x 0 i = θ i ∧ x 1 i = θ i ∧ x 2 i = 1 ∧ x 3 i = 1)
    (htr : ∀ g ∈ Submonoid.closure (insert φ (I : Set Γ)), ∑ k, x k g = (R g).trace + (S g).trace) :
    ∀ i ∈ I, (R (φ * i)).charpoly.IsRoot (x 0 φ * θ i) := by
  have hMH : ∀ g ∈ Submonoid.closure (insert φ (I : Set Γ)), g ∈ H := fun g hg =>
    (Submonoid.closure_le (S := H.toSubmonoid)).2 (by
      intro y hy
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact hφ
      · exact hIH hy) hg
  have hIM : ∀ i ∈ I, i ∈ Submonoid.closure (insert φ (I : Set Γ)) := fun i hi =>
    Submonoid.subset_closure (Set.mem_insert_of_mem _ hi)
  have hφM : φ ∈ Submonoid.closure (insert φ (I : Set Γ)) := Submonoid.subset_closure (Set.mem_insert _ _)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast hK 2 (by norm_num) (by norm_num)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hK 3 (by norm_num) (by norm_num)
  have st1 : ∀ i ∈ I, (R i).trace = 2 * θ i ∧ (S i).trace = 2 ∧ (S i).det = 1 := by
    intro i hi
    refine pw h2 h3 (R i) (S i) (θ i) (hθ0 i (hIH hi)) (hθ2 i hi) (hdet i hi) fun m _ _ => ?_
    have h := htr (i ^ m) (pow_mem (hIM i hi) m)
    rw [hom_pow H.toSubmonoid R hR hR1 i (hIH hi), hom_pow H.toSubmonoid S hS hS1 i (hIH hi), Fin.sum_univ_four,
      hom_pow _ (x 0) (hxm 0) (hx1 0) i (hIM i hi), hom_pow _ (x 1) (hxm 1) (hx1 1) i (hIM i hi),
      hom_pow _ (x 2) (hxm 2) (hx1 2) i (hIM i hi), hom_pow _ (x 3) (hxm 3) (hx1 3) i (hIM i hi),
      (hxI i hi).1, (hxI i hi).2.1, (hxI i hi).2.2.1, (hxI i hi).2.2.2, one_pow] at h
    linear_combination -h
  obtain ⟨v, hv, hvI, c, hc⟩ := line H I hIH φ hφ hnor R hR θ hθ hθ0 (fun i hi => (st1 i hi).1) hdet
  obtain ⟨w, hw, hwI, d, hd⟩ := line H I hIH φ hφ hnor S hS (fun _ => 1) (fun _ _ _ _ => (mul_one 1).symm)
    (fun _ _ => one_ne_zero) (fun i hi => by rw [(st1 i hi).2.1]; ring) (fun i hi => by rw [(st1 i hi).2.2]; ring)
  obtain ⟨l1, l2, hl, hlr, -⟩ := chars (Submonoid.closure (insert φ (I : Set Γ))) R
    (fun g hg h hh => hR _ (hMH g hg) _ (hMH h hh)) hR1 v hv (stab H I φ hMH R v θ hR hR1 hvI ⟨c, hc⟩)
  obtain ⟨m1, m2, hm, -, hm1⟩ := chars (Submonoid.closure (insert φ (I : Set Γ))) S
    (fun g hg h hh => hS _ (hMH g hg) _ (hMH h hh)) hS1 w hw (stab H I φ hMH S w _ hS hS1 hwI ⟨d, hd⟩)
  let xx : Fin 4 → (Submonoid.closure (insert φ (I : Set Γ)) →* K) := fun k =>
    ⟨⟨fun g => x k g, hx1 k⟩, fun g h => hxm k _ g.2 _ h.2⟩
  obtain ⟨j, hj⟩ := dedekind_exists_eq_of_sum_four_characters_eq hK xx ![l1, l2, m1, m2] (fun g => by
    have h := htr g g.2
    rw [Fin.sum_univ_four, hl g, hm g] at h
    simp only [Fin.sum_univ_four, xx, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    linear_combination h)
  let g0 : Submonoid.closure (insert φ (I : Set Γ)) := ⟨i₀, hIM i₀ hi₀⟩
  have hx0 : xx 0 g0 = θ i₀ := (hxI i₀ hi₀).1
  have m1g : m1 g0 = 1 := hm1 g0 1 (by simpa using hwI i₀ hi₀)
  have m2g : m2 g0 = 1 := by
    have h := hm g0
    change (S i₀).trace = m1 g0 + m2 g0 at h
    rw [(st1 i₀ hi₀).2.1, m1g] at h
    linear_combination -h
  intro i hi
  let gi : Submonoid.closure (insert φ (I : Set Γ)) := ⟨φ * i, mul_mem hφM (hIM i hi)⟩
  have hxg : xx 0 gi = x 0 φ * θ i := by
    change x 0 (φ * i) = _
    rw [hxm 0 _ hφM _ (hIM i hi), (hxI i hi).1]
  fin_cases j
  · simp at hj
    have h := (hlr gi).1
    rw [hj, hxg] at h
    exact h
  · simp at hj
    have h := (hlr gi).2
    rw [hj, hxg] at h
    exact h
  · simp at hj
    exact absurd (hx0.symm.trans (by rw [← hj]; exact m1g)) hθi₀
  · simp at hj
    exact absurd (hx0.symm.trans (by rw [← hj]; exact m2g)) hθi₀

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem val_twist_eq_smul {A : Type} [CommRing A] (θ : G → Aˣ) (ρ : Rep n A) (g : G) :
    (twistAux₂ θ ρ g).val = (θ g : A) • (ρ g).val := rfl

theorem trace_twist_eq_mul {A : Type} [CommRing A] (θ : G → Aˣ) (ρ : Rep n A) (g : G) :
    (twistAux₂ θ ρ g).val.trace = (θ g : A) * (ρ g).val.trace := by
  rw [val_twist_eq_smul, Matrix.trace_smul, smul_eq_mul]

theorem tr_sq2 {A : Type} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A) :
    (M * M).trace = M.trace ^ 2 - 2 * M.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem one_of_hom {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (left_eq_mul.1 this)

def residualTwist (T : CompleteNoetherianLocalAlgebra E) (χ : G → T.Rˣ) (ρb : Rep n (kl l)) : Rep n (kl l) :=
  twistAux₂ (fun g => Units.map (LocalLiftingRing.A.rr T).toMonoidHom (χ g)) ρb

theorem isResidue_iff_residueMap_eq {T : CompleteNoetherianLocalAlgebra E} {a : T.R} {x : kl l} : Rsd T a x ↔ LocalLiftingRing.A.rr T a = x := by
  constructor
  · rintro ⟨o, h1, h2⟩; rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]
  · intro h
    obtain ⟨o, ho⟩ := T.res a
    exact ⟨o, ho, ((LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 ho).symm.trans h⟩

theorem isHom_twist₂ {A : Type} [CommRing A] {H : Subgroup G} {χ : G → Aˣ} {ρ : Rep n A} (hχ : IsHom H χ)
    (hρ : IsHom H ρ) : IsHom H (twistAux₂ χ ρ) := fun x hx y hy => Units.ext (by
  simp only [val_twist_eq_smul, Units.val_mul, hρ x hx y hy, hχ x hx y hy]
  rw [smul_mul_smul_comm])

theorem isLift_twist₂ {T : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep n (kl l)} {ρ : Rep n T.R}
    (hρ : IsLift E H ρb (maximalIdeal T.R) ρ) {χ : G → T.Rˣ} (hχ : IsHom H χ) (lχ : LcOn H χ) :
    IsLift E H (residualTwist T χ ρb) (maximalIdeal T.R) (twistAux₂ χ ρ) := by
  obtain ⟨N, fN, hN⟩ := lχ
  have h1 := one_of_hom hχ
  refine ⟨isHom_twist₂ hχ hρ.hom, fun k => ?_, fun g hg i j => ?_⟩
  · obtain ⟨U, hU, b⟩ := hρ.cont k
    refine ⟨U ∩ (Gal N : Set G), Filter.inter_mem hU ((isOpen_Gal N).mem_nhds (Gal N).one_mem),
      fun g x y i j => ?_⟩
    have e : χ g = 1 := by
      have := hN 1 H.one_mem g y x.2
      rwa [one_mul, h1] at this
    have : (twistAux₂ χ ρ g).val = (ρ g).val := by rw [val_twist_eq_smul, e, Units.val_one, one_smul]
    rw [this]; exact b g x.1 y i j
  · obtain ⟨o, h1, h2⟩ := hρ.red g hg i j
    obtain ⟨o', h3⟩ := T.res (χ g : T.R)
    refine ⟨o' * o, ?_, ?_⟩
    · have e : (twistAux₂ χ ρ g).val i j - algebraMap _ T.R (o' * o) =
          (χ g : T.R) * ((ρ g).val i j - algebraMap _ _ o) + ((χ g : T.R) - algebraMap _ _ o') * algebraMap _ _ o := by
        simp only [val_twist_eq_smul, Matrix.smul_apply, smul_eq_mul, map_mul]; ring
      rw [e]; exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_right _ _ h3)
    · rw [map_mul, h2]
      simp only [residualTwist, val_twist_eq_smul, Matrix.smul_apply, smul_eq_mul, Units.coe_map, MonoidHom.coe_coe,
        RingHom.toMonoidHom_eq_coe]
      rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h3]

theorem lift_conj {T : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep n (kl l)} {ρ : Rep n T.R}
    (hρ : IsLift E H ρb (maximalIdeal T.R) ρ) {s : G} (hs : ∀ g ∈ H, s * g * s⁻¹ ∈ H) :
    IsLift E H (fun g => ρb (s * g * s⁻¹)) (maximalIdeal T.R) (fun g => ρ (s * g * s⁻¹)) := by
  refine ⟨fun x hx y hy => ?_, fun k => ?_, fun g hg => hρ.red _ (hs g hg)⟩
  · have e : s * (x * y) * s⁻¹ = (s * x * s⁻¹) * (s * y * s⁻¹) := by group
    show ρ (s * (x * y) * s⁻¹) = ρ (s * x * s⁻¹) * ρ (s * y * s⁻¹)
    rw [e]; exact hρ.hom _ (hs x hx) _ (hs y hy)
  · obtain ⟨U, hU, b⟩ := hρ.cont k
    have hc : Continuous fun g : G => s * g * s⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
    refine ⟨(fun g => s * g * s⁻¹) ⁻¹' U, hc.continuousAt.preimage_mem_nhds (by simpa using hU),
      fun g x y => b _ x (hs g y)⟩

theorem irr_twist₂ {A : Type} [Field A] {H : Subgroup G} {r : Rep n A} (h : Irr H r) (χ : G → Aˣ) :
    Irr H (twistAux₂ χ r) := by
  intro V hV
  refine h V fun g hg v hv => ?_
  have key : (r g).val *ᵥ v = (((χ g)⁻¹ : Aˣ) : A) • ((twistAux₂ χ r g).val *ᵥ v) := by
    rw [val_twist_eq_smul]
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [key]
  exact V.smul_mem _ (hV g hg v hv)

theorem irr_conj {A : Type} [Field A] {H : Subgroup G} {r : Rep n A} (h : Irr H r) {s : G}
    (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) : Irr H (fun g => r (s * g * s⁻¹)) := by
  intro V hV
  refine h V fun g hg v hv => ?_
  have := hV _ (hs g hg) v hv
  have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
  simp only [e] at this
  exact this

theorem exists_residue_eq_of_coeffField_le {E' : Cf l} (h : E ≤ E') (o : OE E) : ∃ o' : OE E', rs E' o' = rs E o :=
  ⟨⟨o, h o.2.1, o.2.2⟩, rfl⟩

theorem over_residualTwist {E' : Cf l} (hle : E ≤ E') {H : Subgroup G} {ρb : Rep n (kl l)} (hO : Over E H ρb)
    (T : CompleteNoetherianLocalAlgebra E') {χ : G → T.Rˣ} (hχ : IsHom H χ) (lχ : LcOn H χ) : Over E' H (residualTwist T χ ρb) := by
  obtain ⟨hh, ⟨N, fN, hN⟩, hr⟩ := hO
  have lb : LcOn H ρb := ⟨N, fN, fun g hg u hu hu' => by rw [hh g hg u hu, hN u hu hu', mul_one]⟩
  have hom : IsHom H (residualTwist T χ ρb) :=
    isHom_twist₂ (fun x hx y hy => by simp only [hχ x hx y hy, map_mul]) hh
  obtain ⟨M, fM, hM⟩ := LocalGlobalTorsion.LocallyConstantGluing₂.lcMap (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair lχ lb)
    fun p => (Units.map (LocalLiftingRing.A.rr T).toMonoidHom p.1 • p.2 : GL (Fin n) (kl l))
  have h1 : residualTwist T χ ρb 1 = 1 := one_of_hom hom
  refine ⟨hom, ⟨M, fM, fun g hg hg' => ?_⟩, fun g hg i j => ?_⟩
  · have := hM 1 H.one_mem g hg hg'
    rw [one_mul] at this
    exact this.trans h1
  · obtain ⟨o₁, h₁⟩ := T.res (χ g : T.R)
    obtain ⟨o₂, h₂⟩ := hr g hg i j
    obtain ⟨o₃, h₃⟩ := exists_residue_eq_of_coeffField_le hle o₂
    refine ⟨o₁ * o₃, ?_⟩
    simp only [residualTwist, val_twist_eq_smul, Matrix.smul_apply, smul_eq_mul, Units.coe_map, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe, map_mul]
    rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h₁, h₃, h₂]

variable {F : Fld} [NumberField F] [IsCMField F]

theorem dens_all (hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) (S : Finset (Pl F)) {A : Type} {f : G → A} (hf : LcOn (Gal F) f)
    (p : A → Prop) (h : ∀ w ∉ S, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → p (f φ⁻¹)) :
    ∀ g ∈ Gal F, p (f g) := by
  intro g hg
  let fr : Pl F × Ideal Zb × G → G := fun i => i.2.2⁻¹
  let s : Set (Pl F × Ideal Zb × G) := {i | i.1 ∉ S ∧ cP (E := F) i.1 ≠ i.1 ∧ TameTaylorWilesSystems.Ov i.1 i.2.1 ∧ IsFrob F i.2.1 i.2.2}
  have d : Dns (Gal F) fr s := by
    refine ⟨fun i hi => inv_mem hi.2.2.2.1, (GeometricFrobeniusDensity.dens hcm S).trans (closure_mono ?_)⟩
    rintro _ ⟨w, P, φ, h1, h2, h3, h4, rfl⟩
    exact ⟨(w, P, φ), ⟨h1, h2, h3, h4⟩, rfl⟩
  obtain ⟨i, hi, e⟩ := LocalGlobalTorsion.LocallyConstantGluing₂.dnsPt d hf hg
  rw [← e]
  exact h i.1 hi.1 hi.2.1 i.2.1 i.2.2 hi.2.2.1 hi.2.2.2

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {l : ℕ} [Fact l.Prime] {E' : Cf l}

abbrev matrixResidueMap (T : CompleteNoetherianLocalAlgebra E') : Matrix (Fin 2) (Fin 2) T.R →+* Matrix (Fin 2) (Fin 2) (kl l) := (LocalLiftingRing.A.rr T).mapMatrix

theorem trace_matrixResidueMap (T : CompleteNoetherianLocalAlgebra E') (A : Matrix (Fin 2) (Fin 2) T.R) : (matrixResidueMap T A).trace = LocalLiftingRing.A.rr T A.trace := by
  simp [Matrix.trace, matrixResidueMap]

theorem matrixResidueMap_eq_of_isLift {H : Subgroup G} {ρb : Rep 2 (kl l)} {T : CompleteNoetherianLocalAlgebra E'} {ρ : Rep 2 T.R}
    (h : IsLift E' H ρb (maximalIdeal T.R) ρ) {g : G} (hg : g ∈ H) : matrixResidueMap T (ρ g).val = (ρb g).val := by
  ext i j
  obtain ⟨o, h1, h2⟩ := h.red g hg i j
  have : LocalLiftingRing.A.rr T ((ρ g).val i j) = (ρb g).val i j := TwistedTraceFamily.isResidue_iff_residueMap_eq.1 ⟨o, h1, h2⟩
  simpa [matrixResidueMap] using this

theorem matrixResidueMap_twist {T : CompleteNoetherianLocalAlgebra E'} {Θ : G → T.Rˣ} {ρ : Rep 2 T.R} {g : G} :
    matrixResidueMap T (twistAux₂ Θ ρ g).val = LocalLiftingRing.A.rr T (Θ g : T.R) • matrixResidueMap T (ρ g).val := by
  ext i j; simp [matrixResidueMap, TwistedTraceFamily.val_twist_eq_smul, Matrix.smul_apply, map_mul]

theorem natCast_residueField_ne_zero_of_le_four (hl : 4 < l) (E' : Cf l) : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (m : kl l) ≠ 0 := by
  intro m h1 h2 h0
  have := IwahoriTameCharacter₂.charP_kl' (l := l) E'
  have hd := (CharP.cast_eq_zero_iff (kl l) l m).1 h0
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem step_res (T : CompleteNoetherianLocalAlgebra E') (hl : 4 < l) (F : Fld) (Θ : G → T.Rˣ) (ρ S' : Rep 2 T.R) (ρb : Rep 2 (kl l)) (t : G → T.R)
    (hblk : Blk (Gal F) T t (twistAux₂ Θ ρ) S') (hΘ : IsHom (Gal F) Θ)
    (hlift : IsLift E' (Gal F) ρb (maximalIdeal T.R) ρ) (I : Subgroup G) (hIH : I ≤ Gal F) (φ : G) (hφ : φ ∈ Gal F)
    (hnor : ∀ i ∈ I, φ⁻¹ * i * φ ∈ I) (hdet : ∀ i ∈ I, (ρb i).val.det = 1) (i₀ : G) (hi₀ : i₀ ∈ I)
    (hθi₀ : LocalLiftingRing.A.rr T (Θ i₀ : T.R) ≠ 1)
    (hθ2 : ∀ i ∈ I, LocalLiftingRing.A.rr T (Θ i : T.R) ^ 2 = 1 → LocalLiftingRing.A.rr T (Θ i : T.R) = 1) (x : Fin 4 → G → kl l)
    (hx1 : ∀ k, x k 1 = 1)
    (hxm : ∀ k, ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ h ∈ Submonoid.closure (insert φ (I : Set G)),
      x k (g * h) = x k g * x k h)
    (hxI : ∀ i ∈ I, x 0 i = LocalLiftingRing.A.rr T (Θ i : T.R) ∧ x 1 i = LocalLiftingRing.A.rr T (Θ i : T.R) ∧ x 2 i = 1 ∧ x 3 i = 1)
    (htr : ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∑ k, x k g = LocalLiftingRing.A.rr T (t g))
    (u : kl l) (hu : x 0 φ = LocalLiftingRing.A.rr T (Θ φ : T.R) * u) :
    ∀ i ∈ I, (ρb (φ * i)).val.charpoly.IsRoot u := by
  have hMH : ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), g ∈ Gal F := fun g hg =>
    (Submonoid.closure_le (S := (Gal F).toSubmonoid)).2 (by
      intro y hy
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact hφ
      · exact hIH hy) hg
  have hRv : ∀ g ∈ Gal F, matrixResidueMap T (twistAux₂ Θ ρ g).val = LocalLiftingRing.A.rr T (Θ g : T.R) • (ρb g).val := fun g hg => by
    rw [matrixResidueMap_twist, matrixResidueMap_eq_of_isLift hlift hg]
  have hac : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have hθ0 : ∀ g, LocalLiftingRing.A.rr T (Θ g : T.R) ≠ 0 := fun g => ((Θ g).isUnit.map (LocalLiftingRing.A.rr T)).ne_zero
  have key := res_main (natCast_residueField_ne_zero_of_le_four hl E') (Gal F) I hIH φ hφ hnor (fun g => matrixResidueMap T (twistAux₂ Θ ρ g).val)
    (fun g => matrixResidueMap T (S' g).val)
    (fun g hg h hh => by
      show matrixResidueMap T (twistAux₂ Θ ρ (g * h)).val = _
      rw [hblk.h₁ g hg h hh, Units.val_mul, map_mul])
    (fun g hg h hh => by
      show matrixResidueMap T (S' (g * h)).val = _
      rw [hblk.h₂ g hg h hh, Units.val_mul, map_mul])
    (by show matrixResidueMap T (twistAux₂ Θ ρ 1).val = 1; rw [TwistedTraceFamily.one_of_hom hblk.h₁, Units.val_one, map_one])
    (by show matrixResidueMap T (S' 1).val = 1; rw [TwistedTraceFamily.one_of_hom hblk.h₂, Units.val_one, map_one])
    (fun g => LocalLiftingRing.A.rr T (Θ g : T.R))
    (fun g hg h hh => by
      show LocalLiftingRing.A.rr T (Θ (g * h) : T.R) = _
      rw [hΘ g hg h hh, Units.val_mul, map_mul])
    (fun g _ => hθ0 g) hθ2 i₀ hi₀ hθi₀
    (fun i hi => by
      show (matrixResidueMap T (twistAux₂ Θ ρ i).val).det = _
      rw [hRv i (hIH hi), Matrix.det_smul, hdet i hi]; simp)
    x hxm hx1 hxI
    (fun g hg => by
      show _ = (matrixResidueMap T (twistAux₂ Θ ρ g).val).trace + (matrixResidueMap T (S' g).val).trace
      rw [htr g hg, hblk.tr g (hMH g hg), map_add, trace_matrixResidueMap, trace_matrixResidueMap])
  intro i hi
  have hg := mul_mem hφ (hIH hi)
  have h : (matrixResidueMap T (twistAux₂ Θ ρ (φ * i)).val).charpoly.IsRoot (x 0 φ * LocalLiftingRing.A.rr T (Θ i : T.R)) := key i hi
  have e : LocalLiftingRing.A.rr T (Θ (φ * i) : T.R) = LocalLiftingRing.A.rr T (Θ φ : T.R) * LocalLiftingRing.A.rr T (Θ i : T.R) := by
    rw [hΘ φ hφ i (hIH hi), Units.val_mul, map_mul]
  rw [hRv _ hg, isRoot_charpoly_fin_two_iff, hu, Matrix.trace_smul, Matrix.det_smul, smul_eq_mul, e] at h
  simp only [Fintype.card_fin] at h
  rw [isRoot_charpoly_fin_two_iff]
  have h3 : (LocalLiftingRing.A.rr T (Θ φ : T.R) * LocalLiftingRing.A.rr T (Θ i : T.R)) ^ 2 *
      (u ^ 2 - (ρb (φ * i)).val.trace * u + (ρb (φ * i)).val.det) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 (mul_ne_zero (hθ0 _) (hθ0 _)))

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem res_inv (a : Ol l) (h : residue (Ol l) a = 1) :
    ∃ b : Ol l, (b : Ql l) = (a : Ql l)⁻¹ ∧ residue (Ol l) b = 1 := by
  have hu : IsUnit a := by
    by_contra hn
    have : residue (Ol l) a = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hn)
    rw [h] at this; exact one_ne_zero this
  obtain ⟨u, rfl⟩ := hu
  refine ⟨(u⁻¹ : (Ol l)ˣ), ?_, ?_⟩
  · apply eq_inv_of_mul_eq_one_left
    have h1 : ((u⁻¹ : (Ol l)ˣ) : Ol l) * (u : Ol l) = 1 := u.inv_mul
    exact congrArg (fun y : Ol l => (y : Ql l)) h1
  · have := congrArg (residue (Ol l)) u.inv_mul
    rw [map_mul, h, mul_one, map_one] at this
    exact this

theorem ch4_lo (θ : RC F (OE E')) (σ : D.S →+* Ol l) (w : Pl F) (κ : Fv w → Fv (cP (E := F) w)) (z : Fv w)
    (i : Fin 4) (hi : i = 0 ∨ i = 1) (hσ : ∀ k, residue (Ol l) (σ (D.d w k z)) = 1) :
    ∃ a : Ol l, (a : Ql l) = iwahoriCharacterGL4 D θ σ w κ i z ∧ residue (Ol l) a = rs E' (θ.loc w z : OE E') := by
  rcases hi with rfl | rfl
  · refine ⟨⟨_, (θ.loc w z : OE E').2.2⟩ * σ (D.d w 0 z), rfl, ?_⟩
    rw [map_mul, hσ, mul_one]; rfl
  · refine ⟨⟨_, (θ.loc w z : OE E').2.2⟩ * σ (D.d w 1 z), rfl, ?_⟩
    rw [map_mul, hσ, mul_one]; rfl

theorem ch4_hi (θ : RC F (OE E')) (σ : D.S →+* Ol l) (w : Pl F) (κ : Fv w → Fv (cP (E := F) w)) (z : Fv w)
    (i : Fin 4) (hi : i = 2 ∨ i = 3) (hθ : θ.loc _ (κ z) = 1)
    (hσ : ∀ k, residue (Ol l) (σ (D.d (cP (E := F) w) k (κ z))) = 1) :
    ∃ a : Ol l, (a : Ql l) = iwahoriCharacterGL4 D θ σ w κ i z ∧ residue (Ol l) a = 1 := by
  rcases hi with rfl | rfl
  · obtain ⟨b, hb, hb1⟩ := res_inv _ (hσ 1)
    refine ⟨b, ?_, hb1⟩
    show (b : Ql l) = (((θ.loc _ (κ z) : OE E') : Ql l) * σ (D.d _ 1 (κ z)))⁻¹
    rw [hθ, hb]; simp
  · obtain ⟨b, hb, hb1⟩ := res_inv _ (hσ 0)
    refine ⟨b, ?_, hb1⟩
    show (b : Ql l) = (((θ.loc _ (κ z) : OE E') : Ql l) * σ (D.d _ 0 (κ z)))⁻¹
    rw [hθ, hb]; simp

theorem loc_ne (θ : RC F (OE E')) (w : Pl F) (z : Fv w) : ((θ.loc w z : OE E') : Ql l) ≠ 0 := by
  intro h
  have h1 : (θ.loc w z : OE E') = 0 := Subtype.ext h
  exact (θ.loc w z).ne_zero h1

theorem fourCharacters_pairwise_ne_on_units (θ : RC F (OE E')) (σ : D.S →+* Ol l) (w : Pl F) (κ : Fv w ≃+* Fv (cP (E := F) w))
    (hκ : ∀ z, Valued.v (κ z) = Valued.v z) (hθc : ∀ y, y ≠ 0 → θ.loc (cP (E := F) w) y = 1)
    (hσ : ∀ (v : Pl F) k y, Valued.v y = 1 → residue (Ol l) (σ (D.d v k y)) = 1)
    (h01 : ∃ y, Valued.v y = 1 ∧ σ (D.d w 0 y) ≠ σ (D.d w 1 y))
    (h23 : ∃ y, Valued.v y = 1 ∧ σ (D.d (cP (E := F) w) 0 y) ≠ σ (D.d (cP (E := F) w) 1 y))
    (hc : ∃ y : Fv w, Valued.v y = 1 ∧ rs E' (θ.loc w y : OE E') ≠ 1) :
    ∀ i j, i ≠ j → ∃ z, Valued.v z = 1 ∧ iwahoriCharacterGL4 D θ σ w κ i z ≠ iwahoriCharacterGL4 D θ σ w κ j z := by
  have p01 : ∃ z, Valued.v z = 1 ∧ iwahoriCharacterGL4 D θ σ w κ 0 z ≠ iwahoriCharacterGL4 D θ σ w κ 1 z := by
    obtain ⟨y, hy, hne⟩ := h01
    refine ⟨y, hy, fun h => hne ?_⟩
    have h' : ((θ.loc w y : OE E') : Ql l) * σ (D.d w 0 y) = ((θ.loc w y : OE E') : Ql l) * σ (D.d w 1 y) := h
    exact Subtype.ext (mul_left_cancel₀ (loc_ne θ w y) h')
  have p23 : ∃ z, Valued.v z = 1 ∧ iwahoriCharacterGL4 D θ σ w κ 2 z ≠ iwahoriCharacterGL4 D θ σ w κ 3 z := by
    obtain ⟨y, hy, hne⟩ := h23
    have hz : κ (κ.symm y) = y := κ.apply_symm_apply y
    refine ⟨κ.symm y, by rw [← hκ, hz, hy], fun h => hne ?_⟩
    have h' : (((θ.loc _ (κ (κ.symm y)) : OE E') : Ql l) * σ (D.d _ 1 (κ (κ.symm y))))⁻¹ =
        (((θ.loc _ (κ (κ.symm y)) : OE E') : Ql l) * σ (D.d _ 0 (κ (κ.symm y))))⁻¹ := h
    rw [hz] at h'
    exact (Subtype.ext (mul_left_cancel₀ (loc_ne θ _ y) (inv_injective h'))).symm
  obtain ⟨y, hy, hne⟩ := hc
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have hκy : Valued.v (κ y) = 1 := by rw [hκ, hy]
  have hκ0 : κ y ≠ 0 := fun h => by simp [h] at hκy
  have pc : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → ∃ z, Valued.v z = 1 ∧
      iwahoriCharacterGL4 D θ σ w κ a z ≠ iwahoriCharacterGL4 D θ σ w κ b z := by
    intro a b ha hb
    refine ⟨y, hy, fun h => hne ?_⟩
    obtain ⟨p, hp, hp1⟩ := ch4_lo (D := D) θ σ w κ y a ha (fun k => hσ w k y hy)
    obtain ⟨q, hq, hq1⟩ := ch4_hi (D := D) θ σ w κ y b hb (hθc _ hκ0) (fun k => hσ _ k _ hκy)
    have : p = q := Subtype.ext (hp.trans (h.trans hq.symm))
    rw [← hp1, this, hq1]
  have sym : ∀ a b : Fin 4, (∃ z, Valued.v z = 1 ∧ iwahoriCharacterGL4 D θ σ w κ a z ≠ iwahoriCharacterGL4 D θ σ w κ b z) →
      ∃ z, Valued.v z = 1 ∧ iwahoriCharacterGL4 D θ σ w κ b z ≠ iwahoriCharacterGL4 D θ σ w κ a z := fun a b ⟨z, h1, h2⟩ => ⟨z, h1, h2.symm⟩
  have c02 := pc 0 2 (by simp) (by simp)
  have c03 := pc 0 3 (by simp) (by simp)
  have c12 := pc 1 2 (by simp) (by simp)
  have c13 := pc 1 3 (by simp) (by simp)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact p01 | exact p23 | exact c02 | exact c03 | exact c12 | exact c13
    | exact sym _ _ p01 | exact sym _ _ p23 | exact sym _ _ c02 | exact sym _ _ c03 | exact sym _ _ c12
    | exact sym _ _ c13

theorem residue_Theta_eq_of_psi_eq_one (c : Pc D E') (θ : RC F (OE E')) (Θ : G → c.T.Rˣ) (hart : IsArtinGaloisCharacter F Θ (c.eta θ)) (w : Pl F) (P : Ideal Zb)
    (g : G) (hov : TameTaylorWilesSystems.Ov w P) (hg : g ∈ loc F P) (hrc0 : TameTaylorWilesSystems.rc w P g ≠ 0) (hψ : c.ψ.loc w (TameTaylorWilesSystems.rc w P g) = 1) :
    LocalLiftingRing.A.rr c.T (Θ g : c.T.R) = rs E' (θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') := by
  rw [hart.2.2 w P g hov hg hrc0]
  simp [Pc.eta, hψ, LocalLiftingRing.A.residueMap_algebraMap₃]

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂
variable {l : ℕ} [Fact l.Prime] {E' : Cf l}

theorem exE (T : CompleteNoetherianLocalAlgebra E') (heu : CyclotomicUnitValues) : ∃ e : G → T.Rˣ, (∀ a b, e (a * b) = e a * e b) ∧ IsInvSqCyclotomic E' e := by
  let u : G → (OE E')ˣ := fun g => (heu l E' g 1).1.unit
  have hu : ∀ g, (u g : OE E') = PolarisedDeformation.integralCyclotomicChar E' g := fun g => (heu l E' g 1).1.unit_spec
  have hum : ∀ a b, u (a * b) = u a * u b := fun a b => Units.ext (by
    rw [Units.val_mul, hu, hu, hu]; exact (heu l E' a b).2)
  let f : (OE E')ˣ →* T.Rˣ := Units.map (algebraMap (OE E') T.R).toMonoidHom
  refine ⟨fun g => (f (u g))⁻¹ ^ 2, fun a b => ?_, fun g => ?_⟩
  · simp only [hum, map_mul, mul_inv, mul_pow]
  · have h1 : ((f (u g) : T.Rˣ) : T.R) = algebraMap (OE E') T.R (PolarisedDeformation.integralCyclotomicChar E' g) := by
      show algebraMap (OE E') T.R (u g : OE E') = _
      rw [hu]
    show (((f (u g))⁻¹ ^ 2 : T.Rˣ) : T.R) * algebraMap (OE E') T.R (PolarisedDeformation.integralCyclotomicChar E' g) ^ 2 = 1
    rw [← h1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]

theorem lP {F : Fld} [NumberField F] {w : Pl F} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P) (hw : w ∉ UnitaryTraceFormula.ovP F l) :
    (l : Zb) ∉ P := fun h => hw (by
  show (l : 𝓞 F) ∈ w.asIdeal
  rw [← hov.2, Ideal.mem_comap, map_natCast]; exact h)

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnipotentFixedVector₂

theorem distinctConjugateCharacters_of_residualDiagonal (hcore : T.Core) (hgf : T.GaloisFamilyExists) (hadm : T.AdmEx) (hgu1 : T.GaloisIwahoriU1EigenvectorWeilRep) (hfld : RootOfUnityExtension) (hchi : TameCharacterExists)
    (hin : ReciprocityOnInertia) (hW : LgW) (heps : CyclotomicTrivialOnInertia) (heu : CyclotomicUnitValues) (hS : LgS) (htame : LocalCharactersTame) (hOv : PlaceOverExists) (hnor : InertiaNormal)
    (hdia : ResidualDiagonalCharacters) : DistinctConjugateCharacters := by
  refine ⟨60, ?_⟩
  intro l _ F _ _ ι E D ρb 𝔞 δ w hL hok hres hds ha hw hnq' hσ P φ hov hfrob
  obtain ⟨n, hnp, hnl, hn2, hnq⟩ := hnq'
  have hwY : w ∈ D.Y := hok.sub.1 hw
  have hcwY : cP (E := F) w ∈ D.Y := (hok.cj.2 w hwY).1
  have hcne : cP (E := F) w ≠ w := (hok.cj.2 w hwY).2.1
  have hwl : w ∉ UnitaryTraceFormula.ovP F l := (hok.cj.2 w hwY).2.2
  have hcwl : cP (E := F) w ∉ UnitaryTraceFormula.ovP F l := (hok.cj.2 _ hcwY).2.2
  have hl60 : 60 < l := hL.1
  have hlP : (l : Zb) ∉ P := lP hov hwl
  obtain ⟨E₁, hEE₁, hfd₁, ζ, hζ⟩ := hfld l E (53 * n) hok.fd (Nat.mul_pos (by norm_num) hnp.pos)
  obtain ⟨w₀, hw₀⟩ := hOv F l Fact.out
  obtain ⟨E', X, I', _, c, hE₁E', hfd', hXdis, hXc, hker, hc⟩ := hds w₀ hw₀ {w, cP (E := F) w} E₁ hEE₁ hfd₁
  have hI' : Nonempty I' := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply ha
    have h1 : (⨅ i, RingHom.ker (c i).ev) = ⊤ := iInf_of_empty _
    rw [h1, Ideal.top_pow] at hker
    exact top_le_iff.1 hker
  obtain ⟨i'⟩ := hI'
  obtain ⟨cc, hpc, hlf⟩ : ∃ cc : Pc D E', cc.Ok ρb w₀ X ∧ ∀ θ R, Adm cc X θ R → IsLimitOfGL4CuspForms ι cc w₀ X θ R := ⟨c i', hc i'⟩
  have hEE' : E ≤ E' := hEE₁.trans hE₁E'
  have hOE : OE E₁ ≤ OE E' := fun x hx => ⟨hE₁E' hx.1, hx.2⟩
  have hζ' : IsPrimitiveRoot (Subring.inclusion hOE ζ) (53 * n) :=
    hζ.map_of_injective (Subring.inclusion_injective hOE)
  have hpos : 0 < 53 * n := Nat.mul_pos (by norm_num) hnp.pos
  have hz53 : IsPrimitiveRoot (Subring.inclusion hOE ζ ^ n) 53 := hζ'.pow hpos (Nat.mul_comm _ _)
  have hzn : IsPrimitiveRoot (Subring.inclusion hOE ζ ^ 53) n := hζ'.pow hpos rfl
  have hP : PieceHypotheses ι ρb cc w₀ X := ⟨hok, hw₀, hXc, hres, hpc, hfd', hEE', ⟨_, hz53⟩, hl60, hlf⟩
  obtain ⟨ρ, Z, hco, hZ⟩ := hcore l ι E E' F D ρb cc w₀ X {w, cP (E := F) w} hP
  obtain ⟨χw, hχn, hχm, hχt, yc, hyc, hycr⟩ := hchi l E' F w n _ hnp hnl hnq hzn
  obtain ⟨χ, hχw, hχo⟩ : ∃ χ : ∀ v : Pl F, Fv v → (OE E')ˣ, (∀ y, χ w y = χw y) ∧ ∀ v, v ≠ w → ∀ y, χ v y = 1 :=
    ⟨fun v y => if h : v = w then χw (h ▸ y) else 1, fun y => by simp, fun v hv y => by simp [hv]⟩
  have hZ0 : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v = w ∨ v = cP (E := F) w := by simp
  obtain ⟨θ, R, q, hθZ, hRAv, hqR, hqAv, hqU, hqcU, hAd, -⟩ := hadm l ι E E' F D ρb cc w₀ X {w, cP (E := F) w} (Z ∪ D.Y) χ hP
    hXdis.symm
    (fun v hv => by
      rcases hZ0 v hv with h | h <;> rw [h]
      · exact hwl
      · exact hcwl)
    (fun v hv => by
      rcases hZ0 v hv with h | h <;> rw [h]
      · exact hcne
      · rw [UnitaryLift.conjPlace_conjPlace₆]; exact hcne.symm)
    (fun v hv => by
      rcases hZ0 v hv with h | h
      · subst h
        exact ⟨n, hnp, by omega, hnl, fun y => by rw [hχw]; exact hχn y,
          fun y z hy hz => by simp only [hχw]; exact hχm y z hy hz, fun y hy => by rw [hχw]; exact hχt y hy⟩
      · subst h
        exact ⟨n, hnp, by omega, hnl, fun y => by rw [hχo _ hcne]; exact one_pow _,
          fun y z _ _ => by simp only [hχo _ hcne, mul_one], fun y _ => hχo _ hcne y⟩)
  have hRZ : Disjoint R Z := Finset.disjoint_left.2 fun v hvR hvZ => by
    have hv : v ∈ ({w, cP (E := F) w} : Finset (Pl F)) := by
      rcases hRAv v hvR (Finset.mem_union_left _ hvZ) with h | h
      · exact h
      · rcases hZ0 _ h with h | h
        · have e := UnitaryLift.conjPlace_conjPlace₆ v
          rw [h] at e
          simp [← e]
        · have e := congrArg (cP (E := F)) h
          rw [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at e
          simp [e]
    exact Finset.disjoint_left.1 hZ hvZ hv
  obtain ⟨Θ, J, r, σ, t, hGF⟩ := hgf l ι E E' F D ρb cc w₀ X θ R hP (hlf θ R hAd)
  obtain ⟨s, hs1, hs2⟩ := hS F hres.bs.2.2
  obtain ⟨e, he, hem⟩ := exE cc.T heu
  have hblk := hco.blk θ R hAd hRZ ⟨q, hqR, hqU, hqcU, Or.inl fun h => hqAv (Finset.mem_union_right _ h)⟩ Θ J r σ t hGF s e hs1 hs2 (fun a _ b _ => he a b) hem
  have hJ : Nonempty J := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hclo := hGF.fam.clo (kl l) (residue (Ol l)) (LocalLiftingRing.A.rr cc.T) (fun o => (LocalLiftingRing.A.residueMap_algebraMap₃ _ o).symm) 1
      (fun j => hne.elim j)
    simp at hclo
  obtain ⟨j⟩ := hJ
  obtain ⟨Pi, hcoh, -, -, -, hAt, hsemi, -, hFrobH⟩ := hGF.pi j
  obtain ⟨κ, y, hκ, hy0, hyI, hYu⟩ := hAt w hwY
  obtain ⟨U, hSmallSpreadSmallDefect, hU, -⟩ := hYu hw
  have hU1 := hU 1 (by norm_num) (Or.inl rfl)
  have hσr : ∀ (v : Pl F) k y, Valued.v y = 1 → residue (Ol l) (σ j (D.d v k y)) = 1 := fun v k y hy => by
    have a := TwistedTraceFamily.isResidue_iff_residueMap_eq.1 (hGF.fam.mx j (D.d v k y))
    have b := TwistedTraceFamily.isResidue_iff_residueMap_eq.1 (hpc.dia (D.d v k y))
    exact (a.symm.trans b).trans (hok.one v k y hy)
  have hwX : w ∉ X := Finset.disjoint_right.1 hXdis (by simp)
  have hψ : cc.ψ.Unr w := hpc.unr w hwX hwl
  have hθw : ∀ y, y ≠ 0 → θ.loc w y = χw y := fun y hy => by rw [hθZ w (by simp) y hy, hχw]
  have hθc : ∀ y, y ≠ 0 → θ.loc (cP (E := F) w) y = 1 := fun y hy => by rw [hθZ _ (by simp) y hy, hχo _ hcne]
  have hyc0 : yc ≠ 0 := fun h => by simp [h] at hyc
  have hdist := fourCharacters_pairwise_ne_on_units θ (σ j) w κ hκ hθc hσr (hσ (σ j) w (Or.inl rfl)) (hσ (σ j) _ (Or.inr rfl))
    ⟨yc, hyc, by rw [hθw yc hyc0]; exact hycr⟩
  have htm := (htame l E E' F D θ (σ j) w κ hok hκ hAd.tame).1
  obtain ⟨cv, hcv0, X', hXI, hXφ⟩ := hgu1 l ι F Pi (r j) w P (D.ϖ w) (iwahoriCharacterGL4 D θ (σ j) w κ) y (U 1) hres.bs.2.1 hcoh
    ⟨hGF.fam.rep j, hsemi, hFrobH⟩ hov hlP hcne (hok.unif w) htm hy0 hyI hU1 hdist
  obtain ⟨φ', hφ'l, hrc, hinv⟩ := hW F w P φ (D.ϖ w) hov hfrob (hok.unif w)
  obtain ⟨-, hdg, hoff⟩ := hXφ φ' hφ'l hrc
  have hφ'G : φ' ∈ Gal F := hφ'l.2
  obtain ⟨x, hx1, hxm, hxtr, hxv⟩ := hdia l F (r j) X' φ' (Ine P ⊓ Gal F) (hGF.fam.rep j).1 hφ'G inf_le_right
    (fun a b h => hoff a b (hdist a b h))
    (fun g hg a b h => by rw [hXI g hg]; exact Matrix.diagonal_apply_ne _ h)
  have hIM : ∀ i ∈ Ine P ⊓ Gal F, i ∈ Submonoid.closure (insert φ' ((Ine P ⊓ Gal F : Subgroup G) : Set G)) :=
    fun i hi => Submonoid.subset_closure (Set.mem_insert_of_mem _ hi)
  have hφM : φ' ∈ Submonoid.closure (insert φ' ((Ine P ⊓ Gal F : Subgroup G) : Set G)) :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  have hMH : ∀ g ∈ Submonoid.closure (insert φ' ((Ine P ⊓ Gal F : Subgroup G) : Set G)), g ∈ Gal F := fun g hg =>
    (Submonoid.closure_le (S := (Gal F).toSubmonoid)).2 (by
      intro y hy
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact hφ'G
      · exact hy.2) hg
  have hr1 := (hin F w P hov).1
  have hr0 : ∀ i ∈ Ine P ⊓ Gal F, TameTaylorWilesSystems.rc w P i ≠ 0 := fun i hi h => by
    have := hr1 i hi
    simp [h] at this
  have hloc : ∀ i ∈ Ine P ⊓ Gal F, i ∈ loc F P := fun i hi => ⟨Ine_le_Dec P hi.1, hi.2⟩
  have hΘ : ∀ i ∈ Ine P ⊓ Gal F, LocalLiftingRing.A.rr cc.T (Θ i : cc.T.R) = rs E' (θ.loc w (TameTaylorWilesSystems.rc w P i) : OE E') := fun i hi =>
    residue_Theta_eq_of_psi_eq_one cc θ Θ hGF.art w P i hov (hloc i hi) (hr0 i hi) (hψ _ (hr1 i hi))
  have hdk : ∀ i ∈ Ine P ⊓ Gal F, ∀ k, (cj X' (gen (r j)) i).val k k = iwahoriCharacterGL4 D θ (σ j) w κ k (TameTaylorWilesSystems.rc w P i) :=
    fun i hi k => by rw [hXI i hi]; exact Matrix.diagonal_apply_eq _ _
  have hlo : ∀ k : Fin 4, (k = 0 ∨ k = 1) → ∀ i ∈ Ine P ⊓ Gal F, x k i = LocalLiftingRing.A.rr cc.T (Θ i : cc.T.R) := fun k hk i hi => by
    obtain ⟨a, ha1, ha2⟩ := hxv i (hIM i hi) k
    obtain ⟨b, hb1, hb2⟩ := ch4_lo (D := D) θ (σ j) w κ (TameTaylorWilesSystems.rc w P i) k hk (fun m => hσr w m _ (hr1 i hi))
    have hab : a = b := Subtype.ext (by rw [ha1, hdk i hi, hb1])
    rw [ha2, hab, hb2, hΘ i hi]
  have hhi : ∀ k : Fin 4, (k = 2 ∨ k = 3) → ∀ i ∈ Ine P ⊓ Gal F, x k i = 1 := fun k hk i hi => by
    have hv1 : Valued.v (κ (TameTaylorWilesSystems.rc w P i)) = 1 := by rw [hκ, hr1 i hi]
    have hv0 : κ (TameTaylorWilesSystems.rc w P i) ≠ 0 := fun h => by simp [h] at hv1
    obtain ⟨a, ha1, ha2⟩ := hxv i (hIM i hi) k
    obtain ⟨b, hb1, hb2⟩ := ch4_hi (D := D) θ (σ j) w κ (TameTaylorWilesSystems.rc w P i) k hk (hθc _ hv0) (fun m => hσr _ m _ hv1)
    have hab : a = b := Subtype.ext (by rw [ha1, hdk i hi, hb1])
    rw [ha2, hab, hb2]
  obtain ⟨i₀, hi₀, hrci₀⟩ := (hin F w P hov).2 yc hyc
  have hθi₀ : LocalLiftingRing.A.rr cc.T (Θ i₀ : cc.T.R) ≠ 1 := by
    rw [hΘ i₀ hi₀, hrci₀, hθw yc hyc0]; exact hycr
  have hθ2 : ∀ i ∈ Ine P ⊓ Gal F, LocalLiftingRing.A.rr cc.T (Θ i : cc.T.R) ^ 2 = 1 → LocalLiftingRing.A.rr cc.T (Θ i : cc.T.R) = 1 := by
    intro i hi h2
    have hn1 : LocalLiftingRing.A.rr cc.T (Θ i : cc.T.R) ^ n = 1 := by
      rw [hΘ i hi, hθw _ (hr0 i hi), ← map_pow, ← Units.val_pow_eq_pow_val, hχn, Units.val_one, map_one]
    obtain ⟨m, hm⟩ := hnp.odd_of_ne_two (by omega)
    rw [hm, pow_succ, pow_mul, h2, one_pow, one_mul] at hn1
    exact hn1
  have hdet : ∀ i ∈ Ine P ⊓ Gal F, (ρb i).val.det = 1 := fun i hi => by
    have h1 := hres.det i hi.2
    rw [heps l E P hov.1 hlP i hi.1, one_mul] at h1
    exact h1
  have htr : ∀ g ∈ Submonoid.closure (insert φ' ((Ine P ⊓ Gal F : Subgroup G) : Set G)),
      ∑ k, x k g = LocalLiftingRing.A.rr cc.T (t g) := fun g hg => by
    rw [hxtr g hg]; exact (TwistedTraceFamily.isResidue_iff_residueMap_eq.1 (hGF.fam.mt j g (hMH g hg))).symm
  have hu : x 0 φ' = LocalLiftingRing.A.rr cc.T (Θ φ' : cc.T.R) * rs E (D.u w) := by
    obtain ⟨a, ha1, ha2⟩ := hxv φ' hφM 0
    obtain ⟨x₀, hx₀, hrsd⟩ := hSmallSpreadSmallDefect
    have hab : a = x₀ := Subtype.ext (by rw [ha1, hdg 0, hcv0, hx₀])
    have hΘφ : Θ φ' = cc.eta θ w (D.ϖ w) := by
      rw [hGF.art.2.2 w P φ' hov hφ'l (by rw [hrc]; exact (D.ϖ w).ne_zero), hrc]
    let o' : OE E' := ⟨(D.u w : Ql l), hEE' (D.u w).2.1, (D.u w).2.2⟩
    have hev := hpc.alg (D.u w) o' rfl
    rw [ha2, hab, ← TwistedTraceFamily.isResidue_iff_residueMap_eq.1 hrsd, map_mul, hΘφ, hev, LocalLiftingRing.A.residueMap_algebraMap₃]
    rfl
  have hroot := step_res cc.T (by omega) F Θ ρ (conjugateTwistBlock s Θ e ρ) ρb t hblk hGF.art.1 hco.lift (Ine P ⊓ Gal F)
    inf_le_right φ' hφ'G (fun i hi => hnor F P φ' i hφ'l hi) hdet i₀ hi₀ hθi₀ hθ2 x hx1 hxm
    (fun i hi => ⟨hlo 0 (by simp) i hi, hlo 1 (by simp) i hi, hhi 2 (by simp) i hi, hhi 3 (by simp) i hi⟩)
    htr (rs E (D.u w)) hu
  have hfin := hroot (φ'⁻¹ * φ⁻¹) hinv
  rwa [mul_inv_cancel_left] at hfin

end LocalGlobalTorsion.T.UnipotentFixedVector₂
end
end
