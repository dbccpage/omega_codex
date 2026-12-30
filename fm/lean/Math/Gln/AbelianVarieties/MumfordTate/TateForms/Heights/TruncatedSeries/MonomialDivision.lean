import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.JetCoefficientCount

open MvPolynomial NumberField
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

def dividingVariable {P : Type} (m : P → ℕ) (β : P →₀ ℕ) : Option P :=
  haveI := Classical.propDecidable (∃ i, m i ≤ β i)
  if h : ∃ i, m i ≤ β i then some h.choose else none

lemma lt_of_dividingVariable_eq_none {P : Type} (m : P → ℕ) (β : P →₀ ℕ) (h : dividingVariable m β = none) :
    ∀ i, β i < m i := by
  intro i
  by_contra hc
  push_neg at hc
  unfold dividingVariable at h
  rw [dif_pos ⟨i, hc⟩] at h
  exact absurd h (Option.some_ne_none _)

lemma le_of_dividingVariable_eq_some {P : Type} (m : P → ℕ) (β : P →₀ ℕ) (i : P) (h : dividingVariable m β = some i) :
    m i ≤ β i := by
  unfold dividingVariable at h
  split_ifs at h with hx
  · rw [← Option.some_inj.mp h]; exact hx.choose_spec

lemma eq_sum_add_sum_X_pow_mul_dividingVariable {K P : Type} [Field K] [Fintype P] [DecidableEq P] (Q : MvPolynomial P K) (m : P → ℕ)
    (N E : K) (ys yb : (P →₀ ℕ) → K)
    (hs : ∀ β ∈ Q.support, (∀ i, β i < m i) → N * Q.coeff β = E * ys β)
    (hb : ∀ β ∈ Q.support, N * Q.coeff β = yb β) :
    N • Q = C E * (∑ β ∈ Q.support with dividingVariable m β = none, C (ys β) * monomial β 1) +
      ∑ i, X i ^ m i * ∑ β ∈ Q.support with dividingVariable m β = some i,
        C (yb β) * monomial (β - Finsupp.single i (m i)) 1 := by
  classical
  have e0 : N • Q = ∑ β ∈ Q.support, C (N * Q.coeff β) * monomial β 1 := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_monomial, C_mul_monomial, smul_eq_mul, mul_one]
  rw [e0, ← Finset.sum_fiberwise Q.support (dividingVariable m), Fintype.sum_option]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.mem_filter] at hβ
    rw [hs β hβ.1 (lt_of_dividingVariable_eq_none m β hβ.2), C_mul, mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.mem_filter] at hβ
    have hle : Finsupp.single i (m i) ≤ β := by
      rw [Finsupp.single_le_iff]; exact le_of_dividingVariable_eq_some m β i hβ.2
    rw [hb β hβ.1, X_pow_eq_monomial, mul_left_comm, monomial_mul, mul_one, add_comm,
      tsub_add_cancel_of_le hle]

lemma monomialDivision_size_inequalities (G p d e C₀ c₁ nP nV sϖ s r L M : ℕ) (hG : 1 ≤ G) (hp : p ≤ G) (hdG : d ≤ G)
    (he : e ≤ G) (hC : C₀ ≤ G) (hc₁ : c₁ ≤ G) (hnP : nP ≤ G) (hnV : nV + 1 ≤ 2 * G) (hsϖ : sϖ ≤ G) :
    e * (2 * d + 1) + p * L * (s + 1) ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    C₀ + (r * sϖ + C₀) ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    M ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    (2 * d + 1) * M * nP + (2 * d * e + p * L * s) + (C₀ + (C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) + C₀))
      ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    C₀ + (2 * d + 1) * M * nP ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    (s * (nV + 1) + s * (2 * ((2 * d + 1) * M * nP) + 1)) + p * L +
      (C₀ + ((p * L * d + s * (nV + 1) + p * L * s +
        s * ((2 * d + 1) * M * nP + C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) + 1)) + C₀ * (2 * d * r) + C₀))
      ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    C₀ + (s * (nV + 1) + s * (2 * ((2 * d + 1) * M * nP) + 1)) ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) ∧
    (s * (nV + 1) + s * (2 * ((2 * d + 1) * M * nP) + 1)) + (2 * d * e + p * L) +
      (C₀ + ((p * L * d + s * (nV + 1) + p * L * s +
        s * ((2 * d + 1) * M * nP + C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) + 1)) + C₀))
      ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) := by
  have hU : 1 ≤ (s + 1) := by omega
  have hsU : s ≤ (s + 1) := by omega
  have hV : 1 ≤ (r + L + M + 1) := by omega
  have hrV : r + 1 ≤ (r + L + M + 1) := by omega
  have hLV : L ≤ (r + L + M + 1) := by omega
  have hMV : M ≤ (r + L + M + 1) := by omega
  have hd : 2 * d + 1 ≤ 3 * G := by omega
  have hGG : G ≤ G * G := Nat.le_mul_of_pos_left G hG
  have hUU : (s + 1) ≤ (s + 1) * (s + 1) := Nat.le_mul_of_pos_left _ hU
  have hUV : (r + L + M + 1) ≤ (s + 1) * (s + 1) * (r + L + M + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hU hU)
  have hUV1 : (s + 1) * (r + L + M + 1) ≤ (s + 1) * (s + 1) * (r + L + M + 1) := Nat.mul_le_mul_right _ hUU
  have hUV2 : (r + L + M + 1) ≤ (s + 1) * (r + L + M + 1) := Nat.le_mul_of_pos_left _ hU
  have hU3 : (s + 1) ≤ (s + 1) * (s + 1) * (r + L + M + 1) := hUU.trans (Nat.le_mul_of_pos_right _ hV)
  have hUV3 : 1 ≤ (s + 1) * (s + 1) * (r + L + M + 1) := Nat.mul_pos (Nat.mul_pos hU hU) hV
  have f1 : G * (r + L + M + 1) ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := Nat.mul_le_mul hGG hUV
  have f2 : (G * G * (r + L + M + 1)) ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := Nat.mul_le_mul_left _ hUV
  have f2' : (G * G * ((s + 1) * (r + L + M + 1))) ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := Nat.mul_le_mul_left _ hUV1
  have f12 : (G * G * (r + L + M + 1)) ≤ (G * G * ((s + 1) * (r + L + M + 1))) := Nat.mul_le_mul_left _ hUV2
  have f3 : G * G ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := Nat.le_mul_of_pos_right _ hUV3
  have f4 : G ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := hGG.trans f3
  have f5 : G * (s + 1) ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := Nat.mul_le_mul hGG hU3
  have f6 : G * ((s + 1) * (r + L + M + 1)) ≤ (G * G * ((s + 1) * (r + L + M + 1))) := Nat.mul_le_mul_right _ hGG
  have g1 : 1 ≤ (G * G * (r + L + M + 1)) := Nat.mul_pos (Nat.mul_pos hG hG) hV
  have g2 : 1 ≤ G * ((s + 1) * (r + L + M + 1)) := Nat.mul_pos hG (Nat.mul_pos hU hV)
  have hΩT : 26 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) ≤ 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) := by
    have h1 : G * G ≤ G ^ 4 := by rw [← pow_two]; exact Nat.pow_le_pow_right hG (by norm_num)
    calc 26 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) ≤ 1000 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by omega
      _ ≤ 1000 * (G ^ 4 * ((s + 1) * (s + 1) * (r + L + M + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ = 1000 * G ^ 4 * (s + 1) ^ 2 * (r + L + M + 1) := by ring
  have bK : (2 * d + 1) * M * nP ≤ 3 * (G * G * (r + L + M + 1)) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hd hMV) hnP
    have e : 3 * G * (r + L + M + 1) * G = 3 * (G * G * (r + L + M + 1)) := by ring
    omega
  have bHy : C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) ≤ 4 * (G * G * ((s + 1) * (r + L + M + 1))) := by
    have h1 : c₁ * (r + 1) ≤ G * (r + L + M + 1) := Nat.mul_le_mul hc₁ hrV
    have h1' : G * (r + L + M + 1) ≤ G * ((s + 1) * (r + L + M + 1)) := Nat.mul_le_mul_left _ hUV2
    have h2 : L * (s + 1) ≤ (r + L + M + 1) * (s + 1) := Nat.mul_le_mul hLV le_rfl
    have e2 : (r + L + M + 1) * (s + 1) = (s + 1) * (r + L + M + 1) := mul_comm _ _
    have h2' : (s + 1) * (r + L + M + 1) ≤ G * ((s + 1) * (r + L + M + 1)) := Nat.le_mul_of_pos_left _ hG
    have h5 : c₁ * (r + 1) + L * (s + 1) + L + 1 ≤ 4 * (G * ((s + 1) * (r + L + M + 1))) := by omega
    have e : G * (4 * (G * ((s + 1) * (r + L + M + 1)))) = 4 * (G * G * ((s + 1) * (r + L + M + 1))) := by ring
    calc C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) ≤ G * (4 * (G * ((s + 1) * (r + L + M + 1)))) := Nat.mul_le_mul hC h5
      _ = 4 * (G * G * ((s + 1) * (r + L + M + 1))) := e
  have bsHy : s * (C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1)) ≤ 4 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have e : (s + 1) * (4 * (G * G * ((s + 1) * (r + L + M + 1)))) = 4 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by ring
    calc s * (C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1)) ≤ (s + 1) * (4 * (G * G * ((s + 1) * (r + L + M + 1)))) := Nat.mul_le_mul hsU bHy
      _ = 4 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := e
  have bsK : s * (2 * ((2 * d + 1) * M * nP) + 1) ≤ 7 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h : 2 * ((2 * d + 1) * M * nP) + 1 ≤ 7 * (G * G * (r + L + M + 1)) := by omega
    have e : (s + 1) * (7 * (G * G * (r + L + M + 1))) = 7 * (G * G * ((s + 1) * (r + L + M + 1))) := by ring
    calc s * (2 * ((2 * d + 1) * M * nP) + 1) ≤ (s + 1) * (7 * (G * G * (r + L + M + 1))) := Nat.mul_le_mul hsU h
      _ = 7 * (G * G * ((s + 1) * (r + L + M + 1))) := e
      _ ≤ 7 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by omega
  have bsK2 : s * ((2 * d + 1) * M * nP + C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) + 1) ≤ 8 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have g3 : 1 ≤ (G * G * ((s + 1) * (r + L + M + 1))) := le_trans g1 f12
    have h : (2 * d + 1) * M * nP + C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) + 1 ≤ 8 * (G * G * ((s + 1) * (r + L + M + 1))) := by omega
    have e : (s + 1) * (8 * (G * G * ((s + 1) * (r + L + M + 1)))) = 8 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by ring
    calc s * ((2 * d + 1) * M * nP + C₀ * (c₁ * (r + 1) + L * (s + 1) + L + 1) + 1) ≤ (s + 1) * (8 * (G * G * ((s + 1) * (r + L + M + 1)))) :=
          Nat.mul_le_mul hsU h
      _ = 8 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := e
  have bsV : s * (nV + 1) ≤ 2 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul hsU hnV
    have e : (s + 1) * (2 * G) = 2 * (G * (s + 1)) := by ring
    omega
  have bpL : p * L ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul hp hLV
    omega
  have bpLd : p * L * d ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hp hLV) hdG
    have e : G * (r + L + M + 1) * G = (G * G * (r + L + M + 1)) := by ring
    omega
  have bpLs : p * L * s ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hp hLV) hsU
    have e : G * (r + L + M + 1) * (s + 1) = G * ((s + 1) * (r + L + M + 1)) := by ring
    omega
  have bpLs1 : p * L * (s + 1) ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hp hLV) (le_refl (s + 1))
    have e : G * (r + L + M + 1) * (s + 1) = G * ((s + 1) * (r + L + M + 1)) := by ring
    omega
  have bde : 2 * d * e ≤ 2 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hdG) he
    have e : 2 * G * G = 2 * (G * G) := by ring
    omega
  have bed : e * (2 * d + 1) ≤ 3 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have h := Nat.mul_le_mul he hd
    have e : G * (3 * G) = 3 * (G * G) := by ring
    omega
  have bdr : C₀ * (2 * d * r) ≤ 2 * (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have hr : r ≤ (r + L + M + 1) := by omega
    have h := Nat.mul_le_mul hC (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hdG) hr)
    have e : G * (2 * G * (r + L + M + 1)) = 2 * (G * G * (r + L + M + 1)) := by ring
    omega
  have brs : r * sϖ ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have hr : r ≤ (r + L + M + 1) := by omega
    have h := Nat.mul_le_mul hr hsϖ
    have e : (r + L + M + 1) * G = G * (r + L + M + 1) := mul_comm _ _
    omega
  have bM : M ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := by
    have : (r + L + M + 1) ≤ (G * G * ((s + 1) * (s + 1) * (r + L + M + 1))) := hUV.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hG hG))
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma pow_le_two_pow_mul₃ (a n : ℕ) : a ^ n ≤ 2 ^ (a * n) := by
  calc a ^ n ≤ (2 ^ a) ^ n := Nat.pow_le_pow_left (nat_lt_two_pow_self₃ a).le n
    _ = 2 ^ (a * n) := (pow_mul 2 a n).symm

lemma nat_succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := nat_lt_two_pow_self₃ a

end MumfordTateTateForms.LU.S
