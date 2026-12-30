import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

noncomputable section

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicComplex_norm_natCast_eq_one_of_not_dvd {N : ℕ} (hpN : ¬ p ∣ N) : ‖(N : ℂ_[p])‖ = 1 := by
  have h1 : ‖(N : ℤ_[p])‖ = 1 := AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicInt_norm_natCast_eq_one_of_not_dvd hpN
  have h2 := AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp_norm (p := p) h1
  rw [AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound.padicIntToCp] at h2
  have e : algebraMap ℚ_[p] ℂ_[p] ((N : ℤ_[p]) : ℚ_[p]) = (N : ℂ_[p]) := by simp
  rwa [e] at h2

theorem padicComplex_norm_eq_one_of_pow_eq_one {N : ℕ} (hN : 0 < N) {θ : ℂ_[p]} (hθ : θ ^ N = 1) : ‖θ‖ = 1 := by
  have h := congrArg norm hθ
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h

theorem sum_primitiveRoot_pow_orthogonality {N : ℕ} {θ : ℂ_[p]} (hθ : IsPrimitiveRoot θ N) (k k' : Fin N) :
    ∑ a : Fin N, θ ^ ((a : ℕ) * ((k' : ℕ) + N - k)) = if k' = k then (N : ℂ_[p]) else 0 := by
  have hN : 0 < N := Fin.pos k
  split_ifs with h
  · subst h
    have : ∀ a : Fin N, θ ^ ((a : ℕ) * ((k' : ℕ) + N - k')) = 1 := fun a => by
      rw [show (k' : ℕ) + N - k' = N by omega, pow_mul', hθ.pow_eq_one, one_pow]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · set d := (k' : ℕ) + N - k with hd
    have hne : θ ^ d ≠ 1 := by
      rw [Ne, hθ.pow_eq_one_iff_dvd]
      intro hdv
      apply h
      have hk := k.isLt; have hk' := k'.isLt
      obtain ⟨c, hc⟩ := hdv
      have : c = 1 := by
        rcases c with _ | _ | c
        · omega
        · rfl
        · have : d < 2 * N := by omega
          nlinarith
      subst this
      ext; omega
    have e : ∑ a : Fin N, θ ^ ((a : ℕ) * d) = ∑ a ∈ range N, (θ ^ d) ^ a := by
      rw [Fin.sum_univ_eq_sum_range (fun a => θ ^ (a * d))]
      refine sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
    rw [e, geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hθ.pow_eq_one, one_pow, sub_self, zero_div]

theorem exists_norm_coeff_le_norm_discrete_fourier_sum {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) {θ : ℂ_[p]} (hθ : IsPrimitiveRoot θ N)
    (q : Fin N → Fin N → ℂ_[p]) :
    ∃ a b : Fin N, ∀ k l : Fin N,
      ‖q k l‖ ≤ ‖∑ k' : Fin N, ∑ l' : Fin N, q k' l' * θ ^ ((a : ℕ) * k' + (b : ℕ) * l')‖ := by
  set Q : Fin N → Fin N → ℂ_[p] := fun a b =>
    ∑ k' : Fin N, ∑ l' : Fin N, q k' l' * θ ^ ((a : ℕ) * k' + (b : ℕ) * l') with hQ
  have hθn : ‖θ‖ = 1 := padicComplex_norm_eq_one_of_pow_eq_one hN hθ.pow_eq_one
  obtain ⟨x, -, hx⟩ := exists_max_image (univ : Finset (Fin N × Fin N)) (fun x => ‖Q x.1 x.2‖)
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), mem_univ _⟩
  refine ⟨x.1, x.2, fun k l => ?_⟩
  have hsum : ∑ a : Fin N, ∑ b : Fin N, Q a b * θ ^ ((a : ℕ) * (N - k) + (b : ℕ) * (N - l)) =
      (N : ℂ_[p]) * (N : ℂ_[p]) * q k l := by
    simp only [hQ, sum_mul]
    have : ∀ (a : Fin N), ∑ b : Fin N, ∑ k' : Fin N, ∑ l' : Fin N,
        q k' l' * θ ^ ((a : ℕ) * k' + (b : ℕ) * l') * θ ^ ((a : ℕ) * (N - k) + (b : ℕ) * (N - l)) =
        ∑ k' : Fin N, ∑ l' : Fin N, q k' l' * (θ ^ ((a : ℕ) * ((k' : ℕ) + N - k)) *
          ∑ b : Fin N, θ ^ ((b : ℕ) * ((l' : ℕ) + N - l))) := fun a => by
      rw [sum_comm]; refine sum_congr rfl fun k' _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun l' _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun b _ => ?_
      have hk := k.isLt; have hl := l.isLt
      rw [mul_assoc, ← pow_add, ← pow_add]
      congr 2
      rw [Nat.add_sub_assoc hk.le, Nat.add_sub_assoc hl.le]
      ring
    rw [sum_congr rfl fun a _ => this a]
    calc _ = ∑ k' : Fin N, ∑ l' : Fin N, q k' l' * ((∑ a : Fin N, θ ^ ((a : ℕ) * ((k' : ℕ) + N - k))) *
          ∑ b : Fin N, θ ^ ((b : ℕ) * ((l' : ℕ) + N - l))) := by
          rw [sum_comm]; refine sum_congr rfl fun k' _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun l' _ => ?_
          rw [← mul_sum, ← sum_mul]
      _ = ∑ k' : Fin N, ∑ l' : Fin N, q k' l' * ((if k' = k then (N : ℂ_[p]) else 0) *
          (if l' = l then (N : ℂ_[p]) else 0)) := by simp only [sum_primitiveRoot_pow_orthogonality hθ]
      _ = (N : ℂ_[p]) * (N : ℂ_[p]) * q k l := by
          rw [sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
          rw [sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
          simp only [if_true]; ring
  have hN2 : ‖(N : ℂ_[p]) * (N : ℂ_[p]) * q k l‖ = ‖q k l‖ := by
    rw [norm_mul, norm_mul, padicComplex_norm_natCast_eq_one_of_not_dvd hpN, one_mul, one_mul]
  rw [← hN2, ← hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ => ?_
  rw [norm_mul, norm_pow, hθn, one_pow, mul_one]
  exact hx (a, b) (mem_univ _)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
