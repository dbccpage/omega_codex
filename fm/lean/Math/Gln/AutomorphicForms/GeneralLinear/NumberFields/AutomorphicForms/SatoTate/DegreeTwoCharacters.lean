import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

open Matrix ComplexConjugate
open ModelCorollaries.Statement (Rep mat mat_inv mat_apply isChar_mat)
open Automorphic (IsChar isChar_one isChar_const)
open SteinbergRankThree.Full.Input (Mean mean_const exists_mean)

noncomputable section
namespace GeneralLinearForms.Link.ST
namespace Chars

variable {Γ : Type} [Group Γ] {f φ η : Γ → ℂ} {m : ℂ} {d : ℕ}

theorem congr_mean (h : Mean f m) (e : ∀ u, φ u = f u) : Mean φ m := (funext e : φ = f) ▸ h

variable [TopologicalSpace Γ]

theorem not_one_add (h : IsChar d f) (e : ∀ u, φ u = 1 + f u) : ¬Mean φ 0 := fun z => by
  obtain ⟨m, _, a, -⟩ := exists_mean h
  have := (congr_mean ((mean_const 1).add a) e).unique z
  have : 1 + m = 0 := by exact_mod_cast this
  omega

theorem mul_conj (h : IsChar 1 η) (u : Γ) : η u * conj (η u) = 1 := by rw [Complex.mul_conj', h.norm_eq]; simp

theorem eq_zero (h : IsChar 0 f) : f = 0 := funext fun u => norm_le_zero_iff.1 (by simpa using h.norm_le u)

theorem split (h : IsChar d f) : 0 < d → Mean (fun u => f u * conj (f u)) 1 ∨
    ∃ a b A B, 0 < a ∧ a ≤ b ∧ a + b = d ∧ IsChar a A ∧ IsChar b B ∧ f = A + B := by
  refine Automorphic.Curve.char_induction (P := fun d f => 0 < d → Mean (fun u => f u * conj (f u)) 1 ∨
    ∃ a b A B, 0 < a ∧ a ≤ b ∧ a + b = d ∧ IsChar a A ∧ IsChar b B ∧ f = A + B) h (fun h => absurd h (lt_irrefl _)) ?_ ?_
  · intro d e f g p q P Q pos
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa only [eq_zero p, zero_add] using Q (by omega)
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa only [eq_zero q, add_zero] using P hd
    rcases le_total d e with l | l
    · exact .inr ⟨d, e, f, g, hd, l, rfl, p, q, rfl⟩
    · exact .inr ⟨e, d, g, f, he, l, add_comm .., q, p, add_comm ..⟩
  · intro d ρ _ w s _
    exact .inl (mean_schur w s)

theorem exists_det (h : IsChar 2 f) : ∃ δ, IsChar 1 δ ∧ ∀ u, f (u * u) = f u ^ 2 - 2 * δ u ∧ f u = δ u * conj (f u) := by
  obtain ⟨ρ, c, w, t⟩ := id h
  refine ⟨_, FiniteCoverTheory.Join.isChar_det ρ c w, fun u => ?_⟩
  have e : f (u * u) = f u ^ 2 - 2 * (ρ u).det := by
    rw [← t, ← t, map_mul]
    simp only [trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨e, ?_⟩
  obtain ⟨α, β, a, b, k⟩ := h.exists_roots u
  have k1 := k 1
  have k2 := k 2
  simp only [pow_one] at k1
  rw [pow_two, e, k1] at k2
  have a' : α * conj α = 1 := by rw [Complex.mul_conj', a]; simp
  have b' : β * conj β = 1 := by rw [Complex.mul_conj', b]; simp
  have : (ρ u).det = α * β := by linear_combination -k2 / 2
  rw [this, k1, map_add]
  linear_combination -β * a' - α * b'

variable {ρ : Rep Γ 2} (i : Irr ρ)
include i

theorem twistBy (σ : Rep Γ 2) (h : IsChar 1 η) (n : ¬Mean (fun u => (ρ u).1.trace * conj (σ u).1.trace * conj (η u)) 0) : TwistBy ρ σ η := by
  let τ : Γ →* Matrix (Fin 2) (Fin 2) ℂ := ⟨⟨fun u => η u • mat σ u, by simp [h.map_one]⟩, fun u v => by
    simp [h.map_mul, smul_smul, mul_comm]⟩
  have τe u : τ u = η u • (σ u).1 := rfl
  obtain ⟨M, one, e⟩ := ModelCorollaries.Statement.IsIrreducible.meets (ρ := ρ) i (σ := τ)
    (fun g => by show η g⁻¹ • mat σ g⁻¹ = (η g • mat σ g)ᴴ; rw [mat_inv, h.map_inv, conjTranspose_smul]; rfl)
    (fun z => n (congr_mean z fun u => by simp only [τe, trace_smul, smul_eq_mul, map_mul]; ring))
  refine ⟨h, fun u => ?_⟩
  have : (ρ u).1 = M * (τ u * Mᴴ) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, one, Matrix.mul_one]
  rw [this, charpoly_mul_comm, Matrix.mul_assoc, mul_eq_one_comm.1 one, Matrix.mul_one, τe, roots_smul]

theorem isChar_three : IsChar 3 fun u => traceNormSq (ρ u) - 1 := by
  obtain ⟨m, e, a, b⟩ := exists_mean (isChar_traceNormSq ρ)
  have m1 : (m : ℂ) = 1 := a.unique i.mean
  rw [m1] at b
  have k := b.map_one
  have k' := (isChar_traceNormSq ρ).map_one
  have : (e : ℂ) = (3 : ℕ) := by rw [← k, k']; norm_num
  exact b.of_eq (by exact_mod_cast this) fun _ => rfl

variable (no : ∀ η, TwistBy ρ ρ η → η = 1)
include no

theorem zero (h : IsChar 1 η) : Mean (fun u => (traceNormSq (ρ u) - 1) * conj (η u)) 0 := by
  by_cases e : η = 1
  · have := i.mean.add (mean_const (-1))
    rw [add_neg_cancel] at this
    exact congr_mean this fun u => by simp [e, sub_eq_add_neg]
  have z : Mean (fun u => traceNormSq (ρ u) * conj (η u)) 0 := by_contra fun n => e (no η (twistBy i ρ h n))
  obtain ⟨m, _, a, -⟩ := exists_mean ((isChar_three i).mul h.star)
  obtain ⟨k, _, b, -⟩ := exists_mean h.star
  have := (a.add b).unique (congr_mean z fun u => by simp only [Pi.add_apply, Pi.mul_apply, Pi.star_apply, RCLike.star_def]; ring)
  have : m + k = 0 := by exact_mod_cast this
  obtain rfl : m = 0 := by omega
  rw [Nat.cast_zero] at a
  exact congr_mean a fun _ => rfl

theorem fourth : Mean (fun u => traceNormSq (ρ u) ^ 2) 2 := by
  rcases split (isChar_three i) (by norm_num) with h | ⟨a, b, A, B, pos, l, s, p, q, e⟩
  · have := ((h.add i.mean).add i.mean).add (mean_const (-1))
    rw [show (1 + 1 + 1 + -1 : ℂ) = 2 by norm_num] at this
    exact congr_mean this fun u => by
      simp only [Pi.add_apply, traceNormSq, map_sub, map_mul, map_one, Complex.conj_conj]; ring
  · obtain rfl : a = 1 := by omega
    refine absurd (zero i no p) (not_one_add (q.mul p.star) fun u => ?_)
    have := congrFun e u
    simp only [Pi.add_apply, Pi.mul_apply, Pi.star_apply, RCLike.star_def] at this ⊢
    rw [this, add_mul, mul_conj p]

theorem exists_twist (σ : Rep Γ 2) (same : ∀ u, traceNormSq (σ u) = traceNormSq (ρ u)) : ∃ η, TwistBy ρ σ η := by
  rcases split ((isChar_mat ρ).mul (isChar_mat σ).star) (by norm_num) with h | ⟨a, b, A, B, pos, l, s, p, q, e⟩
  · have := h.unique (congr_mean (fourth i no) fun u => by
      have := same u
      simp only [traceNormSq, Pi.mul_apply, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_conj] at this ⊢
      linear_combination (ρ u).1.trace * conj (ρ u).1.trace * this)
    norm_num at this
  replace e u : (ρ u).1.trace * conj (σ u).1.trace = A u + B u := congrFun e u
  obtain rfl | ⟨rfl, rfl⟩ : a = 1 ∨ (a = 2 ∧ b = 2) := by omega
  · refine ⟨A, twistBy i σ p (not_one_add (q.mul p.star) fun u => ?_)⟩
    simp only [Pi.mul_apply, Pi.star_apply, RCLike.star_def]
    rw [e, add_mul, mul_conj p]
  obtain ⟨α, pα, hα⟩ := exists_det p
  obtain ⟨β, pβ, hβ⟩ := exists_det q
  obtain ⟨δ, pδ, hδ⟩ := exists_det (isChar_mat ρ)
  obtain ⟨ε, pε, hε⟩ := exists_det (isChar_mat σ).star
  have z := zero i no (η := star δ * star ε * α) ((pδ.star.mul pε.star).mul pα)
  have z2 := z.add z
  rw [add_zero] at z2
  refine absurd z2 (not_one_add ((pβ.add (p.mul q)).mul pα.star) fun u => ?_)
  have e2 := e (u * u)
  have s := same u
  obtain ⟨d1, d2⟩ := hδ u
  obtain ⟨c1, c2⟩ := hε u
  simp only [traceNormSq, Pi.add_apply, Pi.mul_apply, Pi.star_apply, RCLike.star_def, RingHom.map_mul, Complex.conj_conj] at s d1 d2 c1 c2 ⊢
  rw [d1, c1, (hα u).1, (hβ u).1] at e2
  have e1 := e u
  have T : (ρ u).1.trace ^ 2 = δ u * ((ρ u).1.trace * conj (ρ u).1.trace) := by linear_combination (ρ u).1.trace * d2
  have S : conj (σ u).1.trace ^ 2 = ε u * ((ρ u).1.trace * conj (ρ u).1.trace) := by
    linear_combination conj (σ u).1.trace * c2 + ε u * s
  have key : 2 * (δ u * ε u) * ((ρ u).1.trace * conj (ρ u).1.trace - 1) = α u + β u + A u * B u := by
    linear_combination (-1 / 2) * e2 + (1 / 2) * ((ρ u).1.trace * conj (σ u).1.trace + A u + B u) * e1 - ε u * T - δ u * S
  linear_combination conj (α u) * key + mul_conj pα u
end Chars

theorem st_chars (Γ : Type) [Group Γ] [TopologicalSpace Γ] : St_chars Γ := fun _ i no => ⟨Chars.fourth i no, Chars.exists_twist i no⟩

end GeneralLinearForms.Link.ST
