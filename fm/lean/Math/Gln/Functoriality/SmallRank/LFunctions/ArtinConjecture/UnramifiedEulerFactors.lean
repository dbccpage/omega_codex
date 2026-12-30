import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace UnramifiedEulerFactors

theorem log_of_cpow {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (h : (q : ℂ) ^ (-((t : ℂ) * Complex.I)) = 1) :
    ∃ a : ℕ, |t| * Real.log q = 2 * Real.pi * a := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [← Complex.natCast_log] at hn
  have h2 : -(t * Real.log q) = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    have hr : (Complex.log q).re = Real.log q := by rw [← Complex.natCast_log, Complex.ofReal_re]
    simp at this
    rw [hr] at this
    linarith
  refine ⟨n.natAbs, ?_⟩
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have := congrArg abs h2
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hl,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
  rw [this, Nat.cast_natAbs, Int.cast_abs]; ring

theorem t_zero {q₁ q₂ p : ℕ} {t : ℝ} (h1 : 2 ≤ q₁) (h2 : 2 ≤ q₂) (hp : p.Prime) (hp2 : p ∣ q₂)
    (hp1 : ¬ p ∣ q₁) (e1 : (q₁ : ℂ) ^ (-((t : ℂ) * Complex.I)) = 1)
    (e2 : (q₂ : ℂ) ^ (-((t : ℂ) * Complex.I)) = 1) : t = 0 := by
  by_contra ht
  obtain ⟨a, ha⟩ := log_of_cpow h1 e1
  obtain ⟨b, hb⟩ := log_of_cpow h2 e2
  have L1 : 0 < Real.log q₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < q₁))
  have T : 0 < |t| := abs_pos.2 ht
  have hapos : a ≠ 0 := by
    rintro rfl
    have : 0 < |t| * Real.log q₁ := mul_pos T L1
    rw [ha] at this
    simp at this
  have key : (b : ℝ) * Real.log q₁ = a * Real.log q₂ := by
    have : |t| * ((b : ℝ) * Real.log q₁) = |t| * (a * Real.log q₂) := by
      calc |t| * ((b : ℝ) * Real.log q₁) = b * (|t| * Real.log q₁) := by ring
        _ = b * (2 * Real.pi * a) := by rw [ha]
        _ = a * (2 * Real.pi * b) := by ring
        _ = a * (|t| * Real.log q₂) := by rw [hb]
        _ = |t| * (a * Real.log q₂) := by ring
    exact mul_left_cancel₀ T.ne' this
  have pw : q₁ ^ b = q₂ ^ a := by
    have h3 : ((q₁ : ℝ)) ^ b = (q₂ : ℝ) ^ a := by
      have p1 : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
      have p2 : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
      apply Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos p1 _)) (Set.mem_Ioi.2 (pow_pos p2 _))
      rw [Real.log_pow, Real.log_pow]; exact key
    exact_mod_cast h3
  have : p ∣ q₁ ^ b := pw ▸ dvd_pow hp2 hapos
  exact hp1 (hp.dvd_of_dvd_pow this)

theorem exists_cpow {q : ℕ} (hq : 2 ≤ q) {x : ℂ} (hx : x ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = x := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  have hl : Complex.log q ≠ 0 := by
    rw [← Complex.natCast_log]
    have : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    exact_mod_cast this.ne'
  refine ⟨-(Complex.log x / Complex.log q), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hl, Complex.exp_log hx]

theorem euler_val {q : ℕ} (hq : 2 ≤ q) {t : ℝ} {E : ℂ → ℂ}
    (h : ∀ s : ℂ, E ((q : ℂ) ^ (-s)) = 1 - (q : ℂ) ^ (-(s + t * Complex.I))) {x : ℂ} (hx : x ≠ 0) :
    E x = 1 - x * (q : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨s, rfl⟩ := exists_cpow hq hx
  rw [h, neg_add, Complex.cpow_add _ _ hq0]

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {N : ℕ}

theorem euler_of_triv {v : Pl F} (Ψ : FrobAt L v) (ρ : Gal(L/F) →* GL (Fin N) ℂ)
    (h : ∀ i : MulAction.stabilizer Gal(L/F) Ψ.P,
      i ∈ Ψ.P.inertia (MulAction.stabilizer Gal(L/F) Ψ.P) → ρ (i : Gal(L/F)) = 1) (x : ℂ) :
    Ψ.euler ρ x = (1 - x • (ρ (Ψ.σ : Gal(L/F))).val).det := by
  have top : Representation.invariants (((rep ρ).comp (MulAction.stabilizer Gal(L/F) Ψ.P).subtype).comp
      (Ψ.P.inertia (MulAction.stabilizer Gal(L/F) Ψ.P)).subtype) = ⊤ := by
    rw [eq_top_iff]
    rintro w - ⟨i, hi⟩
    show rep ρ _ w = w
    simp [rep, h i hi]
  unfold FrobAt.euler
  rw [← LinearMap.det_conj _ (LinearEquiv.ofTop _ top), ← LinearMap.det_toLin']
  congr 1
  apply LinearMap.ext
  intro w
  show w - x • rep ρ (Ψ.σ : Gal(L/F)) w = _
  simp [rep, Matrix.toLin'_apply]
end

theorem dim_one {N : ℕ} (hN : 0 < N) {c : ℂ}
    (h : ∀ x : ℂ, x ≠ 0 → (1 - x • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 1 - x * c) : N = 1 ∧ c = 1 := by
  have e : ∀ x : ℂ, (1 - x • (1 : Matrix (Fin N) (Fin N) ℂ)).det = (1 - x) ^ N := by
    intro x
    have : (1 - x • (1 : Matrix (Fin N) (Fin N) ℂ)) = (1 - x) • 1 := by
      rw [sub_smul, one_smul]
    rw [this, Matrix.det_smul, Matrix.det_one]; simp
  have c1 : c = 1 := by
    have := h 1 one_ne_zero
    rw [e] at this
    simp [hN.ne'] at this
    linear_combination this
  refine ⟨?_, c1⟩
  have h3 := h 3 (by norm_num)
  rw [e, c1] at h3
  have h4 : ((-2 : ℂ)) ^ N = -2 := by
    have : (1 - 3 : ℂ) = -2 := by norm_num
    rw [this] at h3
    rw [h3]; norm_num
  have h5 := congrArg norm h4
  simp at h5
  have h6 : (2 : ℝ) ^ N = 2 ^ 1 := by simpa using h5
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h6)

end UnramifiedEulerFactors
end ArtinSatoTate
