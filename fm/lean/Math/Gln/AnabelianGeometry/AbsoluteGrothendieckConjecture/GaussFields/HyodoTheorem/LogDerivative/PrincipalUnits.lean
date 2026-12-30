import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.NewtonMethod

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem mem_FF_of_mem_constants (S : gaussFieldSetting p CC) : ∀ a ∈ S.C', a ∈ S.FF := by
  intro a ha
  have h1 : a ∈ (S.FF0 : Set CC) := by
    rw [S.FF0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ha))
  rw [S.FF_eq]
  exact Subfield.subset_closure (Or.inl h1)

theorem rootOfUnity_mem_constants (S : gaussFieldSetting p CC) {q : ℕ} (hq : 0 < q) {ζ : CC}
    (hζ : ζ ^ q = 1) : ζ ∈ S.C' := by
  haveI := S.C'_algClosed
  set Q : Polynomial S.C' := Polynomial.X ^ q - Polynomial.C 1 with hQdef
  have hQ0 : Q ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hq 1
  have hroot : (Q.map S.C'.subtype).IsRoot ζ := by
    simp [hQdef, hζ]
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits Q).mem_range_of_isRoot hQ0 hroot
  rw [← hz]
  exact z.2

theorem isometricAut_fixes_closure (S : gaussFieldSetting p CC) (σ : isometricAutFixing S.FF) {z : CC}
    (hz : z ∈ closure (S.FF : Set CC)) : σ.1 z = z := by
  have hσ : (∀ a, ‖σ.1 a‖ = ‖a‖) ∧ ∀ a ∈ S.FF, σ.1 a = a := σ.2
  have hiso : Isometry (σ.1 : CC → CC) := AddMonoidHomClass.isometry_of_norm σ.1 hσ.1
  have hcl : IsClosed {z : CC | σ.1 z = z} := isClosed_eq hiso.continuous continuous_id
  exact closure_minimal (fun a ha => hσ.2 a ha) hcl hz

theorem isCompatiblePowRoots_pow_eq₂ {a : CC} {r : ℕ → CC} (hr : isCompatiblePowRoots p a r) (n : ℕ) :
    r n ^ (p ^ n) = a := by
  induction n with
  | zero => simp [hr.1]
  | succ n ih => rw [pow_succ', pow_mul, hr.2 n, ih]

theorem isCompatibleRootsOfUnity_add_pow {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (m n : ℕ) :
    ε (n + m) ^ (p ^ m) = ε n := by
  induction m with
  | zero => simp
  | succ m ih => rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ', pow_mul, hε.2.2 (n + m), ih]

theorem orderOf_eps {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (m : ℕ) :
    orderOf (ε (m + 1)) = p ^ (m + 1) := by
  apply orderOf_eq_prime_pow
  · have := isCompatibleRootsOfUnity_add_pow hε m 1
    rw [show 1 + m = m + 1 by omega] at this
    rw [this]; exact hε.2.1
  · have := isCompatibleRootsOfUnity_add_pow hε (m + 1) 0
    rw [zero_add] at this
    rw [this, hε.1]

variable [IsUltrametricDist CC] [CompleteSpace CC]

theorem kummerMapNearOneVanishes_holds (S : gaussFieldSetting p CC) : kummerMapNearOneVanishesAt S := by
  intro ε k w rh κh hε hw hwn hrh hκ σ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (ZMod (p ^ 0)) := (inferInstance : Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  have hq : 0 < p ^ k := pow_pos hp.out.pos k
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hqn : ‖((p ^ k : ℕ) : CC)‖ = ((p : ℝ)⁻¹) ^ k := by rw [Nat.cast_pow, norm_pow, S.norm_p]
  have hconv : (p : ℝ) ^ (-(2 * k : ℝ)) = (((p : ℝ)⁻¹) ^ k) ^ 2 := by
    rw [Real.rpow_neg hp0.le, show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_mul, inv_pow, mul_comm]
  rw [hconv] at hwn
  have hle1 : (((p : ℝ)⁻¹) ^ k) ^ 2 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    apply pow_le_one₀ (by positivity)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  have hw1 : ‖w‖ < 1 := hwn.trans_le hle1
  have hc1 : ‖1 + w‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hw1.le)
  have hcne : 1 + w ≠ 0 := by
    intro h0
    have : w = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hw1
    exact lt_irrefl _ hw1
  set P : Polynomial CC := Polynomial.X ^ (p ^ k) - Polynomial.C (1 + w) with hPdef
  have hP : ∀ n, ‖P.coeff n‖ ≤ 1 := by
    intro n
    rw [hPdef, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · rw [norm_neg]; split_ifs
      · exact hc1
      · simp
  have hK : ∀ n, P.coeff n ∈ S.FF := by
    intro n
    rw [hPdef, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    refine S.FF.sub_mem ?_ ?_
    · split_ifs
      · exact S.FF.one_mem
      · exact S.FF.zero_mem
    · split_ifs
      · exact S.FF.add_mem S.FF.one_mem hw
      · exact S.FF.zero_mem
  have hev1 : P.eval 1 = -w := by rw [hPdef]; simp
  have hder1 : P.derivative.eval 1 = ((p ^ k : ℕ) : CC) := by
    rw [hPdef]; simp [Polynomial.derivative_X_pow]
  have hlt : ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2 := by
    rw [hev1, hder1, norm_neg, hqn]; exact hwn
  obtain ⟨g, hg, -, hgcl⟩ := exists_root_newton_of_norm_lt_sq P hP 1 (by simp) hlt S.FF hK S.FF.one_mem
  have hgq : g ^ (p ^ k) = 1 + w := by
    rw [hPdef] at hg; simp at hg; linear_combination hg
  have hσg : σ.1 g = g := isometricAut_fixes_closure S σ hgcl
  have hrhq : rh k ^ (p ^ k) = 1 + w := isCompatiblePowRoots_pow_eq₂ hrh k
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_pow hq.ne'] at hgq; exact hcne hgq.symm
  have hrh0 : rh k ≠ 0 := by
    intro h0; rw [h0, zero_pow hq.ne'] at hrhq; exact hcne hrhq.symm
  set ζ := rh k / g with hζdef
  have hζ : ζ ^ (p ^ k) = 1 := by rw [hζdef, div_pow, hrhq, hgq, div_self hcne]
  have hσζ : σ.1 ζ = ζ := by
    have hσ : (∀ a, ‖σ.1 a‖ = ‖a‖) ∧ ∀ a ∈ S.FF, σ.1 a = a := σ.2
    exact hσ.2 ζ (mem_FF_of_mem_constants S ζ (rootOfUnity_mem_constants S hq hζ))
  have hrheq : rh k = ζ * g := by rw [hζdef, div_mul_cancel₀ _ hg0]
  have hσrh : σ.1 (rh k) = rh k := by rw [hrheq, map_mul, hσζ, hσg]
  have hkum := hκ σ k
  rw [hσrh] at hkum
  set j := (PadicInt.toZModPow k (κh σ)).val with hjdef
  have hεj : ε k ^ j = 1 := by
    have h2 : ε k ^ j * rh k = 1 * rh k := by rw [one_mul]; exact hkum.symm
    exact mul_right_cancel₀ hrh0 h2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hord := orderOf_eps hε m
  have hdvd : p ^ (m + 1) ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one hεj
  have : NeZero (p ^ (m + 1)) := ⟨hq.ne'⟩
  have hjlt : j < p ^ (m + 1) := ZMod.val_lt _
  have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hjlt
  exact (ZMod.val_eq_zero _).1 hj0

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
