import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.PrincipalCongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open NumberField

namespace ArtinGaloisProofs.UnitaryDescentSetup

section tors
variable {k : Type} [Field k] [NumberField k] {w : AdelicSymplecticBasics.Pl k} {N : ℕ}

theorem tors_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpw : (p : 𝓞 k) ∈ w.asIdeal)
    (hpw2 : (p : 𝓞 k) ∉ w.asIdeal ^ 2) {l : ℕ} (hl : l.Prime) (h : AutomorphicComparison.GLv (Fin N) w) (hH : h ∈ H1 w N)
    (hpow : h ^ l = 1) : h = 1 := by
  by_contra hne
  set X : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w) := (h : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) - 1 with hX
  have hX0 : ∃ i j, X i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hne
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.1 (Matrix.ext hc)
  obtain ⟨i1, j1, hij1⟩ := hX0
  obtain ⟨⟨i0, j0⟩, -, hm⟩ := Finset.exists_max_image Finset.univ (fun ij : Fin N × Fin N => ‖X ij.1 ij.2‖)
    ⟨(i1, j1), Finset.mem_univ _⟩
  have hmax : ∀ i j, ‖X i j‖ ≤ ‖X i0 j0‖ := fun i j => hm (i, j) (Finset.mem_univ _)
  set a := ‖X i0 j0‖ with ha
  have ha0 : 0 < a := lt_of_lt_of_le (norm_pos_iff.2 hij1) (hmax i1 j1)
  have ha1 : a < 1 := lt_of_le_of_lt (hH.2 i0 j0) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  have hpowb : ∀ m : ℕ, ∀ i j, ‖(X ^ (m + 1)) i j‖ ≤ a ^ (m + 1) := by
    intro m
    induction m with
    | zero => intro i j; simpa using hmax i j
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg ha0.le _)
      intro r _
      rw [norm_mul, pow_succ]
      exact mul_le_mul (ih i r) (hmax r j) (norm_nonneg _) (pow_nonneg ha0.le _)
  have h1 : (h : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w)) = X + 1 := by rw [hX]; abel
  have h2 : (X + 1) ^ l = 1 := by rw [← h1, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  rw [(Commute.one_right X).add_pow] at h2
  have h3 := congrFun (congrFun h2 i0) j0
  rw [Matrix.sum_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by have := hl.two_le; omega)] at h3
  have hent : ∀ m, (X ^ m * 1 ^ (l - m) * (l.choose m : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w))) i0 j0 =
      (l.choose m : AdelicSymplecticBasics.Fv k w) * (X ^ m) i0 j0 := by
    intro m
    rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
  simp only [hent] at h3
  simp only [zero_add, Nat.reduceAdd, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    one_mul, Matrix.one_apply_eq] at h3
  have key : (l : AdelicSymplecticBasics.Fv k w) * X i0 j0 = -∑ m ∈ Finset.Ico 2 (l + 1), (l.choose m : AdelicSymplecticBasics.Fv k w) * (X ^ m) i0 j0 := by
    linear_combination h3
  have hnk := congrArg norm key
  rw [norm_neg, norm_mul, ← ha] at hnk
  have hterm : ∀ m ∈ Finset.Ico 2 (l + 1), ‖(X ^ m) i0 j0‖ ≤ a ^ m := by
    intro m hm
    have hm1 : m - 1 + 1 = m := by rw [Finset.mem_Ico] at hm; omega
    have := hpowb (m - 1) i0 j0
    rwa [hm1] at this
  have ha2 : a ^ 2 < a := by nlinarith
  by_cases hlp : l = p
  · subst hlp
    set u := ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)‖ with hu
    have hu0 : 0 < u := unif_pos
    have hu1 : u < 1 := unif_lt_one
    have huP : u ≤ ‖((l : AdelicSymplecticBasics.Fv k w))‖ := unif_le_p hp.ne_zero hpw2
    have hP0 : 0 < ‖((l : AdelicSymplecticBasics.Fv k w))‖ := lt_of_lt_of_le hu0 huP
    have hau : a ≤ u := le_unif ha1
    have hB : ∀ m ∈ Finset.Ico 2 (l + 1), ‖(l.choose m : AdelicSymplecticBasics.Fv k w) * (X ^ m) i0 j0‖ ≤
        max (‖((l : AdelicSymplecticBasics.Fv k w))‖ * a ^ 2) (a ^ l) := by
      intro m hm
      rw [norm_mul]
      have hm' := Finset.mem_Ico.1 hm
      rcases Nat.lt_or_ge m l with hml | hml
      · apply le_max_of_le_left
        obtain ⟨t, ht⟩ := hp.dvd_choose_self (by omega : m ≠ 0) hml
        have hc : ‖(l.choose m : AdelicSymplecticBasics.Fv k w)‖ ≤ ‖((l : AdelicSymplecticBasics.Fv k w))‖ := by
          rw [ht, Nat.cast_mul, norm_mul]
          calc _ ≤ ‖((l : AdelicSymplecticBasics.Fv k w))‖ * 1 :=
                mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ t) (norm_nonneg _)
            _ = _ := mul_one _
        calc _ ≤ ‖((l : AdelicSymplecticBasics.Fv k w))‖ * a ^ m := mul_le_mul hc (hterm m hm) (norm_nonneg _) (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1.le hm'.1) (norm_nonneg _)
      · have hml' : m = l := by omega
        subst hml'
        apply le_max_of_le_right
        rw [Nat.choose_self, Nat.cast_one, norm_one, one_mul]
        exact hterm _ hm
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_of_le_right (pow_nonneg ha0.le _)) hB
    rw [← hnk] at hsum
    have hlt1 : ‖((l : AdelicSymplecticBasics.Fv k w))‖ * a ^ 2 < ‖((l : AdelicSymplecticBasics.Fv k w))‖ * a := mul_lt_mul_of_pos_left ha2 hP0
    have hal : a ^ (l - 1) < ‖((l : AdelicSymplecticBasics.Fv k w))‖ := by
      calc a ^ (l - 1) ≤ u ^ (l - 1) := pow_le_pow_left₀ ha0.le hau _
        _ ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1.le (by omega)
        _ < u := by nlinarith
        _ ≤ _ := huP
    have hlt2 : a ^ l < ‖((l : AdelicSymplecticBasics.Fv k w))‖ * a := by
      have e : a ^ l = a ^ (l - 1) * a := by rw [← pow_succ]; congr 1; omega
      rw [e]; exact mul_lt_mul_of_pos_right hal ha0
    exact absurd hsum (not_le.2 (max_lt hlt1 hlt2))
  · have hl1 : ‖((l : AdelicSymplecticBasics.Fv k w))‖ = 1 := norm_l hp hl hlp hpw
    rw [hl1, one_mul] at hnk
    have hB : ∀ m ∈ Finset.Ico 2 (l + 1), ‖(l.choose m : AdelicSymplecticBasics.Fv k w) * (X ^ m) i0 j0‖ ≤ a ^ 2 := by
      intro m hm
      rw [norm_mul]
      calc _ ≤ 1 * a ^ m := mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ _) (hterm m hm) (norm_nonneg _)
            zero_le_one
        _ ≤ a ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one ha0.le ha1.le (Finset.mem_Ico.1 hm).1
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg ha0.le _) hB
    rw [← hnk] at hsum
    linarith

theorem principalCongruenceSubgroup_torsionFree {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpw : (p : 𝓞 k) ∈ w.asIdeal)
    (hpw2 : (p : 𝓞 k) ∉ w.asIdeal ^ 2) : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1, IsOfFinOrder g → g = 1 := by
  intro g hg hfin
  have hgH : g ∈ H1 w N := Km_one_le_H1 hg
  by_contra hne
  have hord : orderOf g ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd hord
  have hpos := hfin.orderOf_pos
  have hh : (g ^ (orderOf g / l)) ^ l = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hh1 : g ^ (orderOf g / l) ≠ 1 := by
    intro e
    have h1 := orderOf_dvd_of_pow_eq_one e
    have h2 : 0 < orderOf g / l := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hl.pos
    have h3 : orderOf g / l < orderOf g := Nat.div_lt_self hpos hl.one_lt
    exact absurd (Nat.le_of_dvd h2 h1) (not_le.2 h3)
  exact hh1 (tors_prime hp hp3 hpw hpw2 hl _ (pow_mem hgH _) hh)

end tors
end ArtinGaloisProofs.UnitaryDescentSetup
