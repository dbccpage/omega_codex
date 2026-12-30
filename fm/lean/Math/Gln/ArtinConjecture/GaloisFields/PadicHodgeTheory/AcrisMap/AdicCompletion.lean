import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.TorsionFreeQuotient
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem p_ne_Q : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem zeta_pow (zr : Roots p) (n : ℕ) : zr.ζ n ^ p ^ n = 1 := by
  unfold Roots.ζ
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  have : ((p ^ n : ℕ) : ℚ_[p]) * (1 / (p : ℚ_[p]) ^ n) = 1 := by
    have hp := p_ne_Q (p := p)
    push_cast; field_simp
  rw [this, (zr.ker 1).2 (by simp), Units.val_one]

theorem zeta_ne (zr : Roots p) (n : ℕ) (hn : 1 ≤ n) : zr.ζ n ^ p ^ (n - 1) ≠ 1 := by
  unfold Roots.ζ
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  have hp := p_ne_Q (p := p)
  have : ((p ^ (n - 1) : ℕ) : ℚ_[p]) * (1 / (p : ℚ_[p]) ^ n) = 1 / p := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring
  rw [this]
  intro h
  have h1 := (zr.ker _).1 (Units.val_eq_one.1 h)
  rw [one_div, norm_inv, Padic.norm_p, inv_inv] at h1
  exact absurd h1 (not_le.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt))

section O
variable {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] {f n : ℕ} {zr : Roots p} {ιO : O →+* Qp p}

theorem one_add_X (hL : IsLayer p O f n zr ιO) (k : ℕ) : ιO ((1 + PolynomialVariableImage p O) ^ k) = zr.ζ n ^ k := by
  rw [map_pow, map_add, map_one, hL.X_eq, add_sub_cancel]

theorem X_pow_dvd (hL : IsLayer p O f n zr ιO) : (p : O) ∣ PolynomialVariableImage p O ^ p ^ n := by
  have h1 : (1 + PolynomialVariableImage p O) ^ p ^ n = 1 := hL.inj (by rw [one_add_X hL, zeta_pow, map_one])
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [add_comm, add_pow, Finset.sum_range_succ, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hN)] at h1
  simp only [one_pow, mul_one, pow_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one] at h1
  have h3 : (p : O) ∣ ∑ k ∈ (Finset.range (p ^ n)).erase 0, PolynomialVariableImage p O ^ k * ((p ^ n).choose k : O) :=
    Finset.dvd_sum fun k hk => by
      have hk0 := Finset.ne_of_mem_erase hk
      have hkN := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      apply Dvd.dvd.mul_left
      exact Nat.cast_dvd_cast (Nat.Prime.dvd_choose_pow (Fact.out : p.Prime) hk0 (ne_of_lt hkN))
  have h4 : PolynomialVariableImage p O ^ p ^ n = -∑ k ∈ (Finset.range (p ^ n)).erase 0, PolynomialVariableImage p O ^ k * ((p ^ n).choose k : O) := by
    linear_combination h1
  rw [h4]; exact (dvd_neg).2 h3

theorem p_eq_X_mul (hL : IsLayer p O f n zr ιO) (hn : 1 ≤ n) : ∃ h : O, (p : O) = PolynomialVariableImage p O * h := by
  set ω := (1 + PolynomialVariableImage p O) ^ p ^ (n - 1) with hω
  have hωp : ω ^ p = 1 := hL.inj (by
    rw [hω, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, one_add_X hL, zeta_pow, map_one])
  have hω1 : ιO ω ≠ 1 := by rw [hω, one_add_X hL]; exact zeta_ne zr n hn
  have hS : ∑ j ∈ Finset.range p, ω ^ j = 0 := by
    have e : (∑ j ∈ Finset.range p, ω ^ j) * (ω - 1) = ω ^ p - 1 := geom_sum_mul ω p
    rw [hωp, sub_self] at e
    apply hL.inj
    rw [map_zero]
    have e2 := congrArg ιO e
    rw [map_mul, map_zero] at e2
    rcases mul_eq_zero.1 e2 with h | h
    · exact h
    · rw [map_sub, map_one, sub_eq_zero] at h; exact absurd h hω1
  have hd : ∀ j, PolynomialVariableImage p O ∣ ω ^ j - 1 := fun j => by
    have := sub_dvd_pow_sub_pow (1 + PolynomialVariableImage p O) 1 (p ^ (n - 1) * j)
    rwa [one_pow, add_sub_cancel_left, pow_mul] at this
  have e : (p : O) = -∑ j ∈ Finset.range p, (ω ^ j - 1) := by
    rw [Finset.sum_sub_distrib, hS]; simp
  obtain ⟨h, hh⟩ := Finset.dvd_sum (s := Finset.range p) (fun j _ => hd j)
  exact ⟨-h, by rw [e, hh]; ring⟩
end O

theorem smod_iff {R : Type} [CommRing R] (a x y : R) (k : ℕ) :
    x ≡ y [SMOD (Ideal.span {a} ^ k • ⊤ : Submodule R R)] ↔ a ^ k ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem haus_of {R : Type} [CommRing R] {a : R} (hc : IsAdicComplete (Ideal.span {a}) R) (x : R)
    (h : ∀ k, a ^ k ∣ x) : x = 0 :=
  hc.toIsHausdorff.haus x fun k => (smod_iff a x 0 k).2 (by rw [sub_zero]; exact h k)

theorem lim_of {R : Type} [CommRing R] {a : R} (hc : IsAdicComplete (Ideal.span {a}) R) (F : ℕ → R)
    (h : ∀ m n, m ≤ n → a ^ m ∣ F m - F n) : ∃ L, ∀ n, a ^ n ∣ F n - L := by
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec (f := F) fun {m n} hmn => (smod_iff a _ _ m).2 (h m n hmn)
  exact ⟨L, fun n => (smod_iff a _ _ n).1 (hL n)⟩

theorem complete_of {R : Type} [CommRing R] (a b h c : R) (N : ℕ) (hN1 : 1 ≤ N) (hb : b = a * h)
    (hN : a ^ N = b * c) (hc : IsAdicComplete (Ideal.span {a}) R) : IsAdicComplete (Ideal.span {b}) R where
  haus' x hx := haus_of hc x fun k => by
    have := (smod_iff b x 0 k).1 (hx k)
    rw [sub_zero, hb, mul_pow] at this
    exact dvd_trans (dvd_mul_right _ _) this
  prec' F hF := by
    have hF' : ∀ m n, m ≤ n → b ^ m ∣ F m - F n := fun m n hmn => (smod_iff b _ _ m).1 (hF hmn)
    obtain ⟨L, hL⟩ := lim_of hc F fun m n hmn => by
      have := hF' m n hmn
      rw [hb, mul_pow] at this
      exact dvd_trans (dvd_mul_right _ _) this
    refine ⟨L, fun n => (smod_iff b _ _ n).2 ?_⟩
    have e : F n - L = (F n - F (N * n)) + (F (N * n) - L) := by ring
    rw [e]
    refine dvd_add (hF' n (N * n) (Nat.le_mul_of_pos_left n hN1)) ?_
    have := hL (N * n)
    rw [pow_mul, hN, mul_pow] at this
    exact dvd_trans (dvd_mul_right _ _) this

section QRc
variable (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]

theorem QR_complete : IsAdicComplete (Ideal.span {AnnulusBaseChangeX p O}) (AnnulusBaseChange p O) := by
  have := AdicCompletion.isAdicComplete_self (Ideal.span {AnnulusTensorVariable p O}) (Submodule.fg_span_singleton _)
  rw [Ideal.map_span, Set.image_singleton] at this
  convert this using 3
  rw [AnnulusBaseChangeX, ιQ, RingHom.comp_apply, iRC, compMap_of]; rfl
end QRc

omit [Fact p.Prime] in
def padicCompletionInverse {R : Type} [CommRing R] (hc : IsAdicComplete (Ideal.span {(p : R)}) R) : PadicCompletionRing₂ p R →+* R :=
  (RingEquiv.ofBijective (algebraMap R (PadicCompletionRing₂ p R)) (AdicCompletion.of_bijective (Ideal.span {(p : R)}) R)).symm.toRingHom

omit [Fact p.Prime] in
theorem padicCompletionInverse_algebraMap {R : Type} [CommRing R] (hc : IsAdicComplete (Ideal.span {(p : R)}) R) (x : R) :
    padicCompletionInverse hc (algebraMap R (PadicCompletionRing₂ p R) x) = x :=
  (RingEquiv.ofBijective (algebraMap R (PadicCompletionRing₂ p R)) (AdicCompletion.of_bijective (Ideal.span {(p : R)}) R)).symm_apply_apply x

end
end ArtinGaloisProofs.beta178
