import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrinomialRootField

def primeToPPart₂ (p n : ℕ) : ℕ := n / p ^ n.factorization p

def PartialProductDenominator (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => PartialProductDenominator p n * primeToPPart₂ p (n + 1)

variable {p : ℕ} (hp : p.Prime)
include hp

theorem oc_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < primeToPPart₂ p n := Nat.ordCompl_pos p hn.ne'

theorem coprime_primeToPart {n : ℕ} (hn : 0 < n) : p.Coprime (primeToPPart₂ p n) := Nat.coprime_ordCompl hp hn.ne'

theorem oc_eq_self_of_coprime {m : ℕ} (hm : p.Coprime m) : primeToPPart₂ p m = m := by
  rw [primeToPPart₂, Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.Prime.coprime_iff_not_dvd hp).1 hm h), pow_zero,
    Nat.div_one]

theorem pow_factorization_mul_primeToPart (n : ℕ) : p ^ n.factorization p * primeToPPart₂ p n = n := Nat.ordProj_mul_ordCompl_eq_self n p

theorem oc_mul_eq_mul {a b : ℕ} : primeToPPart₂ p (a * b) = primeToPPart₂ p a * primeToPPart₂ p b := Nat.ordCompl_mul a b p

theorem fac_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]

omit hp in
theorem Dp_dvd {m K : ℕ} (h : m ≤ K) : PartialProductDenominator p m ∣ PartialProductDenominator p K := by
  induction K with
  | zero => rw [Nat.le_zero.1 h]
  | succ K ih =>
    rcases Nat.lt_or_ge m (K + 1) with h' | h'
    · exact (ih (by omega)).trans (Dvd.intro _ rfl)
    · rw [le_antisymm h h']

theorem Dp_pos (n : ℕ) : 0 < PartialProductDenominator p n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos ih (oc_pos_of_pos hp (Nat.succ_pos n))

theorem dvd_Dp {m : ℕ} (hm : 0 < m) (hc : p.Coprime m) : m ∣ PartialProductDenominator p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  show k + 1 ∣ PartialProductDenominator p k * primeToPPart₂ p (k + 1)
  rw [oc_eq_self_of_coprime hp hc]; exact Dvd.intro_left _ rfl

variable {F : Type} [Field F]

theorem chain_pow {t : ℕ → F} (ht : ∀ n, t (n + 1) ^ primeToPPart₂ p (n + 1) = t n) {m K : ℕ} (h : m ≤ K) :
    t K ^ (PartialProductDenominator p K / PartialProductDenominator p m) = t m := by
  induction K with
  | zero => rw [Nat.le_zero.1 h, Nat.div_self (Dp_pos hp 0), pow_one]
  | succ K ih =>
    rcases Nat.lt_or_ge m (K + 1) with h' | h'
    · have hd := Dp_dvd (p := p) (show m ≤ K by omega)
      show t (K + 1) ^ (PartialProductDenominator p K * primeToPPart₂ p (K + 1) / PartialProductDenominator p m) = t m
      rw [← Nat.div_mul_right_comm hd, mul_comm, pow_mul, ht K, ih (by omega)]
    · rw [le_antisymm h h', Nat.div_self (Dp_pos hp _), pow_one]

def Tm (p : ℕ) (t : ℕ → F) (m : ℕ) : F := t m ^ (PartialProductDenominator p m / m)

theorem Tm_pow_eq_of_coprime {t : ℕ → F} {π : F} (htD : ∀ n, t n ^ PartialProductDenominator p n = π) {m : ℕ} (hm : 0 < m) (hc : p.Coprime m) :
    Tm p t m ^ m = π := by
  rw [Tm, ← pow_mul, Nat.div_mul_cancel (dvd_Dp hp hm hc), htD]

theorem Tm_mul_pow_eq_of_coprime {t : ℕ → F} (ht : ∀ n, t (n + 1) ^ primeToPPart₂ p (n + 1) = t n) {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hcm : p.Coprime m) (hcd : p.Coprime d) : Tm p t (m * d) ^ d = Tm p t m := by
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  have hc : p.Coprime (m * d) := Nat.Coprime.mul_right hcm hcd
  have h1 : m * d ∣ PartialProductDenominator p (m * d) := dvd_Dp hp hmd hc
  have h2 : PartialProductDenominator p m ∣ PartialProductDenominator p (m * d) := Dp_dvd (Nat.le_mul_of_pos_right m hd)
  have h3 : m ∣ PartialProductDenominator p m := dvd_Dp hp hm hcm
  have e : PartialProductDenominator p (m * d) / (m * d) * d = PartialProductDenominator p (m * d) / PartialProductDenominator p m * (PartialProductDenominator p m / m) := by
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := h3
    have hd' : d ∣ b * a := by
      rw [ha, hb, mul_assoc] at h1
      exact (Nat.mul_dvd_mul_iff_left hm).1 h1
    have hmb : 0 < m * b := by rw [← hb]; exact Dp_pos hp m
    rw [ha, hb, mul_assoc, Nat.mul_div_mul_left _ _ hm, Nat.div_mul_cancel hd', ← mul_assoc,
      Nat.mul_div_cancel_left _ hmb, Nat.mul_div_cancel_left _ hm, mul_comm]
  rw [Tm, Tm, ← pow_mul, e, pow_mul, chain_pow hp ht (Nat.le_mul_of_pos_right m hd)]

omit hp in
theorem bezout_eq {T ρ π : F} (hπ : π ≠ 0) {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hcop : Nat.Coprime q m)
    (hT : T ^ m = π) (hρ : ρ ^ q = π) {α β α' β' : ℤ} (h : α * q + β * m = 1) (h' : α' * q + β' * m = 1) :
    T ^ α * ρ ^ β = T ^ α' * ρ ^ β' := by
  have hT0 : T ≠ 0 := by rintro rfl; exact hπ (by rw [← hT, zero_pow hm.ne'])
  have hρ0 : ρ ≠ 0 := by rintro rfl; exact hπ (by rw [← hρ, zero_pow hq.ne'])
  have hdiv : (m : ℤ) ∣ (α - α') * q := ⟨β' - β, by linear_combination h - h'⟩
  have hcop' : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  obtain ⟨k, hk⟩ := hcop'.dvd_of_dvd_mul_right hdiv
  have hb : β' - β = k * q := by
    have : (m : ℤ) * ((β' - β) - k * q) = 0 := by linear_combination h' - h + (q : ℤ) * hk
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    linear_combination (mul_eq_zero.1 this).resolve_left hm'
  have eα : α = α' + m * k := by linear_combination hk
  have eβ : β = β' - q * k := by linear_combination -hb
  rw [eα, eβ, zpow_add₀ hT0, zpow_sub₀ hρ0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hT, hρ]
  field_simp

def vp (p n : ℕ) : ℕ := n.factorization p

def rr (p : ℕ) (t ρ : ℕ → F) (n : ℕ) : F :=
  Tm p t (primeToPPart₂ p n) ^ (Nat.gcdA (p ^ vp p n) (primeToPPart₂ p n)) * ρ (vp p n) ^ (Nat.gcdB (p ^ vp p n) (primeToPPart₂ p n))

theorem bez {n : ℕ} (hn : 0 < n) :
    Nat.gcdA (p ^ vp p n) (primeToPPart₂ p n) * ((p ^ vp p n : ℕ) : ℤ) + Nat.gcdB (p ^ vp p n) (primeToPPart₂ p n) * (primeToPPart₂ p n : ℤ) = 1 := by
  have hc : Nat.Coprime (p ^ vp p n) (primeToPPart₂ p n) := Nat.Coprime.pow_left _ (coprime_primeToPart hp hn)
  have := Nat.gcd_eq_gcd_ab (p ^ vp p n) (primeToPPart₂ p n)
  rw [hc] at this
  push_cast at this ⊢
  linear_combination -this

omit hp in
theorem zpow_split {T : F} {m : ℕ} {π : F} (hT : T ^ m = π) (X : ℤ) : T ^ ((m : ℤ) * X) = π ^ X := by
  rw [zpow_mul, zpow_natCast, hT]

theorem compatibleRoot_pow {t ρ : ℕ → F} {π : F} (hπ : π ≠ 0) (htD : ∀ n, t n ^ PartialProductDenominator p n = π) (hρ : ∀ a, ρ a ^ p ^ a = π)
    {n : ℕ} (hn : 0 < n) : rr p t ρ n ^ n = π := by
  have hm := oc_pos_of_pos hp hn
  have hT := Tm_pow_eq_of_coprime hp htD hm (coprime_primeToPart hp hn)
  have hR := hρ (vp p n)
  have e := bez hp hn
  set A := Nat.gcdA (p ^ vp p n) (primeToPPart₂ p n)
  set B := Nat.gcdB (p ^ vp p n) (primeToPPart₂ p n)
  have hn' : ((n : ℕ) : ℤ) = ((p ^ vp p n : ℕ) : ℤ) * (primeToPPart₂ p n : ℤ) := by
    rw [← Nat.cast_mul]; exact congrArg _ (pow_factorization_mul_primeToPart hp n).symm
  rw [rr, ← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, hn',
    show A * (((p ^ vp p n : ℕ) : ℤ) * (primeToPPart₂ p n : ℤ)) = (primeToPPart₂ p n : ℤ) * (A * ((p ^ vp p n : ℕ) : ℤ)) by ring,
    show B * (((p ^ vp p n : ℕ) : ℤ) * (primeToPPart₂ p n : ℤ)) = ((p ^ vp p n : ℕ) : ℤ) * (B * (primeToPPart₂ p n : ℤ)) by ring,
    zpow_split hT, zpow_split (m := p ^ vp p n) hR, ← zpow_add₀ hπ, e, zpow_one]

theorem compatibleRoot_one {t ρ : ℕ → F} {π : F} (hπ : π ≠ 0) (ht : ∀ n, t (n + 1) ^ primeToPPart₂ p (n + 1) = t n) (ht0 : t 0 = π)
    (hρ0 : ρ 0 = π) : rr p t ρ 1 = π := by
  have e := bez (p := p) hp Nat.one_pos
  have hv : vp p 1 = 0 := by simp [vp]
  have ho : primeToPPart₂ p 1 = 1 := by simp [primeToPPart₂]
  have hT : Tm p t 1 = π := by
    have h1 := ht 0
    rw [ho, pow_one, ht0] at h1
    rw [Tm, show PartialProductDenominator p 1 = 1 by simp [PartialProductDenominator, ho], Nat.div_one, pow_one, h1]
  rw [rr, hv, ho, hT, hρ0, ← zpow_add₀ hπ]
  rw [hv, ho] at e
  push_cast at e
  rw [show Nat.gcdA (p ^ 0) 1 + Nat.gcdB (p ^ 0) 1 = 1 by linear_combination e, zpow_one]

theorem compatibleRoot_mul_pow_eq {t ρ : ℕ → F} {π : F} (hπ : π ≠ 0) (ht : ∀ n, t (n + 1) ^ primeToPPart₂ p (n + 1) = t n)
    (htD : ∀ n, t n ^ PartialProductDenominator p n = π) (hρ : ∀ a, ρ a ^ p ^ a = π) (hρe : ∀ a e, ρ (a + e) ^ p ^ e = ρ a)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) : rr p t ρ (n * d) ^ d = rr p t ρ n := by
  have hnd : 0 < n * d := Nat.mul_pos hn hd
  have hm := oc_pos_of_pos hp hn
  have hmd := oc_pos_of_pos hp hd
  have hT := Tm_pow_eq_of_coprime hp htD hm (coprime_primeToPart hp hn)
  have hR := hρ (vp p n)
  have e1 := bez hp hn
  have e2 := bez hp hnd
  have hoc : primeToPPart₂ p (n * d) = primeToPPart₂ p n * primeToPPart₂ p d := oc_mul_eq_mul hp
  have hv : vp p (n * d) = vp p n + vp p d := fac_mul hp hn hd
  have hTc : Tm p t (primeToPPart₂ p n * primeToPPart₂ p d) ^ primeToPPart₂ p d = Tm p t (primeToPPart₂ p n) :=
    Tm_mul_pow_eq_of_coprime hp ht hm hmd (coprime_primeToPart hp hn) (coprime_primeToPart hp hd)
  have hρc := hρe (vp p n) (vp p d)
  have hd' : ((d : ℕ) : ℤ) = ((p ^ vp p d : ℕ) : ℤ) * (primeToPPart₂ p d : ℤ) := by
    rw [← Nat.cast_mul]; exact congrArg _ (pow_factorization_mul_primeToPart hp d).symm
  rw [hoc, hv] at e2
  unfold rr
  rw [hoc, hv]
  set A' := Nat.gcdA (p ^ (vp p n + vp p d)) (primeToPPart₂ p n * primeToPPart₂ p d)
  set B' := Nat.gcdB (p ^ (vp p n + vp p d)) (primeToPPart₂ p n * primeToPPart₂ p d)
  rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, hd',
    show A' * (((p ^ vp p d : ℕ) : ℤ) * (primeToPPart₂ p d : ℤ)) = (primeToPPart₂ p d : ℤ) * (A' * ((p ^ vp p d : ℕ) : ℤ)) by ring,
    show B' * (((p ^ vp p d : ℕ) : ℤ) * (primeToPPart₂ p d : ℤ)) = ((p ^ vp p d : ℕ) : ℤ) * (B' * (primeToPPart₂ p d : ℤ)) by ring,
    zpow_mul, zpow_mul (ρ (vp p n + vp p d)), zpow_natCast, zpow_natCast, hTc, hρc]
  refine bezout_eq hπ hm (pow_pos hp.pos _) (Nat.Coprime.pow_left _ (coprime_primeToPart hp hn)) hT hR ?_ e1
  push_cast at e2 ⊢
  rw [pow_add] at e2
  linear_combination e2

end ArtinAllFieldsProofs.TrinomialRootField
