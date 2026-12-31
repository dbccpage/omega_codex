import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section CTameHelpers

variable {R G : Type} [CommRing R] [Group G] [MulSemiringAction G R] {P : Ideal R}

theorem smul_mem_ideal_pow_of_stable (σ : G) (hσ : ∀ x ∈ P, σ • x ∈ P) (j : ℕ) : ∀ x ∈ P ^ j, σ • x ∈ P ^ j := by
  intro x hx
  have h1 : P ≤ P.comap (MulSemiringAction.toRingHom G R σ) := fun y hy => hσ y hy
  exact Ideal.le_comap_pow (K := P) (f := MulSemiringAction.toRingHom G R σ) j
    (Ideal.pow_right_mono h1 j hx)

theorem pow_smul_mem_ideal_pow_of_stable (σ : G) (hσ : ∀ x ∈ P, σ • x ∈ P) (k j : ℕ) :
    ∀ x ∈ P ^ j, (σ ^ k) • x ∈ P ^ j := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ, mul_smul]
    exact ih _ (smul_mem_ideal_pow_of_stable σ hσ j x hx)

theorem smul_notMem_ideal_pow_of_stable [Finite G] (σ : G) (hσ : ∀ x ∈ P, σ • x ∈ P) (j : ℕ) {y : R}
    (hy : y ∉ P ^ j) : σ • y ∉ P ^ j := by
  intro h
  have hm : 0 < orderOf σ := orderOf_pos σ
  have e : σ ^ (orderOf σ - 1) * σ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hm, pow_orderOf_eq_one]
  apply hy
  have := pow_smul_mem_ideal_pow_of_stable σ hσ (orderOf σ - 1) j _ h
  rwa [← mul_smul, e, one_smul] at this

theorem mul_mem_ideal_pow_add (a b : ℕ) {x y : R} (hx : x ∈ P ^ a) (hy : y ∈ P ^ b) : x * y ∈ P ^ (a + b) := by
  rw [pow_add]; exact Ideal.mul_mem_mul hx hy

theorem mem_maximal_pow_of_mul_mem_of_notMem [hP : P.IsMaximal] {a y : R} (ha : a ∉ P) (k : ℕ) (h : y * a ∈ P ^ k) :
    y ∈ P ^ k := by
  rcases k with _ | k
  · simp
  · have hrad : (P ^ (k + 1)).radical = P := by
      rw [Ideal.radical_pow (I := P) (n := k + 1) (by omega), hP.isPrime.radical]
    have hprim : (P ^ (k + 1)).IsPrimary :=
      Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact hP)
    rcases (Ideal.isPrimary_iff.mp hprim).2 h with h1 | h1
    · exact h1
    · rw [hrad] at h1; exact absurd h1 ha

theorem tameInertia_smul_sub_pow_mul_mem_pow_succ (σ : G) (hσ : ∀ x, σ • x - x ∈ P) {π c : R}
    (hspan : ∀ y ∈ P, ∃ a e, e ∈ P ^ 2 ∧ y = a * π + e) (hπ : π ∈ P)
    (hc : σ • π - c * π ∈ P ^ 2) : ∀ i, ∀ x ∈ P ^ i, σ • x - c ^ i * x ∈ P ^ (i + 1) := by
  have hσP : ∀ x ∈ P, σ • x ∈ P := fun x hx => by simpa using P.add_mem (hσ x) hx
  have h2 := smul_mem_ideal_pow_of_stable σ hσP 2
  have base1 : ∀ y ∈ P, σ • y - c * y ∈ P ^ 2 := by
    intro y hy
    obtain ⟨a, e, he, rfl⟩ := hspan y hy
    have e1 : σ • (a * π + e) - c * (a * π + e)
        = (σ • a - a) * (σ • π) + a * (σ • π - c * π) + (σ • e - c * e) := by
      rw [smul_add, smul_mul']; ring
    rw [e1]
    refine add_mem (add_mem ?_ (Ideal.mul_mem_left _ _ hc))
      (sub_mem (h2 e he) (Ideal.mul_mem_left _ _ he))
    rw [pow_two]; exact Ideal.mul_mem_mul (hσ a) (hσP π hπ)
  intro i
  induction i with
  | zero => intro x _; simpa using hσ x
  | succ i ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun r => σ • r - c ^ (i + 1) * r ∈ P ^ (i + 1 + 1))
      hx ?_ ?_
    · intro y hy z hz
      have hu := ih y hy
      have hv := base1 z hz
      have e1 : σ • (y * z) - c ^ (i + 1) * (y * z)
          = (σ • y - c ^ i * y) * (σ • z - c * z) + c ^ i * (y * (σ • z - c * z))
            + c * ((σ • y - c ^ i * y) * z) := by
        rw [smul_mul']; ring
      show σ • (y * z) - c ^ (i + 1) * (y * z) ∈ P ^ (i + 1 + 1)
      rw [e1]
      refine add_mem (add_mem ?_ (Ideal.mul_mem_left _ _ ?_)) (Ideal.mul_mem_left _ _ ?_)
      · exact Ideal.pow_le_pow_right (by omega) (mul_mem_ideal_pow_add (i + 1) 2 hu hv)
      · exact Ideal.pow_le_pow_right (by omega) (mul_mem_ideal_pow_add i 2 hy hv)
      · exact Ideal.pow_le_pow_right (by omega) (mul_mem_ideal_pow_add (i + 1) 1 hu (by rwa [pow_one]))
    · intro a b ha hb
      have e : σ • (a + b) - c ^ (i + 1) * (a + b)
          = (σ • a - c ^ (i + 1) * a) + (σ • b - c ^ (i + 1) * b) := by rw [smul_add]; ring
      show σ • (a + b) - c ^ (i + 1) * (a + b) ∈ P ^ (i + 1 + 1)
      rw [e]; exact add_mem ha hb

theorem pow_smul_sub_pow_mul_mem_pow_succ (σ : G) (i : ℕ) (d : R) (h : ∀ x ∈ P ^ i, σ • x - d * x ∈ P ^ (i + 1)) :
    ∀ k, ∀ x ∈ P ^ i, (σ ^ k) • x - d ^ k * x ∈ P ^ (i + 1) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hx' : σ • x ∈ P ^ i := by
      have := (P ^ i).add_mem (Ideal.pow_le_pow_right (Nat.le_succ i) (h x hx))
        (Ideal.mul_mem_left _ d hx)
      simpa using this
    have e : (σ ^ (k + 1)) • x - d ^ (k + 1) * x
        = ((σ ^ k) • (σ • x) - d ^ k * (σ • x)) + d ^ k * (σ • x - d * x) := by
      rw [pow_succ, mul_smul]; ring
    rw [e]
    exact add_mem (ih _ hx') (Ideal.mul_mem_left _ _ (h x hx))

theorem tameInertia_smul_sub_mem_pow_of_orderOf_notMem [P.IsMaximal] (ρ : G) (hm : ((orderOf ρ : ℕ) : R) ∉ P)
    (hgr : ∀ i, ∀ x ∈ P ^ i, ρ • x - x ∈ P ^ (i + 1)) : ∀ i, ∀ x : R, ρ • x - x ∈ P ^ i := by
  have hgrk : ∀ i k, ∀ y ∈ P ^ i, (ρ ^ k) • y - y ∈ P ^ (i + 1) := by
    intro i k
    induction k with
    | zero => intro y _; simp
    | succ k ih =>
      intro y hy
      have hy' : ρ • y ∈ P ^ i := by
        have := (P ^ i).add_mem (Ideal.pow_le_pow_right (Nat.le_succ i) (hgr i y hy)) hy
        simpa using this
      have e : (ρ ^ (k + 1)) • y - y = ((ρ ^ k) • (ρ • y) - ρ • y) + (ρ • y - y) := by
        rw [pow_succ, mul_smul]; ring
      rw [e]
      exact add_mem (ih _ hy') (hgr i y hy)
  intro i
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    have hd := ih x
    have hj : ∀ j : ℕ, (ρ ^ j) • x - x - (j : R) * (ρ • x - x) ∈ P ^ (i + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have hx : ρ • x = x + (ρ • x - x) := by ring
        have e : (ρ ^ (j + 1)) • x - x - ((j + 1 : ℕ) : R) * (ρ • x - x)
            = ((ρ ^ j) • x - x - (j : R) * (ρ • x - x))
              + ((ρ ^ j) • (ρ • x - x) - (ρ • x - x)) := by
          rw [pow_succ, mul_smul, smul_sub]; push_cast; ring
        rw [e]
        exact add_mem ihj (hgrk i j _ hd)
    have hm' := hj (orderOf ρ)
    rw [pow_orderOf_eq_one, one_smul, sub_self, zero_sub, neg_mem_iff] at hm'
    exact mem_maximal_pow_of_mul_mem_of_notMem hm (i + 1) (by rwa [mul_comm] at hm')

end CTameHelpers

theorem inertia_pow_eq_one {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (ab : ∀ σ τ : L ≃ₐ[F] L, σ * τ = τ * σ) (P : Ideal (𝓞 L)) [P.IsMaximal] (τ : L ≃ₐ[F] L)
    (h : ∀ x y : 𝓞 L, (y : L) = τ x → y - x ∈ P) (ho : ((orderOf τ : ℕ) : 𝓞 L) ∉ P) :
    τ ^ (Ideal.absNorm (P.under (𝓞 F)) - 1) = 1 := by
  have hq : Ideal.absNorm (P.under (𝓞 F)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hq]
  set q := Nat.card (𝓞 F ⧸ P.under (𝓞 F)) with hqdef
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · rw [hq0]; simp
  have hPmax : P.IsMaximal := inferInstance
  have hGal : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := inferInstance
  have hτ : ∀ x : 𝓞 L, τ • x - x ∈ P := fun x => h x (τ • x) rfl
  have hτP : ∀ x ∈ P, τ • x ∈ P := fun x hx => by simpa using P.add_mem (hτ x) hx
  set φ := arithFrobAt (𝓞 F) (L ≃ₐ[F] L) P with hφdef
  have hφ : IsArithFrobAt (𝓞 F) φ P := IsArithFrobAt.arithFrobAt (𝓞 F) (L ≃ₐ[F] L) P
  have hφx : ∀ x : 𝓞 L, φ • x - x ^ q ∈ P := fun x => hφ x
  have hφP : ∀ x ∈ P, φ • x ∈ P := fun x hx => by
    simpa using P.add_mem (hφx x) (Ideal.pow_mem_of_mem P hx q hqpos)
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPmax
    (NumberField.RingOfIntegers.not_isField L)
  obtain ⟨π, hπ, hπ2⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hP0 1)
  have hsup : Ideal.span {π} ⊔ P ^ 2 = P := by
    have hle : Ideal.span {π} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hπ) (Ideal.pow_le_self two_ne_zero)
    have hlt : P ^ (1 + 1) < Ideal.span {π} ⊔ P ^ 2 := by
      refine lt_of_le_of_ne le_sup_right (fun hEq => hπ2 ?_)
      have := Ideal.mem_sup_left (S := Ideal.span {π}) (T := P ^ 2) (Ideal.mem_span_singleton_self π)
      rw [← hEq] at this; simpa using this
    have := Ideal.eq_prime_pow_of_succ_lt_of_le hP0 hlt (by simpa using hle)
    simpa using this
  have hspan : ∀ y ∈ P, ∃ a e, e ∈ P ^ 2 ∧ y = a * π + e := by
    intro y hy
    rw [← hsup] at hy
    obtain ⟨u, hu, e, he, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    exact ⟨a, e, he, rfl⟩
  obtain ⟨c, e, he, hce⟩ := hspan (τ • π) (hτP π hπ)
  have hc : τ • π - c * π ∈ P ^ 2 := by rw [hce]; simpa using he
  have hcP : c ∉ P := by
    intro hcP
    apply smul_notMem_ideal_pow_of_stable τ hτP 2 hπ2
    rw [hce]
    refine add_mem ?_ he
    rw [pow_two]; exact Ideal.mul_mem_mul hcP hπ
  have hφπ : φ • π ∈ P := hφP π hπ
  have hφπ2 : φ • π ∉ P ^ 2 := smul_notMem_ideal_pow_of_stable φ hφP 2 hπ2
  have hgr := tameInertia_smul_sub_pow_mul_mem_pow_succ τ hτ hspan hπ hc
  have h1 : τ • (φ • π) - c * (φ • π) ∈ P ^ 2 := by
    simpa using hgr 1 (φ • π) (by rwa [pow_one])
  have hcomm : τ • (φ • π) = φ • (τ • π) := by rw [← mul_smul, ← mul_smul, ab]
  have h2 : φ • (τ • π) - c ^ q * (φ • π) ∈ P ^ 2 := by
    have e1 : φ • (τ • π) - c ^ q * (φ • π) = (φ • c - c ^ q) * (φ • π) + φ • e := by
      rw [hce, smul_add, smul_mul']; ring
    rw [e1]
    refine add_mem ?_ (smul_mem_ideal_pow_of_stable φ hφP 2 e he)
    rw [pow_two]; exact Ideal.mul_mem_mul (hφx c) hφπ
  have hcq : c ^ q - c ∈ P := by
    by_contra hne
    apply hφπ2
    apply mem_maximal_pow_of_mul_mem_of_notMem hne 2
    have e2 : φ • π * (c ^ q - c) = (τ • (φ • π) - c * (φ • π)) - (φ • (τ • π) - c ^ q * (φ • π)) := by
      rw [hcomm]; ring
    rw [e2]; exact sub_mem h1 h2
  have hcq1 : c ^ (q - 1) - 1 ∈ P := by
    have e3 : c * (c ^ (q - 1) - 1) = c ^ q - c := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqpos]
    rcases hPmax.isPrime.mem_or_mem (show c * (c ^ (q - 1) - 1) ∈ P by rw [e3]; exact hcq) with h3 | h3
    · exact absurd h3 hcP
    · exact h3
  have hmk : Ideal.Quotient.mk P (c ^ (q - 1)) = 1 := by
    rw [← map_one (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq.mpr hcq1
  have hρgr : ∀ i, ∀ x ∈ P ^ i, (τ ^ (q - 1)) • x - x ∈ P ^ (i + 1) := by
    intro i x hx
    have hA := pow_smul_sub_pow_mul_mem_pow_succ τ i (c ^ i) (hgr i) (q - 1) x hx
    have hB : (c ^ i) ^ (q - 1) - 1 ∈ P := by
      apply Ideal.Quotient.eq.mp
      rw [← pow_mul, mul_comm i (q - 1), pow_mul, map_pow, hmk, one_pow, map_one]
    have e4 : (τ ^ (q - 1)) • x - x
        = ((τ ^ (q - 1)) • x - (c ^ i) ^ (q - 1) * x) + ((c ^ i) ^ (q - 1) - 1) * x := by ring
    rw [e4]
    refine add_mem hA ?_
    rw [pow_succ']; exact Ideal.mul_mem_mul hB hx
  have hm : ((orderOf (τ ^ (q - 1)) : ℕ) : 𝓞 L) ∉ P := by
    intro hin
    obtain ⟨k, hk⟩ := orderOf_pow_dvd (x := τ) (q - 1)
    apply ho
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hin
  have hkill := tameInertia_smul_sub_mem_pow_of_orderOf_notMem (τ ^ (q - 1)) hm hρgr
  have hfix : ∀ x : 𝓞 L, (τ ^ (q - 1)) • x = x := by
    intro x
    have hmem : (τ ^ (q - 1)) • x - x ∈ ⨅ i : ℕ, P ^ i := Submodule.mem_iInf _ |>.mpr fun i => hkill i x
    rw [Ideal.iInf_pow_eq_bot_of_isDomain (I := P) hPmax.ne_top, Ideal.mem_bot, sub_eq_zero] at hmem
    exact hmem
  haveI := hGal.faithful
  exact FaithfulSMul.eq_of_smul_eq_smul (α := 𝓞 L) fun x => by rw [one_smul]; exact hfix x

end MumfordTateTateForms
