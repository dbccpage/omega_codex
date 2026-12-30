import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Filter

namespace InvolutionEvenFunctions

variable [UptoOdd]

section Field

variable {F Y : Type} [Field F] [Algebra ℂ F] (V : Places F Y)

private lemma divisor_pow_nsmul (f : F) (n : ℕ) : V.dv (f ^ n) = n • V.dv f := by
  have h := V.places_divisor_zpow f (n : ℤ)
  rw [zpow_natCast, natCast_zsmul] at h
  exact h

omit [UptoOdd] in
private lemma divisor_prod₂ {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) ≠ 0 ∧ V.dv (∏ i ∈ s, f i) = ∑ i ∈ s, V.dv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simpa using V.const 1
  | insert j s hj ih =>
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h0 := hf j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨mul_ne_zero h0 hs.1, by rw [V.mul _ _ h0 hs.1, hs.2]⟩

private lemma divisor_aeval_at_simple_pole {x : F} (hx : x ≠ 0) {R : Y} (hxR : V.dv x R = -1) :
    ∀ (d : ℕ) (p : Polynomial ℂ), p ≠ 0 → p.natDegree = d →
      Polynomial.aeval x p ≠ 0 ∧ V.dv (Polynomial.aeval x p) R = -(d : ℤ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hp hd
  set t : F := algebraMap ℂ F p.leadingCoeff * x ^ d with ht_def
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  have hc0 : algebraMap ℂ F p.leadingCoeff ≠ 0 := by
    simpa using hlc
  have ht0 : t ≠ 0 := mul_ne_zero hc0 (pow_ne_zero _ hx)
  have htR : V.dv t R = -(d : ℤ) := by
    rw [ht_def, V.mul _ _ hc0 (pow_ne_zero _ hx), V.const, divisor_pow_nsmul]
    simp [hxR]
  have hsplit : Polynomial.aeval x p = Polynomial.aeval x p.eraseLead + t := by
    conv_lhs => rw [← p.eraseLead_add_C_mul_X_pow]
    simp [ht_def, hd]
  rcases p.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
  · by_cases he : p.eraseLead = 0
    · rw [hsplit, he]
      simpa using ⟨ht0, htR⟩
    · obtain ⟨he0, heR⟩ := ih _ (hd ▸ hlt) p.eraseLead he rfl
      have hlt' : V.dv t R < V.dv (Polynomial.aeval x p.eraseLead) R := by
        rw [htR, heR]
        have := hd ▸ hlt
        omega
      obtain ⟨hs0, hsR⟩ := V.places_divisor_add_of_lt ht0 he0 hlt'
      rw [hsplit, add_comm]
      exact ⟨hs0, hsR.trans htR⟩
  · rw [hsplit, h0]
    simpa using ⟨ht0, htR⟩

private lemma poly_of_fixed [Nonempty Y] (τ : F ≃ₐ[ℂ] F) (σ : Y → Y)
    (hτ : ∀ f P, V.dv (τ f) P = V.dv f (σ P)) {x : F} (hx0 : x ≠ 0) (hx : τ x = x) {R : Y}
    (hxR : V.dv x R = -1) (hxo : ∀ Q, Q ≠ R → Q ≠ σ R → 0 ≤ V.dv x Q) (n : ℕ) :
    ∀ f, f ≠ 0 → τ f = f → (∀ Q, Q ≠ R → Q ≠ σ R → 0 ≤ V.dv f Q) → -(n : ℤ) ≤ V.dv f R →
      ∃ p : Polynomial ℂ, f = Polynomial.aeval x p := by
  have hxσ : V.dv x (σ R) = -1 := by rw [← hτ, hx, hxR]
  induction n with
  | zero =>
    intro f hf0 hf hfo hfR
    have hmem : f ∈ V.L 0 := by
      refine (V.mem_L).2 (Or.inr fun Q => ?_)
      simp only [add_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases h1 : Q = R
      · subst h1; simpa using hfR
      by_cases h2 : Q = σ R
      · subst h2; rw [← hτ, hf]; simpa using hfR
      exact hfo Q h1 h2
    obtain ⟨r, hr⟩ := (V.L_zero).1 hmem
    exact ⟨Polynomial.C r, by simp [hr]⟩
  | succ n ih =>
    intro f hf0 hf hfo hfR
    by_cases hfR' : -(n : ℤ) ≤ V.dv f R
    · exact ih f hf0 hf hfo hfR'
    have hfRe : V.dv f R = -((n + 1 : ℕ) : ℤ) := by push_cast at hfR ⊢; omega
    have hxn : x ^ (n + 1) ≠ 0 := pow_ne_zero _ hx0
    have hxnR : V.dv (x ^ (n + 1)) R = -((n + 1 : ℕ) : ℤ) := by
      rw [divisor_pow_nsmul]; simp [hxR]
    set u := f * (x ^ (n + 1))⁻¹ with hu
    have hu0 : V.dv u R = 0 := by
      rw [hu, V.mul _ _ hf0 (inv_ne_zero hxn), V.places_divisor_inv]
      simp [hfRe, hxnR]
    have hfu : f = u * x ^ (n + 1) := by rw [hu, mul_assoc, inv_mul_cancel₀ hxn, mul_one]
    obtain ⟨r, hr⟩ := V.val u R hu0
    set g := f - algebraMap ℂ F r * x ^ (n + 1) with hg
    have hlead : Polynomial.aeval x (Polynomial.C r * Polynomial.X ^ (n + 1)) =
        algebraMap ℂ F r * x ^ (n + 1) := by simp
    by_cases hg0 : g = 0
    · exact ⟨Polynomial.C r * Polynomial.X ^ (n + 1), by rw [hlead]; exact sub_eq_zero.1 hg0⟩
    have hgu : g = (u - algebraMap ℂ F r) * x ^ (n + 1) := by rw [hg, hfu]; ring
    have huc : u - algebraMap ℂ F r ≠ 0 := by
      intro h; apply hg0; rw [hgu, h, zero_mul]
    have hpos : 0 < V.dv (u - algebraMap ℂ F r) R := by
      rcases hr with h | h
      · exact absurd (sub_eq_zero.2 h) huc
      · exact h
    have hgR : -(n : ℤ) ≤ V.dv g R := by
      rw [hgu, V.mul _ _ huc hxn, Finsupp.add_apply, hxnR]
      push_cast
      omega
    have hgτ : τ g = g := by
      rw [hg, map_sub, hf, map_mul, map_pow, AlgEquiv.commutes, hx]
    have hgo : ∀ Q, Q ≠ R → Q ≠ σ R → 0 ≤ V.dv g Q := by
      intro Q h1 h2
      by_cases hr0 : r = 0
      · have : g = f := by rw [hg, hr0]; simp
        rw [this]; exact hfo Q h1 h2
      have hc0 : algebraMap ℂ F r * x ^ (n + 1) ≠ 0 :=
        mul_ne_zero (by simpa using hr0) hxn
      have hadd := V.add f (-(algebraMap ℂ F r * x ^ (n + 1))) Q hf0 (neg_ne_zero.2 hc0)
        (by rw [← sub_eq_add_neg]; exact hg0)
      rw [← sub_eq_add_neg, ← hg, V.places_divisor_neg, V.mul _ _ (by simpa using hr0) hxn, V.const,
        divisor_pow_nsmul] at hadd
      have h3 := hfo Q h1 h2
      have h4 := hxo Q h1 h2
      simp only [zero_add, Finsupp.smul_apply] at hadd
      have h5 : 0 ≤ ((n + 1 : ℕ) : ℤ) * V.dv x Q := by positivity
      exact le_trans (le_min h3 h5) hadd
    obtain ⟨p, hp⟩ := ih g hg0 hgτ hgo hgR
    refine ⟨p + Polynomial.C r * Polynomial.X ^ (n + 1), ?_⟩
    rw [map_add, hlead, ← hp, hg]
    ring

end Field

omit [UptoOdd] in
private lemma ord_eq_of_cofinite {S : Surf} {a b : S.C → ℂ} {p : ℤ} (h : a =ᶠ[cofinite] b)
    (P : S.C) : S.ord p a P = S.ord p b P :=
  Surf.ord_congr (h.filter_mono (Surf.nhdsNE_le_cofinite P))

omit [UptoOdd] in
private lemma ord_eq_divisor {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} (hf : f ≠ 0) {b : S.C → ℂ}
    (h : b =ᶠ[cofinite] Φ.r f) (P : S.C) : S.ord 0 b P = Φ.V.dv f P :=
  (ord_eq_of_cofinite h P).trans ((Φ.div f hf).2 P)

private lemma fixed_of_inv {S : Surf} (Φ : S.MeromorphicFunctionField₃) {σ : S.C ≃ₜ S.C} {τ : Φ.F ≃ₐ[ℂ] Φ.F}
    (hτ : ∀ f, Φ.r (τ f) =ᶠ[cofinite] fun P => Φ.r f (σ P)) {f : Φ.F} {a : S.C → ℂ}
    (hf : Φ.r f =ᶠ[cofinite] a) (ha : (fun P => a (σ P)) =ᶠ[cofinite] a) : τ f = f :=
  Φ.eq_of_r ((hτ f).trans ((hf.comp_tendsto σ.injective.tendsto_cofinite).trans (ha.trans hf.symm)))

end InvolutionEvenFunctions

open InvolutionEvenFunctions in
theorem involutionEvenLemmas_holds : InvolutionEvenLemmasOf := by
  intro _
  refine ⟨?_⟩
  intro W _ _ _ Λ _ c e σ h R hR X hX hd a ha hσ
  classical
  obtain ⟨hRR, -, hoff⟩ := Curve.Invol.facts h hR hX hd
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ c.toSurf
  obtain ⟨τ, hτ⟩ := Φ.exists_aut h.iso
  obtain ⟨x, hxX⟩ := Φ.onto X hX.1
  obtain ⟨A, hAa⟩ := Φ.onto a ha
  have hnot : ∀ᶠ P in cofinite, P ≠ R ∧ P ≠ σ R :=
    (eventually_cofinite_ne R).and (eventually_cofinite_ne (σ R))
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 := ord_eq_of_cofinite (p := 0) hxX (R)
    rw [h0, Φ.r_zero, (hRR R (Or.inl rfl)).1] at h1
    symm at h1
    have htop : c.ord 0 (fun _ => (0 : ℂ)) R = ⊤ :=
      meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun z => by
        simp [Surf.rd, Surf.pull])
    rw [htop] at h1
    exact WithTop.coe_ne_top h1
  have hxd : ∀ Q, c.ord 0 X Q = Φ.V.dv x Q := ord_eq_divisor Φ hx0 hxX.symm
  have hxR : Φ.V.dv x R = -1 := by
    have := (hxd R).symm.trans (hRR R (Or.inl rfl)).1
    exact_mod_cast this
  have hxo : ∀ Q, Q ≠ R → Q ≠ σ R → 0 ≤ Φ.V.dv x Q := by
    intro Q h1 h2
    have := (hoff Q h1 h2).1.meromorphicOrderAt_nonneg
    change 0 ≤ c.ord 0 X Q at this
    rw [hxd] at this
    exact_mod_cast this
  have hxτ : τ x = x :=
    fixed_of_inv Φ (fun f => (hτ f).1) hxX
      (hnot.mono fun P hP => (hoff P hP.1 hP.2).2.1)
  have hAτ : τ A = A := fixed_of_inv Φ (fun f => (hτ f).1) hAa hσ
  have hτd : ∀ f P, Φ.V.dv (τ f) P = Φ.V.dv f (σ P) := fun f => (hτ f).2
  have hev : ∀ p : Polynomial ℂ, Φ.r (Polynomial.aeval x p) =ᶠ[cofinite] fun P => p.eval (X P) :=
    fun p => (Φ.r_aeval p x).trans (hxX.fun_comp p.eval)
  have hpoly : ∀ B : Φ.F, B ≠ 0 → τ B = B → (∀ Q, Q ≠ R → Q ≠ σ R → 0 ≤ Φ.V.dv B Q) →
      ∃ p : Polynomial ℂ, B = Polynomial.aeval x p := fun B hB0 hBτ hBo =>
    poly_of_fixed Φ.V τ σ hτd hx0 hxτ hxR hxo (-Φ.V.dv B R).toNat B hB0 hBτ hBo
      (by omega)
  by_cases hA0 : A = 0
  · have ha0 : a =ᶠ[cofinite] fun _ => 0 := by
      rw [hA0, Φ.r_zero] at hAa; exact hAa.symm
    refine ⟨⟨0, 1, one_ne_zero, ha0.trans (Eventually.of_forall fun P => by simp)⟩, fun _ =>
      ⟨0, ha0.trans (Eventually.of_forall fun P => by simp), fun h => absurd rfl h⟩⟩
  have hAd : ∀ Q, c.ord 0 a Q = Φ.V.dv A Q := ord_eq_divisor Φ hA0 hAa.symm
  refine ⟨?_, fun hpo => ?_⟩
  swap
  · obtain ⟨p, hp⟩ := hpoly A hA0 hAτ fun Q h1 h2 => by
      have := hpo Q h1 h2
      rw [hAd] at this
      exact_mod_cast this
    refine ⟨p, hAa.symm.trans (hp ▸ hev p), fun hp0 => ?_⟩
    rw [hAd, hp, (divisor_aeval_at_simple_pole Φ.V hx0 hxR p.natDegree p hp0 rfl).2]
  obtain ⟨y, hy⟩ : ∃ y : c.C → Φ.F, ∀ P, y P = x - algebraMap ℂ Φ.F (X P) := ⟨_, fun _ => rfl⟩
  have hy0 : ∀ P, y P ≠ 0 := by
    intro P h0
    have h2 := hxR
    rw [sub_eq_zero.1 ((hy P).symm.trans h0), Φ.V.const] at h2
    simp at h2
  have hyo : ∀ P, P ≠ R → P ≠ σ R → ∀ Q, Q ≠ R → Q ≠ σ R →
      0 ≤ Φ.V.dv (y P) Q ∧ (Q = P → 1 ≤ Φ.V.dv (y P) Q) := by
    intro P h1 h2 Q h3 h4
    have hr : (fun Q => X Q - X P) =ᶠ[cofinite] Φ.r (y P) := by
      filter_upwards [hxX, Φ.r_sub x (algebraMap ℂ Φ.F (X P))] with Q' e1 e2
      rw [hy, e2, Φ.const, e1]
    have e3 := ord_eq_divisor Φ (hy0 P) hr Q
    rw [(hd P h1 h2).2 Q] at e3
    have e4 : Φ.V.dv (y P) Q = (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R}) Q := by exact_mod_cast e3.symm
    have e5 : Multiset.count Q {R, σ R} = 0 := Multiset.count_eq_zero.2 (by simp [h3, h4])
    rw [e4, Finsupp.sub_apply, multisetDivisor_apply, multisetDivisor_apply, e5]
    refine ⟨by simp, fun hQ => ?_⟩
    have e6 : 0 < Multiset.count Q {P, σ P} := Multiset.count_pos.2 (by simp [hQ])
    simp only [Nat.cast_zero, sub_zero]
    exact_mod_cast e6
  set N : ℕ := ∑ Q ∈ (Φ.V.dv A).support, (Φ.V.dv A Q).natAbs with hN
  have hNle : ∀ Q, -Φ.V.dv A Q ≤ N := by
    intro Q
    by_cases hQ : Q ∈ (Φ.V.dv A).support
    · have e1 := Finset.single_le_sum (f := fun Q => (Φ.V.dv A Q).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
      have e2 : -Φ.V.dv A Q ≤ ((Φ.V.dv A Q).natAbs : ℤ) := by omega
      exact e2.trans (by exact_mod_cast e1)
    · rw [Finsupp.notMem_support_iff.1 hQ]; simp
  set T := (Φ.V.dv A).support.filter fun Q => Q ≠ R ∧ Q ≠ σ R with hT
  set q : Polynomial ℂ := ∏ P ∈ T, (Polynomial.X - Polynomial.C (X P)) ^ N with hq
  have hdq : Polynomial.aeval x q = ∏ P ∈ T, y P ^ N := by simp [hq, hy]
  obtain ⟨hd0, hdd⟩ := divisor_prod₂ Φ.V T (fun P => y P ^ N) fun P _ => pow_ne_zero _ (hy0 P)
  rw [← hdq] at hd0 hdd
  have hq0 : q ≠ 0 := by rintro h0; rw [h0, map_zero] at hd0; exact hd0 rfl
  have hτq : τ (Polynomial.aeval x q) = Polynomial.aeval x q := by
    rw [hdq]
    simp [hy, hxτ]
  set B := Polynomial.aeval x q * A with hB
  have hB0 : B ≠ 0 := mul_ne_zero hd0 hA0
  have hBτ : τ B = B := by rw [hB, map_mul, hτq, hAτ]
  have hBo : ∀ Q, Q ≠ R → Q ≠ σ R → 0 ≤ Φ.V.dv B Q := by
    intro Q h1 h2
    rw [hB, Φ.V.mul _ _ hd0 hA0, Finsupp.add_apply, hdd, Finsupp.finsetSum_apply]
    have hterm : ∀ P ∈ T, 0 ≤ Φ.V.dv (y P ^ N) Q := by
      intro P hP
      have hP' := (Finset.mem_filter.1 hP).2
      rw [divisor_pow_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
      exact mul_nonneg (by positivity) (hyo P hP'.1 hP'.2 Q h1 h2).1
    by_cases hQT : Q ∈ T
    · have e1 := Finset.single_le_sum hterm hQT
      have e2 : (N : ℤ) ≤ Φ.V.dv (y Q ^ N) Q := by
        rw [divisor_pow_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
        have := (hyo Q h1 h2 Q h1 h2).2 rfl
        nlinarith
      have e3 := hNle Q
      omega
    · have e1 : Φ.V.dv A Q = 0 := by
        by_contra hne
        exact hQT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, h1, h2⟩)
      rw [e1, add_zero]
      exact Finset.sum_nonneg hterm
  obtain ⟨p, hp⟩ := hpoly B hB0 hBτ hBo
  have hA : A = Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ := by
    rw [← hp, hB, mul_comm, inv_mul_cancel_left₀ hd0]
  refine ⟨p, q, hq0, ?_⟩
  filter_upwards [hAa, Φ.mul (Polynomial.aeval x p) (Polynomial.aeval x q)⁻¹,
    Φ.r_inv (Polynomial.aeval x q), hev p, hev q] with P e1 e2 e3 e4 e5
  rw [← e1, hA, e2, Pi.mul_apply, e3, e4, e5, div_eq_mul_inv]

end AbcNumberFields.Torelli
