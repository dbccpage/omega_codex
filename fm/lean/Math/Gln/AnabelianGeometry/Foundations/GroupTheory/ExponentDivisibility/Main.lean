import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ExponentDivisibility.Statement
import Gln.AnabelianGeometry.Foundations.GroupTheory.ExponentDivisibility.PrimePowerDivisibilityKey

namespace PadicSections.G

theorem freeT5_holds : FreeT5 := by
  intro Nm Γ _ _ _ d₀ d₁ e hd₀ hd₁ he hfac deg be om B t₀ b ht₀ hb hbd hi t ht
  have hn₂0 : Fintype.card Γ ≠ 0 := Fintype.card_ne_zero
  have ho0 : orderOf (om t) ≠ 0 := (orderOf_pos (om t)).ne'
  have hod : orderOf (om t) ∣ Fintype.card Γ := orderOf_dvd_card
  rw [← orderOf_dvd_iff_pow_eq_one]
  apply (Nat.factorization_prime_le_iff_dvd ho0 (by omega)).1
  intro p hp
  by_cases hpn : p ∣ Fintype.card Γ
  swap
  · have : (orderOf (om t)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hpn (h.trans hod))
    omega
  have := Fact.mk hp
  have hpk : p ^ (orderOf (om t)).factorization p ∣ orderOf (om t) := Nat.ordProj_dvd _ p
  refine (hp.pow_dvd_iff_le_factorization (by omega)).1 ?_
  obtain ⟨hf0, hf1⟩ := hfac p hp hpn
  have hnd0 : Fintype.card Γ * d₁ ≠ 0 := by positivity
  have hke : (orderOf (om t)).factorization p < e := by
    have h1 : p ^ (orderOf (om t)).factorization p ∣ Fintype.card Γ * d₁ :=
      hpk.trans (hod.trans (dvd_mul_right _ _))
    have := (hp.pow_dvd_iff_le_factorization hnd0).1 h1
    omega
  have hqM : p ^ e ∣ ∏ r ∈ (Fintype.card Γ).primeFactors, r ^ e :=
    Finset.dvd_prod_of_mem _ (by simp [Nat.mem_primeFactors, hp, hpn, hn₂0])
  set π : ZMod (∏ r ∈ (Fintype.card Γ).primeFactors, r ^ e) →+* ZMod (p ^ e) :=
    ZMod.castHom hqM (ZMod (p ^ e)) with hπ
  set fD : Nm →* Multiplicative (ZMod (p ^ e)) :=
    (AddMonoidHom.toMultiplicative π.toAddMonoidHom).comp deg with hfD
  set fE : Nm →* Multiplicative (ZMod (p ^ e)) :=
    (AddMonoidHom.toMultiplicative π.toAddMonoidHom).comp be with hfE
  have hrel : ∀ x : Nm, ∃ i : ℕ, (i : ZMod (p ^ e)) * Multiplicative.toAdd (fE x)
      = Multiplicative.toAdd (fD x) ∧ (x ∈ B → om x ^ i = 1) := by
    intro x
    obtain ⟨i, h1, h2⟩ := hi x
    refine ⟨i, ?_, h2⟩
    have := congrArg π h1
    simpa [hfD, hfE, map_mul, map_natCast] using this
  have hker : ∀ x, fE x = 1 → fD x = 1 := by
    intro x hx
    obtain ⟨i, h1, -⟩ := hrel x
    rw [hx, toAdd_one, mul_zero] at h1
    exact toAdd_eq_zero.1 h1.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := fE.range)
  obtain ⟨t₁, ht₁⟩ := g.2
  obtain ⟨a, ha1, -⟩ := hrel t₁
  have hlin : ∀ x, Multiplicative.toAdd (fD x) = (a : ZMod (p ^ e)) * Multiplicative.toAdd (fE x) := by
    intro x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨fE x, x, rfl⟩)
    have hm' : fE t₁ ^ m = fE x := by
      have := congrArg Subtype.val hm
      simpa [ht₁] using this
    have hE : fE x = fE (t₁ ^ m) := by rw [map_zpow, hm']
    have hD : fD x = fD (t₁ ^ m) := by
      have h0 := hker (x * (t₁ ^ m)⁻¹) (by rw [map_mul, map_inv, ← hE, mul_inv_cancel])
      rw [map_mul, map_inv, mul_inv_eq_one] at h0
      exact h0
    rw [hD, hE, map_zpow fD, map_zpow fE, toAdd_zpow, toAdd_zpow, ← ha1]
    simp only [zsmul_eq_mul]
    ring
  have hNZ : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hDt : ∀ x, Multiplicative.toAdd (fD x) = π (Multiplicative.toAdd (deg x)) := fun x => rfl
  have hnz : ((Fintype.card Γ * d₁ : ℕ) : ZMod (p ^ e)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (hp.pow_dvd_iff_le_factorization hnd0).1 h
    omega
  obtain ⟨t', ht'B, ht'om, ht'D⟩ : ∃ t' ∈ B, om t' = om t ∧ Multiplicative.toAdd (fD t') ≠ 0 := by
    by_cases h0 : Multiplicative.toAdd (fD t) = 0
    · refine ⟨t * b ^ Fintype.card Γ, B.mul_mem ht (B.pow_mem hb _), ?_, ?_⟩
      · rw [map_mul, map_pow, pow_card_eq_one, mul_one]
      · rw [map_mul, toAdd_mul, h0, zero_add, map_pow, toAdd_pow, hDt, hbd, map_natCast,
          nsmul_eq_mul]
        push_cast at hnz
        exact hnz
    · exact ⟨t, ht, rfl, h0⟩
  obtain ⟨i', hi'1, hi'2⟩ := hrel t'
  have hoi : orderOf (om t) ∣ i' :=
    orderOf_dvd_of_pow_eq_one (by rw [← ht'om]; exact hi'2 ht'B)
  have hki : (p:ℤ) ^ (orderOf (om t)).factorization p ∣ (i':ℤ) := by
    exact_mod_cast hpk.trans hoi
  have hY : (((ZMod.cast (Multiplicative.toAdd (fE t')) : ℤ)) : ZMod (p ^ e))
      = Multiplicative.toAdd (fE t') := ZMod.intCast_zmod_cast _
  have hka : (p:ℤ) ^ (orderOf (om t)).factorization p ∣ (a:ℤ) := by
    apply freeT5Key_dvd p e _ (a:ℤ) (i':ℤ) (ZMod.cast (Multiplicative.toAdd (fE t'))) hki
    · intro h
      apply ht'D
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd
        ((a:ℤ) * ZMod.cast (Multiplicative.toAdd (fE t'))) (p ^ e)).2 (by exact_mod_cast h)
      rw [hlin]
      push_cast at h'
      exact h'
    · have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd
        (((a:ℤ) - i') * ZMod.cast (Multiplicative.toAdd (fE t'))) (p ^ e)).1
        (by push_cast; rw [sub_mul, hi'1, ← hlin, sub_self])
      exact_mod_cast h'
  have hX : (((ZMod.cast (Multiplicative.toAdd (fE t₀)) : ℤ)) : ZMod (p ^ e))
      = Multiplicative.toAdd (fE t₀) := ZMod.intCast_zmod_cast _
  have h0 : ((p ^ e : ℕ) : ℤ) ∣ (d₀:ℤ) - a * ZMod.cast (Multiplicative.toAdd (fE t₀)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hlin, hDt, ht₀, map_natCast, sub_self]
  have hq' : (p:ℤ) ^ (orderOf (om t)).factorization p ∣ ((p ^ e : ℕ) : ℤ) := by
    push_cast; exact pow_dvd_pow _ hke.le
  have h3 := dvd_add (hq'.trans h0)
    (dvd_mul_of_dvd_left hka (ZMod.cast (Multiplicative.toAdd (fE t₀)) : ℤ))
  rw [sub_add_cancel] at h3
  exact_mod_cast h3

end PadicSections.G
