import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.OrbitSum

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions Equiv
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem orb_pow_inv {X : Type} (σ : Perm X) (f : X → ℂ_[p]) (h : ∀ x, f (σ x) = f x) :
    ∀ (k : ℕ) x, f ((σ ^ k) x) = f x := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih => intro x; rw [pow_succ, Perm.mul_apply, ih, h]

@[reducible] def orb_act {X : Type} (m : ℕ) [NeZero m] (σ τ : Perm X) (hc : Commute σ τ)
    (hσ : σ ^ m = 1) (hτ : τ ^ m = 1) : MulAction (Multiplicative (ZMod m × ZMod m)) X where
  smul g x := (σ ^ (Multiplicative.toAdd g).1.val * τ ^ (Multiplicative.toAdd g).2.val) x
  one_smul x := by
    show (σ ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod m × ZMod m))).1.val *
      τ ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod m × ZMod m))).2.val) x = x
    simp
  mul_smul g h x := by
    show (σ ^ (Multiplicative.toAdd (g * h)).1.val * τ ^ (Multiplicative.toAdd (g * h)).2.val) x =
      (σ ^ (Multiplicative.toAdd g).1.val * τ ^ (Multiplicative.toAdd g).2.val)
        ((σ ^ (Multiplicative.toAdd h).1.val * τ ^ (Multiplicative.toAdd h).2.val) x)
    rw [← Perm.mul_apply]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add]
    rw [← pow_eq_pow_mod _ hσ, ← pow_eq_pow_mod _ hτ, pow_add, pow_add]
    set a := (Multiplicative.toAdd g).1.val
    set a' := (Multiplicative.toAdd h).1.val
    set b := (Multiplicative.toAdd g).2.val
    set b' := (Multiplicative.toAdd h).2.val
    calc σ ^ a * σ ^ a' * (τ ^ b * τ ^ b') = σ ^ a * (σ ^ a' * τ ^ b) * τ ^ b' := by
          simp only [mul_assoc]
      _ = σ ^ a * (τ ^ b * σ ^ a') * τ ^ b' := by rw [(hc.pow_pow a' b).eq]
      _ = σ ^ a * τ ^ b * (σ ^ a' * τ ^ b') := by simp only [mul_assoc]

theorem commutingPermOrbitSumBound_holds : CommutingPermOrbitSumBound p := by
  intro X _ σ τ n e f R hR hc hσ hτ hfσ hfτ hf hfix
  classical
  have hp0 : 0 < p := hp.out.pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let _ := orb_act (p ^ n) σ τ hc hσ hτ
  have hsm : ∀ (g : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (x : X),
      g • x = (σ ^ (Multiplicative.toAdd g).1.val * τ ^ (Multiplicative.toAdd g).2.val) x :=
    fun _ _ => rfl
  have hinv : ∀ (g : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (x : X), f (g • x) = f x := by
    intro g x
    rw [hsm, Perm.mul_apply, orb_pow_inv p σ f hfσ, orb_pow_inv p τ f hfτ]
  have hst : ∀ x, f x ≠ 0 → (p : ℝ) ^ (-((2 * e : ℕ) : ℤ)) ≤
      ‖((Nat.card (MulAction.stabilizer (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) x) : ℕ) :
        ℚ_[p])‖ := by
    intro x hx
    set H := MulAction.stabilizer (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) x
    have hdiv : ∀ g ∈ H, p ^ (n - e) ∣ (Multiplicative.toAdd g).1.val ∧
        p ^ (n - e) ∣ (Multiplicative.toAdd g).2.val := by
      intro g hg
      rw [MulAction.mem_stabilizer_iff, hsm] at hg
      exact hfix x hx _ _ hg
    have hq : 0 < p ^ (n - e) := pow_pos hp0 _
    have hlt : ∀ a : ZMod (p ^ n), a.val / p ^ (n - e) < p ^ e := by
      intro a
      rw [Nat.div_lt_iff_lt_mul hq]
      calc a.val < p ^ n := ZMod.val_lt a
        _ ≤ p ^ (n - e + e) := Nat.pow_le_pow_right hp0 (by omega)
        _ = p ^ e * p ^ (n - e) := by rw [pow_add, mul_comm]
    let φ : H → Fin (p ^ e) × Fin (p ^ e) := fun g =>
      (⟨(Multiplicative.toAdd g.1).1.val / p ^ (n - e), hlt _⟩,
       ⟨(Multiplicative.toAdd g.1).2.val / p ^ (n - e), hlt _⟩)
    have hφ : Function.Injective φ := by
      rintro ⟨g, hg⟩ ⟨h, hh⟩ hgh
      simp only [φ, Prod.mk.injEq, Fin.mk.injEq] at hgh
      obtain ⟨hg1, hg2⟩ := hdiv g hg
      obtain ⟨hh1, hh2⟩ := hdiv h hh
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      apply Prod.ext
      · apply ZMod.val_injective
        rw [← Nat.mul_div_cancel' hg1, ← Nat.mul_div_cancel' hh1, hgh.1]
      · apply ZMod.val_injective
        rw [← Nat.mul_div_cancel' hg2, ← Nat.mul_div_cancel' hh2, hgh.2]
    have hle : Nat.card H ≤ p ^ (2 * e) := by
      have := Nat.card_le_card_of_injective φ hφ
      simpa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, two_mul, pow_add] using this
    have hdvd : Nat.card H ∣ p ^ (2 * n) := by
      have := Subgroup.card_subgroup_dvd_card H
      have hG : Nat.card (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) = p ^ (2 * n) := by
        show Nat.card (ZMod (p ^ n) × ZMod (p ^ n)) = _
        rw [Nat.card_prod, Nat.card_zmod, two_mul, pow_add]
      rwa [hG] at this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
    rw [hk] at hle ⊢
    have hke : k ≤ 2 * e := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle
    rw [Nat.cast_pow, Padic.norm_p_pow]
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
  have key := stabiliserOrbitSumBound_holds p (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) X f R (2 * e) hR hinv hf hst
  have hG : ‖((Nat.card (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) : ℕ) : ℚ_[p])‖ =
      ((p : ℝ) ^ (2 * n))⁻¹ := by
    have : Nat.card (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) = p ^ (2 * n) := by
      show Nat.card (ZMod (p ^ n) × ZMod (p ^ n)) = _
      rw [Nat.card_prod, Nat.card_zmod, two_mul, pow_add]
    rw [this, Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  rw [hG] at key
  simpa [div_eq_mul_inv, mul_assoc] using key

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
