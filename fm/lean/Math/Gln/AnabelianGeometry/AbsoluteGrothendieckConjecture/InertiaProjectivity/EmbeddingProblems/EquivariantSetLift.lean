import Mathlib

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding

theorem embedding_avg_prod {G M X : Type} [Group G] [CommGroup M] [Fintype X] [MulAction G X]
    (act : G → M →* M) (c : G → G → M) (ct : G → X → M)
    (h : ∀ g k x, c g k * ct (g * k) x = act g (ct k x) * ct g (k • x)) (g k : G) :
    c g k ^ Fintype.card X * ∏ x, ct (g * k) x = act g (∏ x, ct k x) * ∏ x, ct g x := by
  have h1 : ∏ x : X, (c g k * ct (g * k) x) = ∏ x : X, (act g (ct k x) * ct g (k • x)) :=
    Finset.prod_congr rfl (fun x _ => h g k x)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← map_prod] at h1
  rw [h1]
  congr 1
  exact Fintype.prod_equiv (MulAction.toPerm k) _ _ (fun x => rfl)

theorem exists_zpow_pow_eq_self_of_coprime_card {M : Type} [Group M] [Finite M] (n : ℕ) (hcop : (Nat.card M).Coprime n) :
    ∃ B : ℤ, ∀ a : M, (a ^ n) ^ B = a := by
  refine ⟨(Nat.card M).gcdB n, fun a => ?_⟩
  have h1 : ((Nat.card M).gcd n : ℤ) = (Nat.card M : ℤ) * (Nat.card M).gcdA n
      + (n : ℤ) * (Nat.card M).gcdB n := Nat.gcd_eq_gcd_ab _ _
  rw [Nat.Coprime.gcd_eq_one hcop] at h1
  have h2 : (n : ℤ) * (Nat.card M).gcdB n = 1 - (Nat.card M : ℤ) * (Nat.card M).gcdA n := by
    push_cast at h1
    linarith
  rw [← zpow_natCast, ← zpow_mul, h2, zpow_sub, zpow_one, zpow_mul, zpow_natCast,
    pow_card_eq_one', one_zpow, inv_one, mul_one]

theorem avg_sect {G P' P : Type} [Group G] [Group P'] [Group P] (q : P' →* P)
    (hq : Function.Surjective q) (G₁ : Subgroup G) (φ : G →* P) (φ₁ : G₁ →* P')
    (h₁ : ∀ x : G₁, q (φ₁ x) = φ x) :
    ∃ t : G → P', (∀ g, q (t g) = φ g) ∧ ∀ (g : G) (x : G₁), t (g * x) = t g * φ₁ x := by
  have hm : ∀ g : G, ((g : G ⧸ G₁).out)⁻¹ * g ∈ G₁ := fun g =>
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  refine ⟨fun g => Function.surjInv hq (φ (g : G ⧸ G₁).out) * φ₁ ⟨_, hm g⟩, fun g => ?_,
    fun g x => ?_⟩
  · rw [map_mul, Function.surjInv_eq hq, h₁, ← map_mul]
    simp
  · have hc : ((g * x : G) : G ⧸ G₁) = (g : G ⧸ G₁) := QuotientGroup.mk_mul_of_mem g x.2
    have h2 : (⟨_, hm (g * x)⟩ : G₁) = ⟨_, hm g⟩ * x := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, hc, mul_assoc]
    show _ * φ₁ ⟨_, hm (g * x)⟩ = _ * φ₁ ⟨_, hm g⟩ * φ₁ x
    rw [h2, map_mul, hc, mul_assoc]

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
