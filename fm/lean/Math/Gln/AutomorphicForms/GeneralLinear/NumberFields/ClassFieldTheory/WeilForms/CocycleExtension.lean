import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Steps
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
namespace CocycleExtension₄
variable {X Γ C : Type} [Group X] [Group Γ] [CommGroup C] [MulDistribMulAction Γ C] {s : X →* Γ} {Δ : Subgroup Γ} {δ δ' : X → C}
theorem one (h : IsEquivariantHomOn s Δ δ) : δ 1 = 1 := by
  have := (h 1 (by simp)).1 1 (by simp)
  simpa using this
theorem inv (h : IsEquivariantHomOn s Δ δ) {u : X} (hu : s u ∈ Δ) : δ u⁻¹ = (δ u)⁻¹ := by
  have := (h u hu).1 u⁻¹ (by simpa using hu)
  rw [mul_inv_cancel, one h] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem pow (h : IsEquivariantHomOn s Δ δ) {u : X} (hu : s u ∈ Δ) (n : ℕ) : δ (u ^ n) = δ u ^ n := by
  induction n with
  | zero => simp [one h]
  | succ n ih => rw [pow_succ, (h _ (by rw [map_pow]; exact Δ.pow_mem hu n)).1 u hu, ih, pow_succ]
theorem congr (h : Extends s Δ δ) (e : ∀ u, s u ∈ Δ → δ u = δ' u) : Extends s Δ δ' := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, fun u hu => (h2 u hu).trans (e u hu), h3⟩
theorem mul (h : Extends s Δ δ) (h' : Extends s Δ δ') : Extends s Δ fun u => δ u * δ' u := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨fun x => c x * c' x, fun x y => ?_, fun u hu => by simp only [h2 u hu, h2' u hu], fun x σ hσ => by rw [smul_mul', h3 x σ hσ, h3' x σ hσ]⟩
  simp only [h1, h1', smul_mul']
  exact mul_mul_mul_comm _ _ _ _
theorem zpow (h : Extends s Δ δ) (n : ℤ) : Extends s Δ fun u => δ u ^ n := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have e : ∀ (σ : Γ) (a : C), σ • a ^ n = (σ • a) ^ n := fun σ a => map_zpow (MulDistribMulAction.toMonoidHom C σ) a n
  exact ⟨fun x => c x ^ n, fun x y => by simp only [h1, mul_zpow, e], fun u hu => by simp only [h2 u hu], fun x σ hσ => by rw [e, h3 x σ hσ]⟩

theorem a [Fintype Γ] (hs : Function.Surjective s) (h : IsEquivariantHomOn s ⊥ δ) (Δ : Subgroup Γ) [Δ.Normal] :
    Extends s ⊥ fun u => δ u ^ Nat.card Δ / ∏ σ : Δ, σ.1 • δ u := by
  choose S hS using hs
  refine ⟨fun x => ∏ σ : Δ, δ (x * S ((s x)⁻¹ * σ * s x) * x⁻¹ * (S σ)⁻¹), fun x y => ?_, fun u hu => ?_, fun x σ hσ => by simp_all⟩
  · rw [Finset.smul_prod', ← Equiv.prod_comp (MulAut.conjNormal (H := Δ) (s x)⁻¹).toEquiv
      (fun σ : Δ => s x • δ (y * S ((s y)⁻¹ * σ * s y) * y⁻¹ * (S σ)⁻¹)), mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [← (h _ (by simp [hS, mul_assoc])).2 x, ← (h _ (by simp [hS, mul_assoc])).1 _ (by simp [hS, mul_assoc])]
    congr 1
    simp [mul_assoc]
  · have hu' : s u = 1 := by simpa using hu
    beta_reduce
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have := (h u⁻¹ (by simp [hu'])).2 (S σ)
    rw [hS, inv h hu, smul_inv'] at this
    rw [div_eq_mul_inv, ← this, ← (h u hu).1 _ (by simp [hu'])]
    simp [hu', mul_assoc]

theorem b [Fintype Γ] (h : IsEquivariantHomOn s ⊥ δ) (b : X) (hb : Subgroup.zpowers (s b) = ⊤) (h1 : δ (b ^ Nat.card Γ) = 1) : Extends s ⊥ δ := by
  have ho : orderOf (s b) = Nat.card Γ := by rw [← Nat.card_zpowers, hb, Subgroup.card_top]
  have k1 : ∀ k : ℕ, s b ^ k = 1 → δ (b ^ k) = 1 := fun k hk => by
    obtain ⟨j, rfl⟩ := orderOf_dvd_of_pow_eq_one hk
    rw [pow_mul, pow h (by simp), ho, h1, one_pow]
  have k2 : ∀ k : ℤ, s b ^ k = 1 → δ (b ^ k) = 1 := fun k hk => by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using k1 n (by simpa using hk)
    · have : s b ^ n = 1 := by simpa using hk
      rw [zpow_neg, zpow_natCast, inv h (by simpa using this), k1 n this, inv_one]
  have ex : ∀ x, ∃ k : ℤ, s b ^ k = s x := fun x => Subgroup.mem_zpowers_iff.1 (hb ▸ Subgroup.mem_top _)
  choose k hk using ex
  have wd : ∀ x (j : ℤ), s b ^ j = s x → δ (x * b ^ (-k x)) = δ (x * b ^ (-j)) := fun x j hj => by
    have e : x * b ^ (-k x) = x * b ^ (-j) * b ^ (j - k x) := by rw [mul_assoc, ← zpow_add]; congr 2; ring
    have e2 : s b ^ (j - k x) = 1 := by rw [zpow_sub, hj, hk, mul_inv_cancel]
    rw [e, (h _ (by simp [hj])).1 _ (by simpa using e2), k2 _ e2, mul_one]
  refine ⟨fun x => δ (x * b ^ (-k x)), fun x y => ?_, fun u hu => ?_, fun x σ hσ => by simp_all⟩
  · beta_reduce
    rw [wd (x * y) (k x + k y) (by rw [zpow_add, hk, hk, map_mul]), ← hk x, ← map_zpow, ← (h _ (by simp [hk])).2,
      ← (h _ (by simp [hk])).1 _ (by simp [hk])]
    congr 1
    group
  · have hu' : s u = 1 := by simpa using hu
    simpa using wd u 0 (by simp [hu'])

theorem c [Fintype Γ] (hs : Function.Surjective s) (τ : Γ) (hn : (Subgroup.zpowers τ).Normal)
    (h90 : ∀ c : C, ∏ σ : Subgroup.zpowers τ, σ.1 • c = 1 → ∃ c', c = c' / τ • c') (h : IsEquivariantHomOn s (.zpowers τ) δ) (he : Extends s ⊥ δ) :
    Extends s (.zpowers τ) δ := by
  obtain ⟨c, h1, h2, -⟩ := he
  obtain ⟨b, rfl⟩ := hs τ
  have hb : s b ∈ Subgroup.zpowers (s b) := Subgroup.mem_zpowers _
  have fx : ∀ u, s u ∈ Subgroup.zpowers (s b) → ∀ v, s v ∈ Subgroup.zpowers (s b) → s v • δ u = δ u := fun u hu v hv => by
    rw [← (h u hu).2, (h _ (by rw [map_mul]; exact mul_mem hv hu)).1 _ (by simpa using hv), (h v hv).1 u hu, inv h hv, mul_right_comm, mul_inv_cancel, one_mul]
  have hp : ∀ n : ℕ, s (b ^ n) ∈ Subgroup.zpowers (s b) := fun n => by rw [map_pow]; exact pow_mem hb n
  have pw : ∀ n : ℕ, c (b ^ n) / δ (b ^ n) = ∏ k ∈ Finset.range n, s b ^ k • (c b / δ b) := fun n => by
    induction n with
    | zero => simp [h2 1 (by simp)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih, pow_succ, h1, (h _ (hp n)).1 b hb, smul_div', ← map_pow, fx b hb _ (hp n), mul_div_mul_comm]
  obtain ⟨c', hc'⟩ := h90 (c b / δ b) (by
    have := pw (orderOf (s b))
    rw [h2 _ (by simp), div_self', Finset.prod_range] at this
    rw [this, ← Equiv.prod_comp (finEquivZPowers (isOfFinOrder_of_finite (s b)))]
    exact Finset.prod_congr rfl fun k _ => by simp [finEquivZPowers_apply])
  obtain ⟨d, hd⟩ : ∃ d : X → C, ∀ x, d x = c x * (s x • c' / c') := ⟨_, fun _ => rfl⟩
  have d1 : ∀ x y, d (x * y) = d x * s x • d y := fun x y => by
    simp only [hd, h1, smul_mul', smul_div', map_mul, mul_smul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  have d0 : ∀ u, s u = 1 → d u = δ u := fun u hu => by simp [hd, hu, h2 u (by simp [hu])]
  have db : d b = δ b := by rw [hd, ← inv_div, ← hc']; simp
  have dp : ∀ n : ℕ, d (b ^ n) = δ (b ^ n) := fun n => by
    induction n with
    | zero => exact d0 _ (by simp)
    | succ n ih => rw [pow_succ, d1, ih, db, fx b hb _ (hp n), (h _ (hp n)).1 b hb]
  have d2 : ∀ u, s u ∈ Subgroup.zpowers (s b) → d u = δ u := fun u hu => by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, s b ^ n = s u := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hu)
    have e : s (u * (b ^ n)⁻¹) = 1 := by simp [hn]
    rw [← inv_mul_cancel_right u (b ^ n), d1, (h _ (e ▸ one_mem _)).1 _ (hp n), d0 _ e, e, one_smul, dp]
  refine ⟨d, d1, d2, fun x σ hσ => ?_⟩
  obtain ⟨u, rfl⟩ := hs σ
  have hv : s (x⁻¹ * u * x) ∈ Subgroup.zpowers (s b) := by simpa using hn.conj_mem' _ hσ (s x)
  have e := d1 x (x⁻¹ * u * x)
  rw [d2 _ hv, ← (h _ hv).2, show x * (x⁻¹ * u * x) = u * x by group, d1, d2 u hσ, mul_inv_cancel_right, mul_comm] at e
  exact mul_right_cancel e
end CocycleExtension₄

theorem s_cocycle : St_cocycle := fun _ _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun h Δ _ => CocycleExtension₄.a hs h Δ, fun h b hb h1 => CocycleExtension₄.b h b hb h1, fun τ hn h90 h he => CocycleExtension₄.c hs τ hn h90 h he⟩
end GeneralLinearForms.WeilForms
