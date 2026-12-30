import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
namespace ArtinSoluble.L.Fix
variable {G H C R X : Type} [Group G] [Group H] [Group C] [CommRing R] [AddCommGroup X] [Module R X]

structure TransversalCocycle (j : H →* G) (π : G →* C) where
  inj : Function.Injective j
  s : C → G
  t : C → G → H
  sec : ∀ a, π (s a) = a
  eq : ∀ a g, j (t a g) = s a * g * (s (a * π g))⁻¹

namespace TransversalCocycle
variable {j : H →* G} {π : G →* C} (T : TransversalCocycle j π) (ρ : Representation R G X) [Fintype C]

def cor : (H → X) →ₗ[R] G → X where
  toFun h g := ∑ a, ρ (T.s a)⁻¹ (h (T.t a g))
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

theorem cor_apply (h g) : T.cor ρ h g = ∑ a, ρ (T.s a)⁻¹ (h (T.t a g)) := rfl

theorem shift (π : G →* C) (g : G) (y : C → X) : ρ g (∑ a, y a) = ∑ a, ρ g (y (a * π g)) := by
  rw [← map_sum]; exact congrArg _ (Equiv.sum_comp (.mulRight _) y).symm

theorem comp (a b x) : ρ a (ρ b x) = ρ (a * b) x := by simp

variable {ρ}

theorem cor_res {z : G → X} (hz : ∀ a b, z (a * b) = z a + ρ a (z b)) : T.cor ρ (z ∘ j) - Fintype.card C • z ∈ LinearMap.range (cobd ρ) := by
  rw [← neg_mem_iff, neg_sub]
  refine ⟨∑ a, ρ (T.s a)⁻¹ (z (T.s a)), funext fun g => ?_⟩
  change ρ g _ - _ = Fintype.card C • z g - T.cor ρ (z ∘ j) g
  rw [shift ρ π, cor_apply, ← Finset.card_univ, ← Finset.sum_const, Module.End.one_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrArg (fun x => ρ (T.s a)⁻¹ (z x)) (mul_eq_of_eq_mul_inv (T.eq a g))
  simp only [hz] at this
  simpa [sub_eq_sub_iff_add_eq_add, T.eq, add_comm] using this

variable {h : H → X} (hh : ∀ a b, h (a * b) = h a + ρ (j a) (h b))
include hh

theorem cor_mul (g k) : T.cor ρ h (g * k) = T.cor ρ h g + ρ g (T.cor ρ h k) := by
  simp only [cor_apply, shift ρ π, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show T.t a (g * k) = T.t a g * T.t (a * π g) k from T.inj (by simp [T.eq, mul_assoc]), hh]
  simp [T.eq]

theorem cor_indep (U : TransversalCocycle j π) (ℓ : X →+ R) {g} (hℓ : ∀ x, ℓ (ρ g x) = ℓ x) : ℓ (T.cor ρ h g) = ℓ (U.cor ρ h g) := by
  obtain ⟨k, hk⟩ : ∃ k : C → H, ∀ a, j (k a) = U.s a * (T.s a)⁻¹ :=
    ⟨fun a => T.t a ((T.s a)⁻¹ * U.s a), by simp [T.eq, T.sec, U.sec]⟩
  let y (a) := ρ (U.s a)⁻¹ (h (k a))
  suffices ∑ a, y a + T.cor ρ h g = U.cor ρ h g + ρ g (∑ a, y a) by
    have := congrArg ℓ this
    rwa [map_add, map_add, hℓ, add_comm, add_left_inj] at this
  simp only [cor_apply, shift ρ π, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : k a * T.t a g = U.t a g * k (a * π g) := T.inj (by simp [T.eq, U.eq, hk, mul_assoc])
  simpa [hh, y, hk, U.eq] using congrArg (fun x => ρ (U.s a)⁻¹ (h x)) this

variable {f : ℕ} [NeZero f] {π : G →* Multiplicative (ZMod f)} (ker : ∀ g, π g = 1 → ∃ x, j x = g) {φ : G} (hφ : π φ = .ofAdd 1)
include ker hφ

omit hh in
theorem exists_pow (inj : Function.Injective j) : ∃ U : TransversalCocycle j π, ∀ a, U.s a = φ ^ a.toAdd.val := by
  have e (a : Multiplicative (ZMod f)) : π (φ ^ a.toAdd.val) = a := by simp [hφ, ← ofAdd_nsmul]
  choose t ht using fun (a : Multiplicative (ZMod f)) g => ker (φ ^ a.toAdd.val * g * (φ ^ (a * π g).toAdd.val)⁻¹) (by simp only [map_mul, map_inv, e, mul_inv_cancel])
  exact ⟨⟨inj, _, t, e, ht⟩, fun _ => rfl⟩

theorem cor_inert (T : TransversalCocycle j π) (ℓ : X →+ R) {τ Φ : H} (hτ : π (j τ) = 1) (hΦ : j Φ = φ ^ f) (c : Commute φ (j τ))
    (a : ∀ x, ℓ (ρ (j τ) x) = ℓ x) (b : ∀ x, ℓ (ρ φ x) = ℓ x) : ℓ (T.cor ρ h (j τ)) = f * ℓ (h τ) ∧ ℓ (T.cor ρ h φ) = ℓ (h Φ) := by
  obtain ⟨U, e⟩ := exists_pow ker hφ T.inj
  have pw (n : ℕ) (x) : ℓ (ρ (φ ^ n)⁻¹ x) = ℓ x := by
    induction n with
    | zero => simp
    | succ n ih => rw [← b, comp, pow_succ, mul_inv_rev, mul_inv_cancel_left, ih]
  rw [T.cor_indep hh U ℓ a, T.cor_indep hh U ℓ b]
  simp only [cor_apply, map_sum, e, pw]
  have t1 (a) : U.t a (j τ) = τ := T.inj (by rw [U.eq, hτ, mul_one, e, (c.pow_left _).mul_inv_cancel])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne f)
  refine ⟨by simp [t1], (Fintype.sum_eq_single (.ofAdd (-1)) fun a ne => ?_).trans
    (congrArg (ℓ ∘ h) (T.inj (by simp [U.eq, hφ, e, hΦ, pow_succ])))⟩
  have : (a.toAdd + 1).val = a.toAdd.val + 1 := Fin.val_add_one_of_lt ((Nat.le_of_lt_succ a.toAdd.val_lt).lt_of_ne
    fun k => ne (ZMod.val_injective _ (k.trans (ZMod.val_neg_one n).symm)))
  rw [show U.t a φ = 1 from T.inj (by simp [U.eq, hφ, e, this, ← pow_succ]), show h 1 = 0 by simpa using hh 1 1, map_zero]

end ArtinSoluble.L.Fix.TransversalCocycle
