import Mathlib
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Bd
open Ch Multiplicative Function
variable {p : ℕ} [hp : Fact p.Prime] {Γ₀ Γ : Type} [Group Γ₀] [Group Γ]

theorem exists_cyc {H : Type} [Monoid H] {c : H} (h : c ^ p = 1) : ∃ f : Multiplicative (ZMod p) →* H, f (ofAdd 1) = c :=
  ⟨⟨⟨fun k => c ^ k.toAdd.val, by simp⟩, fun a b => by simp [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]⟩, by simp [ZMod.val_one]⟩

theorem cyc_gen (a : Multiplicative (ZMod p)) : ∃ k : ℕ, ofAdd 1 ^ k = a := ⟨a.toAdd.val, toAdd.injective (by simp)⟩

variable (p Γ) in
structure Ext (φ : Γ₀ →* Γ₀) where
  ι : Γ₀ →* Γ
  g : Γ
  δ : Γ →* Multiplicative (ZMod p)
  inj : Injective ι
  ker : ι.range = δ.ker
  gen : δ g = ofAdd 1
  pow : g ^ p = 1
  conj : ∀ γ, g * ι γ = ι (φ γ) * g
  lift : ∀ {H : Type} [Group H] (a : Γ₀ →* H) (c : H), c ^ p = 1 → (∀ γ, c * a γ = a (φ γ) * c) → ∃ f : Γ →* H, (∀ γ, f (ι γ) = a γ) ∧ f g = c

theorem bijective_of_iterate {X : Type} {f : X → X} (h : ∀ x, f^[p] x = x) : Bijective f := by
  rw [← Nat.succ_pred hp.1.ne_zero] at h
  exact bijective_iff_has_inverse.2 ⟨f^[p.pred], h, fun x => (iterate_succ_apply' ..).symm.trans (h x)⟩

open SemidirectProduct in
theorem exists_ext (φ : Γ₀ →* Γ₀) (h : ∀ γ, φ^[p] γ = γ) : ∃ (Γ : Type) (_ : Group Γ), Nonempty (Ext p Γ φ) := by
  let ψ : MulAut Γ₀ := .ofBijective φ (bijective_of_iterate h)
  have it (k : ℕ) (γ) : (ψ ^ k) γ = φ^[k] γ := by
    induction k generalizing γ with
    | zero => rfl
    | succ k ih => rw [pow_succ]; exact ih _
  obtain ⟨f, hf⟩ := exists_cyc (p := p) (c := ψ) (MulEquiv.ext fun γ => (it p γ).trans (h γ))
  refine ⟨Γ₀ ⋊[f] _, inferInstance, ⟨inl, inr (ofAdd 1), rightHom, inl_injective, range_inl_eq_ker_rightHom, rfl, ?_, fun γ => ?_, fun a c o cm => ?_⟩⟩
  · rw [← map_pow, show ofAdd (1 : ZMod p) ^ p = 1 from toAdd.injective (by simp), map_one]
  · ext <;> simp [hf, ψ]
  obtain ⟨u, hu⟩ := exists_cyc o
  refine ⟨lift a u fun k => MonoidHom.ext fun γ => ?_, by simp, by simp [hu]⟩
  obtain ⟨k, rfl⟩ := cyc_gen k
  show a (f _ γ) = u _ * a γ * (u _)⁻¹
  rw [map_pow, map_pow, hf, hu, it, eq_mul_inv_iff_mul_eq]
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', pow_succ', ← mul_assoc, ← cm, mul_assoc, ih, mul_assoc]

namespace Ext
variable {φ : Γ₀ →* Γ₀} (E : Ext p Γ φ)

@[simp] theorem δ_ι (γ) : E.δ (E.ι γ) = 1 := E.ker.le ⟨γ, rfl⟩

theorem exists_mul {γ c : Γ} (h : E.δ c = E.δ γ) : ∃ a, E.ι a * c = γ :=
  (E.ker.ge (show γ * c⁻¹ ∈ _ by simp [h])).imp fun _ => eq_mul_inv_iff_mul_eq.1

theorem form (γ : Γ) : ∃ (k : ℕ) (a : _), E.ι a * E.g ^ k = γ := (cyc_gen (E.δ γ)).imp fun k e => E.exists_mul (by rwa [map_pow, E.gen])

theorem ind (P : Γ → Prop) (ι : ∀ γ, P (E.ι γ)) (g : P E.g) (mul : ∀ a b, P a → P b → P (a * b)) (γ) : P γ := by
  obtain ⟨k, a, rfl⟩ := E.form γ
  induction k with
  | zero => simpa using ι a
  | succ k ih => rw [pow_succ, ← mul_assoc]; exact mul _ _ ih g

include E in
theorem countable [Countable Γ₀] : Countable Γ :=
  Surjective.countable (f := fun x : ℕ × Γ₀ => E.ι x.2 * E.g ^ x.1) fun γ => by simpa using E.form γ

theorem action {X : Type} (a : Γ₀ → X → X) (c : X → X) (one : ∀ x, a 1 x = x) (mul : ∀ γ γ' x, a (γ * γ') x = a γ (a γ' x)) (o : ∀ x, c^[p] x = x)
    (cm : ∀ γ x, c (a γ x) = a (φ γ) (c x)) : ∃ _ : MulAction Γ X, (∀ γ x, E.ι γ • x = a γ x) ∧ ∀ x, E.g • x = c x := by
  let _ : MulAction Γ₀ X := { smul := a, one_smul := one, mul_smul := mul }
  obtain ⟨f, u, v⟩ := E.lift (MulAction.toPermHom Γ₀ X) (.ofBijective c (bijective_of_iterate o)) (Equiv.ext o) fun γ => Equiv.ext (cm γ)
  exact ⟨.compHom X f, fun γ => Equiv.congr_fun (u γ), Equiv.congr_fun v⟩

theorem order_p (A : Subgroup Γ) (h₀ : ∀ a, a ^ p = 1 → E.ι a ∈ A → a = 1) {γ} (o : γ ^ p = 1) (m : γ ∈ A) :
    γ = 1 ∨ ∃ (a : _) (k : ℤ), (E.ι a * E.g) ^ p = 1 ∧ E.ι a * E.g ∈ A ∧ (E.ι a * E.g) ^ k = γ := by
  have z (k : ℤ) : (γ ^ k) ^ p = 1 := by rw [← zpow_natCast, zpow_comm]; simp [o]
  have key (k : ℤ) (e : E.δ (γ ^ k) = 1) : γ ^ k = 1 := by
    obtain ⟨a, e⟩ := E.ker.ge e
    rw [← e, h₀ a (E.inj (by simp [e, z])) (e ▸ zpow_mem m k), map_one]
  by_cases e : E.δ γ = 1
  · exact .inl (by simpa using key 1 (by simpa))
  obtain ⟨k, hk : _ ^ k = _⟩ := mem_zpowers_of_prime_card (p := p) (by simp) e (g' := ofAdd 1)
  obtain ⟨a, ha⟩ := E.exists_mul (γ := γ ^ k) (c := E.g) (by simp [hk, E.gen])
  obtain ⟨j, hj⟩ := cyc_gen (E.δ γ)
  refine .inr ⟨a, j, ha ▸ z k, ha ▸ zpow_mem m k, ?_⟩
  have := key (k * j - 1)
  rw [zpow_sub_one, zpow_mul] at this
  exact ha ▸ mul_inv_eq_one.1 (this (by simp [hk, hj]))

end Ext

theorem bdd_of_cocycles {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) {σ : Module.End R M} (hom : IsHom 0 σ) {b : ℕ}
    (ex : ∀ n ≥ b, ∀ (Y : Type) [AddCommGroup Y] [Module R Y] (τ : Module.End R Y) (f : M →ₗ[R] Y), Surjective f → (∀ x, f (σ x) = τ (f x)) →
      (∀ x, f (d x) = 0) → ∃ g : M →ₗ[R] Y, (∀ x, g (σ x) = τ (g x)) ∧ ∀ x ∈ DifferentialGrading.X (n + 1), g (d x) = f x) : Bdd σ b := by
  let D : Module.End R M := ⟨⟨d, map_add _⟩, h.d_smul⟩
  let B := LinearMap.range D
  let τ := B.mapQ B σ (by rintro _ ⟨x, rfl⟩; exact ⟨σ x, hom.comm x⟩)
  let D' := B.liftQ D (by rintro _ ⟨x, rfl⟩; exact h.dd x)
  have (n : ℤ) : ∃ g : M →ₗ[R] M ⧸ B, (∀ x, g (σ x) = τ (g x)) ∧ (b < n → ∀ x ∈ DifferentialGrading.X n, g (d x) = B.mkQ x) := by
    obtain ⟨g, u, v⟩ := ex (max b (n - 1).toNat) (by simp) _ τ B.mkQ B.mkQ_surjective (fun _ => rfl) fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    exact ⟨g, u, fun l x m => v x (by convert m; omega)⟩
  choose g eqv ret using this
  have σp (n x) : σ (h.part n x) = h.part n (σ x) := by simpa using hom.deg.map_part h h n x
  have (n : ℤ) : ∃ s : M ⧸ B →ₗ[R] M, (∀ y, s (τ y) = σ (s y)) ∧ (b < n → ∀ x, s (B.mkQ x) = h.part n x - D' (g (n + 1) (h.part n x))) := by
    by_cases l : b < n; swap
    · exact ⟨0, by simp [l]⟩
    refine ⟨B.liftQ (h.part n - D' ∘ₗ g (n + 1) ∘ₗ h.part n) ?_, B.mkQ_surjective.forall.2 fun x => ?_, fun _ _ => rfl⟩
    · rintro _ ⟨x, rfl⟩
      show h.part n (d x) - D' (g _ (h.part n (d x))) = 0
      rw [show h.part n (d x) = d (h.part (n + 1) x) by simp [h.d_part], ret _ (by omega) _ (h.part_mem _ _)]
      exact sub_self _
    · show h.part n (σ x) - D' (g _ (h.part n (σ x))) = σ (h.part n x - D' (g _ (h.part n x)))
      rw [map_sub, ← σp, eqv, (B.mkQ_surjective.forall (p := fun y => D' (τ y) = σ (D' y))).2 hom.comm]
  choose s eqv' sec using this
  obtain ⟨H, hH⟩ := h.exists_glue fun n => h.part (n + 1) ∘ₗ s (n + 1) ∘ₗ g (n + 1)
  refine ⟨H, fun n x m => hH n x m ▸ h.part_mem _ _, LinearMap.ext (h.induct (fun n x m => ?_) (by simp +contextual)), fun n l x m => ?_⟩
  · simp [hH n x m, hH n (σ x) (by simpa using hom.deg m), σp, eqv, eqv']
  obtain ⟨y, e⟩ := B.mkQ_surjective (g (n + 1) x)
  have dd : ∀ y, d (D' y) = 0 := B.mkQ_surjective.forall.2 h.dd
  rw [hH n x m, hH _ _ (h.d_mem m)]
  simp only [LinearMap.comp_apply, sub_add_cancel, ret n l x m, sec n l, h.part_self m, ← e, sec (n + 1) (by omega), map_sub, h.d_part, dd, map_zero,
    add_sub_cancel_right, h.part_self (h.part_mem _ _), sub_zero]
  exact add_sub_cancel _ _

end ArtinAllFields.SphereSpectrum.SmithTheory.Bd
