import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients

variable {R : Type*} [CommRing R]

theorem mem_pow_smul_top {M : Type*} [AddCommGroup M] [Module R M] (r : R) (n : ℕ) (x : M) :
    x ∈ (Ideal.span {r} ^ n • ⊤ : Submodule R M) ↔ ∃ y, x = r ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, Submodule.mem_top, rfl⟩

theorem smodEq_iff {M : Type*} [AddCommGroup M] [Module R M] (r : R) (n : ℕ) (x y : M) :
    x ≡ y [SMOD (Ideal.span {r} ^ n • ⊤ : Submodule R M)] ↔ ∃ z, x - y = r ^ n • z := by
  rw [SModEq.sub_mem, mem_pow_smul_top]

theorem cast_pow_smul {M : Type*} [AddCommGroup M] [Module R M] (p e : ℕ) (g : M) :
    ((p : R) ^ e) • g = (p ^ e) • g := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem eq_zero_of_pow_smul_eq_zero₂ {M : Type*} [AddCommGroup M] [Module R M] {r : R} (tf : ∀ v : M, r • v = 0 → v = 0) :
    ∀ (n : ℕ) (v : M), r ^ n • v = 0 → v = 0 := by
  intro n
  induction n with
  | zero => intro v h; simpa using h
  | succ n ih => intro v h; rw [pow_succ, mul_smul] at h; exact tf v (ih _ h)

theorem exists_div {M : Type*} [AddCommGroup M] [Module R M] {r : R} (tf : ∀ v : M, r • v = 0 → v = 0)
    (n : ℕ) (T : Module.End R M) (h : ∀ m, ∃ y, T m = r ^ n • y) :
    ∃ U : Module.End R M, ∀ m, T m = r ^ n • U m := by
  choose u hu using h
  have uniq : ∀ a b : M, r ^ n • a = r ^ n • b → a = b := fun a b e =>
    sub_eq_zero.1 (eq_zero_of_pow_smul_eq_zero₂ tf n _ (by rw [smul_sub, e, sub_self]))
  refine ⟨{ toFun := u, map_add' := fun a b => uniq _ _ ?_, map_smul' := fun c a => uniq _ _ ?_ }, hu⟩
  · rw [smul_add, ← hu, ← hu, ← hu, map_add]
  · rw [RingHom.id_apply, smul_comm, ← hu, ← hu, map_smul]

theorem mem_of_nsmul_mem {V : Type*} [AddCommGroup V] [Module R V] {p : ℕ} (hp : p.Prime) (lo : Submodule R V)
    (sat : ∀ f, p • f ∈ lo → f ∈ lo) (clo : ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ lo) → f ∈ lo)
    {n : ℕ} (hn : n ≠ 0) (f : V) (h : n • f ∈ lo) : f ∈ lo := by
  have satp : ∀ (k : ℕ) (v : V), p ^ k • v ∈ lo → v ∈ lo := by
    intro k
    induction k with
    | zero => intro v h; simpa using h
    | succ k ih => intro v h; rw [pow_succ, mul_smul] at h; exact sat v (ih _ h)
  obtain ⟨k, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [mul_smul] at h
  have h' := satp k _ h
  refine clo f fun e => ?_
  have cop : Nat.Coprime n' (p ^ e) := Nat.Coprime.pow_right e (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn'))
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
  refine ⟨b • f, ?_⟩
  have key : f - p ^ e • (b • f) = a • (n' • f) := by
    have e1 : (p ^ e) • (b • f) = (b * ((p ^ e : ℕ) : ℤ)) • f := by
      rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
    have e2 : a • (n' • f) = (a * (n' : ℤ)) • f := by rw [mul_smul, Nat.cast_smul_eq_nsmul]
    rw [e1, e2, sub_eq_iff_eq_add, ← add_smul, hab, one_smul]
  rw [key]
  exact lo.toAddSubgroup.zsmul_mem h' a

theorem isAddTorsionFree_subquotient {V : Type*} [AddCommGroup V] [Module R V] {p : ℕ} (hp : p.Prime) (lo hi : Submodule R V)
    (sat : ∀ f, p • f ∈ lo → f ∈ lo) (clo : ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ lo) → f ∈ lo) :
    IsAddTorsionFree (hi ⧸ lo.comap hi.subtype) := by
  have z : ∀ (n : ℕ), n ≠ 0 → ∀ x : hi ⧸ lo.comap hi.subtype, n • x = 0 → x = 0 := by
    intro n hn x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp only [Submodule.subtype_apply, Submodule.coe_smul_of_tower] at hx ⊢
    exact mem_of_nsmul_mem hp lo sat clo hn _ hx
  refine ⟨fun n hn a b h => ?_⟩
  exact sub_eq_zero.1 (z n hn _ (by rw [smul_sub]; exact sub_eq_zero.2 h))

theorem isAddTorsionFree_moduleEnd {M : Type*} [AddCommGroup M] [Module R M] [IsAddTorsionFree M] : IsAddTorsionFree (Module.End R M) := by
  refine ⟨fun n hn a b h => LinearMap.ext fun m => ?_⟩
  have := LinearMap.congr_fun h m
  simp only [LinearMap.smul_apply] at this
  exact nsmul_right_injective hn this

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients
