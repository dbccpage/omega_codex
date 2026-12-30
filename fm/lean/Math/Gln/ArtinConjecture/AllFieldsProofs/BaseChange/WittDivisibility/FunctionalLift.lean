import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.PadicFunctionalLift

theorem toAddCircle_surj_of_nsmul {N : ℕ} [NeZero N] (u : UnitAddCircle) (hu : N • u = 0) :
    ∃ a : ZMod N, ZMod.toAddCircle a = u := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff hN).1 hu
  refine ⟨(m : ZMod N), ?_⟩
  rw [ZMod.toAddCircle_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hm, mul_one]

theorem smul_toAddCircle {p : ℕ} (n : ℕ) [NeZero (p ^ n)] [NeZero (p ^ (n + 1))]
    (a : ZMod (p ^ (n + 1))) :
    p • (ZMod.toAddCircle a : UnitAddCircle) =
      ZMod.toAddCircle (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) a) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  rw [ZMod.toAddCircle_intCast, map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) j,
    ZMod.toAddCircle_intCast, ← AddCircle.coe_nsmul]
  congr 1
  have hp0 : p ≠ 0 := fun h => NeZero.ne (p ^ (n + 1)) (by simp [h])
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  rw [nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem step {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]
    (hM : ∀ x : M, p • x = 0 → x = 0) (n : ℕ) (ψ : M →+ ZMod (p ^ n)) :
    ∃ ψ' : M →+ ZMod (p ^ (n + 1)),
      ∀ x, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (ψ' x) = ψ x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f : M →ₗ[ℤ] M := (p : ℤ) • LinearMap.id
  have hf0 : ∀ y, f y = p • y := fun y => by simp [f]
  have hf : Function.Injective f := by
    intro y z hyz
    have : p • (y - z) = 0 := by rw [smul_sub, ← hf0, ← hf0, hyz, sub_self]
    exact sub_eq_zero.1 (hM _ this)
  let g : M →ₗ[ℤ] UnitAddCircle := (ZMod.toAddCircle.comp ψ).toIntLinearMap
  obtain ⟨θ, hθ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property f hf g
  have hθp : ∀ y, p • θ y = ZMod.toAddCircle (ψ y) := by
    intro y
    have := LinearMap.congr_fun hθ y
    rw [LinearMap.comp_apply, hf0, map_nsmul] at this
    exact this
  have key : ∀ x, (p ^ (n + 1)) • θ x = 0 := by
    intro x
    rw [← map_nsmul, show (p ^ (n + 1)) • x = p • (p ^ n • x) by rw [smul_smul, ← pow_succ'],
      map_nsmul, hθp, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  choose a ha using fun x => toAddCircle_surj_of_nsmul (θ x) (key x)
  have inj := ZMod.toAddCircle_injective (p ^ (n + 1))
  let ψ' : M →+ ZMod (p ^ (n + 1)) := AddMonoidHom.mk' a (fun x y => inj (by
    rw [map_add, ha, ha, ha, map_add]))
  refine ⟨ψ', fun x => ZMod.toAddCircle_injective (p ^ n) ?_⟩
  rw [← smul_toAddCircle]
  show p • ZMod.toAddCircle (a x) = _
  rw [ha, hθp]

theorem mem_smul_top_iff {p : ℕ} [hp : Fact p.Prime] (j : ℕ) (z : ℤ_[p]) :
    z ∈ (IsLocalRing.maximalIdeal ℤ_[p]) ^ j • (⊤ : Submodule ℤ_[p] ℤ_[p]) ↔
      z ∈ Ideal.span {(p : ℤ_[p]) ^ j} := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]

theorem toZModPow_natCast_val {p : ℕ} [hp : Fact p.Prime] (j : ℕ) (c : ZMod (p ^ j)) :
    PadicInt.toZModPow j ((c.val : ℕ) : ℤ_[p]) = c := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem lift {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]
    (hM : ∀ x : M, p • x = 0 → x = 0) (ψ : M →+ ZMod p) :
    ∃ ℓ : M →+ ℤ_[p], ∀ x, PadicInt.toZMod (ℓ x) = ψ x := by
  classical
  choose S hS using fun n (φ : M →+ ZMod (p ^ n)) => step hM n φ
  have h01 : p ^ (0 + 1) ∣ p := by simp
  let ψ1 : M →+ ZMod (p ^ (0 + 1)) :=
    (ZMod.castHom h01 (ZMod (p ^ (0 + 1)))).toAddMonoidHom.comp ψ
  let Ψ : (n : ℕ) → M →+ ZMod (p ^ (n + 1)) := fun n =>
    Nat.rec (motive := fun n => M →+ ZMod (p ^ (n + 1))) ψ1 (fun n φ => S (n + 1) φ) n
  have hΨ0 : Ψ 0 = ψ1 := rfl
  have hΨs : ∀ n, Ψ (n + 1) = S (n + 1) (Ψ n) := fun n => rfl
  have compat : ∀ m n (h : m ≤ n) x,
      ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) (ZMod (p ^ (m + 1))) (Ψ n x) = Ψ m x := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => intro x; rw [ZMod.castHom_self]; rfl
    | succ n hmn ih =>
      intro x
      rw [← ih x, hΨs, ← hS (n + 1) (Ψ n) x, ← RingHom.comp_apply, ZMod.castHom_comp]
  let f : M → ℕ → ℤ_[p] := fun x n => (((Ψ n x).val : ℕ) : ℤ_[p])
  have hf : ∀ x m n, m ≤ n → PadicInt.toZModPow (m + 1) (f x n) = Ψ m x := by
    intro x m n h
    simp only [f]
    rw [map_natCast, ZMod.natCast_val, ← compat m n h x, ZMod.castHom_apply]
  have hfm : ∀ x m n, m ≤ n → f x m - f x n ∈ Ideal.span {(p : ℤ_[p]) ^ (m + 1)} := by
    intro x m n h
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hf x m n h, hf x m m le_rfl, sub_self]
  have hspan : ∀ j, Ideal.span {(p : ℤ_[p]) ^ (j + 1)} ≤ Ideal.span {(p : ℤ_[p]) ^ j} := by
    intro j
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ (Nat.le_succ j)
  have hprec : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] := inferInstance
  have hhaus : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] := inferInstance
  choose L hL using fun x => hprec.prec (f := f x) (fun {m n} h => by
    rw [SModEq.sub_mem, mem_smul_top_iff]
    exact hspan m (hfm x m n h))
  have hL' : ∀ x n, f x n - L x ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    intro x n
    have := hL x n
    rw [SModEq.sub_mem, mem_smul_top_iff] at this
    exact this
  have hadd : ∀ x y, L (x + y) = L x + L y := by
    intro x y
    have hd : ∀ n, L (x + y) - (L x + L y) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
      intro n
      have hmid : f (x + y) n - f x n - f y n ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
        apply hspan n
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_sub, hf _ n n le_rfl,
          hf _ n n le_rfl, hf _ n n le_rfl, map_add, sub_sub, sub_self]
      have e : L (x + y) - (L x + L y) =
          (f x n - L x) + (f y n - L y) - (f (x + y) n - L (x + y)) +
            (f (x + y) n - f x n - f y n) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (hL' x n) (hL' y n)) (hL' _ n)) hmid
    have := hhaus.haus (L (x + y) - (L x + L y)) (fun n => by
      rw [SModEq.sub_mem, sub_zero, mem_smul_top_iff]; exact hd n)
    exact sub_eq_zero.1 this
  refine ⟨AddMonoidHom.mk' L hadd, fun x => ?_⟩
  show PadicInt.toZMod (L x) = ψ x
  have h1 : L x - f x 0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    have : L x - f x 0 ∈ Ideal.span {(p : ℤ_[p]) ^ (0 + 1)} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hf x 0 0 le_rfl]
      have := hL' x 1
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this
      rw [← this, hf x 0 1 (Nat.zero_le 1), sub_self]
    simpa using this
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  rw [h1]
  simp only [f, hΨ0, ψ1]
  rw [map_natCast, ZMod.natCast_val, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, ZMod.castHom_apply]
  have e : ∀ c : ZMod p, ((c.cast : ZMod (p ^ (0 + 1))).cast : ZMod p) = c := by
    intro c
    have := RingHom.congr_fun (ZMod.castHom_comp (show p ∣ p ^ (0 + 1) by simp) h01) c
    rw [ZMod.castHom_self, RingHom.comp_apply, ZMod.castHom_apply, ZMod.castHom_apply,
      RingHom.id_apply] at this
    exact this
  exact e _

end ArtinAllFieldsProofs.PadicFunctionalLift
