import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

section Abstract
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {S T : Type} [MulAction κˣ S] [MulAction κˣ T]

abbrev TwP (κ : Type) [Field κ] (S : Type) [MulAction κˣ S] : Type := ArtinAllFields.Tr.TwistedCoefficientModule (Units.coeHom κ) S

namespace TwDec
open ArtinAllFields.Tr

theorem iter_smul {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (m : ℕ) (a : κˣ) (s : S) :
    γ^[m] (a • s) = a • γ^[m] s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hγ, ih]

omit [Fact p.Prime] in
theorem iter_mod {γ : S → S} (hp : γ^[p] = id) (m : ℕ) : γ^[m] = γ^[m % p] := by
  conv_lhs => rw [← Nat.div_add_mod m p]
  rw [Function.iterate_add, Function.iterate_mul, hp, Function.iterate_id]
  rfl

omit [Fact p.Prime] in
theorem iter_mul_p {γ : S → S} (hp : γ^[p] = id) (k : ℕ) : γ^[p * k] = id := by
  rw [Function.iterate_mul, hp, Function.iterate_id]

theorem iter_inv_apply {γ : S → S} (hp : γ^[p] = id) (i : ℕ) (s : S) : γ^[i] (γ^[(p - 1) * i] s) = s := by
  rw [← Function.iterate_add_apply]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have : i + (p - 1) * i = p * i := by
    rw [Nat.sub_mul, one_mul]; have : i ≤ p * i := Nat.le_mul_of_pos_left i hp1; omega
  rw [this, iter_mul_p hp]; rfl

variable (κ) in
def Fr (γ : S → S) (s : S) : Prop := γ s ≠ s ∧ ∀ a : κˣ, a • s = s → a = 1

theorem unit_eq_one_of_pow {c : κˣ} (h : c ^ p = 1) : c = 1 := by
  have h1 : ((c : κ) - 1) ^ p = 0 := by
    rw [sub_pow_char, ← Units.val_pow_eq_pow_val, h]; simp
  have h2 : (c : κ) - 1 = 0 := pow_eq_zero_iff (Nat.Prime.ne_zero (Fact.out)) |>.mp h1
  exact Units.ext (by simpa [sub_eq_zero] using h2)

end TwDec
end Abstract

section Abstract2
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {S T : Type} [MulAction κˣ S] [MulAction κˣ T]
namespace TwDec
open ArtinAllFields.Tr

theorem iter_mul_shift {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) {m : ℕ} {c : κˣ} {r : S}
    (h : γ^[m] r = c • r) (k : ℕ) : γ^[m * k] r = c ^ k • r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, iter_smul hγ, ih, pow_succ', mul_smul]

theorem no_shift {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) {r : S}
    (hr : Fr κ γ r) {m : ℕ} (hm : m % p ≠ 0) {c : κˣ} (h : γ^[m] r = c • r) : False := by
  have h1 := iter_mul_shift hγ h p
  rw [mul_comm, iter_mul_p hp] at h1
  have hc : c = 1 := unit_eq_one_of_pow (hr.2 _ h1.symm)
  subst hc
  rw [one_smul, iter_mod hp] at h
  have hpr : p.Prime := Fact.out
  have hcop : Nat.Coprime (m % p) p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpr]
    intro hd
    exact hm (Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ hpr.pos))
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hpr.one_lt
  have h2 : γ^[m % p * u] r = r := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed h u
  rw [iter_mod hp, hu] at h2
  exact hr.1 h2

def rel (γ : S → S) (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) : Setoid S where
  r s s' := ∃ (a : κˣ) (m : ℕ), s' = a • γ^[m] s
  iseqv :=
    { refl := fun s => ⟨1, 0, by simp⟩
      symm := fun {s s'} ⟨a, m, h⟩ => ⟨a⁻¹, (p - 1) * m, by
        rw [h, iter_smul hγ, ← Function.iterate_add_apply]
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
        have : (p - 1) * m + m = p * m := by
          rw [Nat.sub_mul, one_mul]; have : m ≤ p * m := Nat.le_mul_of_pos_left m hp1; omega
        rw [this, iter_mul_p hp, smul_smul, inv_mul_cancel, one_smul]; rfl⟩
      trans := fun {s s' s''} ⟨a, m, h⟩ ⟨b, k, h'⟩ => ⟨b * a, k + m, by
        rw [h', h, iter_smul hγ, Function.iterate_add_apply, mul_smul]⟩ }

def FreeOrbitFundamentalDomain (γ : S → S) (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) : Set S :=
  {u | Fr κ γ u ∧ ∃ a : κˣ, u = a • (Quotient.mk (rel γ hγ hp) u).out}

theorem rel_out {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) (u : S) :
    (rel γ hγ hp).r (Quotient.mk (rel γ hγ hp) u).out u :=
  Quotient.exact (Quotient.out_eq _)

theorem out_eq_of_rel {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) {u v : S}
    (h : (rel γ hγ hp).r u v) : (Quotient.mk (rel γ hγ hp) u).out = (Quotient.mk (rel γ hγ hp) v).out := by
  rw [Quotient.sound h]

theorem fr_smul {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (a : κˣ) (u : S) :
    Fr κ γ (a • u) ↔ Fr κ γ u := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [hγ, h]), fun b hb => h2 b ?_⟩
    rw [smul_comm, hb]
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, fun b hb => h2 b ?_⟩
    · rw [hγ] at h; exact smul_left_cancel a h
    · rw [smul_comm] at hb; exact smul_left_cancel a hb

omit [CharP κ p] in
theorem iter_left {γ : S → S} (hp : γ^[p] = id) (m : ℕ) (s : S) : γ^[(p - 1) * m] (γ^[m] s) = s := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, iter_inv_apply hp]

omit [CharP κ p] in
theorem iter_injective {γ : S → S} (hp : γ^[p] = id) (m : ℕ) : Function.Injective γ^[m] :=
  Function.LeftInverse.injective (iter_left hp m)

theorem fr_iter {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) (m : ℕ) (u : S) :
    Fr κ γ (γ^[m] u) ↔ Fr κ γ u := by
  have key : ∀ (m : ℕ) (u : S), Fr κ γ u → Fr κ γ (γ^[m] u) := by
    intro m u ⟨h1, h2⟩
    refine ⟨fun h => h1 (iter_injective hp m ?_), fun b hb => h2 b (iter_injective hp m ?_)⟩
    · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; exact h
    · rw [iter_smul hγ]; exact hb
  refine ⟨fun h => ?_, key m u⟩
  have := key ((p - 1) * m) _ h
  rwa [iter_left hp] at this

end TwDec
end Abstract2

section Abstract3
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {S T : Type} [MulAction κˣ S] [MulAction κˣ T]
namespace TwDec

omit [Fact p.Prime] [CharP κ p] in
theorem idx_arith {i i' : ℕ} (hp : 1 ≤ p) (hi : i < p) (hi' : i' < p) (h : ((p - 1) * i' + i) % p = 0) : i = i' := by
  have e0 : (p - 1) * i' + i' = p * i' := by
    rw [Nat.sub_mul, one_mul]; have : i' ≤ p * i' := Nat.le_mul_of_pos_left i' hp; omega
  have e1 : p * (((p - 1) * i' + i) / p) + i' = p * i' + i := by
    have := Nat.div_add_mod ((p - 1) * i' + i) p
    rw [h, Nat.add_zero] at this
    rw [this, ← e0]; omega
  generalize ((p - 1) * i' + i) / p = q at e1
  rcases lt_trichotomy q i' with hq | hq | hq
  · have h2 : p * (q + 1) ≤ p * i' := Nat.mul_le_mul_left p hq
    rw [Nat.mul_succ] at h2
    generalize p * q = A at *; generalize p * i' = B at *; omega
  · subst hq; omega
  · have h2 : p * (i' + 1) ≤ p * q := Nat.mul_le_mul_left p hq
    rw [Nat.mul_succ] at h2
    generalize p * q = A at *; generalize p * i' = B at *; omega

omit [Fact p.Prime] [CharP κ p] in
theorem idx_arith2 (hp : 1 ≤ p) (m : ℕ) : ((p - 1) * (m % p) + m) % p = 0 := by
  have e0 : (p - 1) * (m % p) + m % p = p * (m % p) := by
    rw [Nat.sub_mul, one_mul]; have : m % p ≤ p * (m % p) := Nat.le_mul_of_pos_left _ hp; omega
  have hm := Nat.mod_add_div m p
  have : (p - 1) * (m % p) + m = p * (m % p + m / p) := by
    calc (p - 1) * (m % p) + m = (p - 1) * (m % p) + (m % p + p * (m / p)) := by rw [hm]
      _ = p * (m % p) + p * (m / p) := by rw [← e0]; ring
      _ = p * (m % p + m / p) := by ring
  rw [this, Nat.mul_mod_right]

theorem rel_smul {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) (a : κˣ) (u : S) :
    (rel γ hγ hp).r u (a • u) := ⟨a, 0, rfl⟩

theorem rel_iter {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) (m : ℕ) (u : S) :
    (rel γ hγ hp).r u (γ^[m] u) := ⟨1, m, (one_smul _ _).symm⟩

theorem smul_mem_Rset_iff {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) (a : κˣ) (u : S) :
    a • u ∈ FreeOrbitFundamentalDomain γ hγ hp ↔ u ∈ FreeOrbitFundamentalDomain γ hγ hp := by
  have ho := out_eq_of_rel hγ hp (rel_smul hγ hp a u)
  simp only [FreeOrbitFundamentalDomain, Set.mem_ofPred_eq, ← ho, fr_smul hγ]
  refine and_congr_right fun _ => ⟨fun ⟨b, hb⟩ => ⟨a⁻¹ * b, ?_⟩, fun ⟨b, hb⟩ => ⟨a * b, ?_⟩⟩
  · rw [mul_smul, ← hb, inv_smul_smul]
  · rw [mul_smul, ← hb]

theorem exists_unique_idx {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) {s : S}
    (hs : Fr κ γ s) : ∃ i, i < p ∧ γ^[(p - 1) * i] s ∈ FreeOrbitFundamentalDomain γ hγ hp ∧
      ∀ i', i' < p → γ^[(p - 1) * i'] s ∈ FreeOrbitFundamentalDomain γ hγ hp → i' = i := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpos : 0 < p := hp1
  set r0 := (Quotient.mk (rel γ hγ hp) s).out with hr0
  obtain ⟨a, m, hm⟩ := rel_out hγ hp s
  rw [← hr0] at hm
  have hfr0 : Fr κ γ r0 := by
    have := hs; rw [hm, fr_smul hγ, fr_iter hγ hp] at this; exact this
  have hout : ∀ k, (Quotient.mk (rel γ hγ hp) (γ^[k] s)).out = r0 := fun k =>
    (out_eq_of_rel hγ hp (rel_iter hγ hp k s)).symm
  have hmem : ∀ i, γ^[(p - 1) * i] s ∈ FreeOrbitFundamentalDomain γ hγ hp ↔ ∃ b : κˣ, γ^[(p - 1) * i] s = b • r0 := by
    intro i
    simp only [FreeOrbitFundamentalDomain, Set.mem_ofPred_eq, hout, fr_iter hγ hp, hs, true_and]
  refine ⟨m % p, Nat.mod_lt _ hpos, ?_, ?_⟩
  · rw [hmem]
    refine ⟨a, ?_⟩
    rw [hm, iter_smul hγ, ← Function.iterate_add_apply, iter_mod hp ((p - 1) * (m % p) + m), idx_arith2 hp1]
    rfl
  · intro i' hi' hmem'
    obtain ⟨b, hb⟩ := (hmem i').1 hmem'
    by_contra hne
    have h1 : γ^[(p - 1) * i' + m % p] r0 = (a⁻¹ * b) • r0 := by
      have e : s = a • γ^[m % p] r0 := by rw [hm, iter_mod hp m]
      have := hb
      rw [e, iter_smul hγ, ← Function.iterate_add_apply] at this
      rw [mul_smul, ← this, inv_smul_smul]
    exact no_shift hγ hp hfr0 (fun h0 => hne (idx_arith hp1 (Nat.mod_lt _ hpos) hi' h0).symm) h1

end TwDec
end Abstract3

section Abstract4
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {S T : Type} [MulAction κˣ S] [MulAction κˣ T]
namespace TwDec
open ArtinAllFields.Tr

theorem of_eq_zero_of_smul {a : κˣ} {s : S} (ha : a ≠ 1) (h : a • s = s) : TwistedCoefficientModule.of (Units.coeHom κ) s = 0 := by
  have e := TwistedCoefficientModule.of_smul (Units.coeHom κ) a s
  rw [h] at e
  have h1 : ((a : κ) - 1) • TwistedCoefficientModule.of (Units.coeHom κ) s = 0 := by
    rw [sub_smul, one_smul, ← Units.coeHom_apply, ← e, sub_self]
  have h2 : (a : κ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact fun h' => ha (Units.ext h')
  exact (smul_eq_zero.mp h1).resolve_left h2

open scoped Classical in
def rho (j : T → S) (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j) :
    TwP κ S →ₗ[κ] TwP κ T :=
  TwistedCoefficientModule.lift (Units.coeHom κ) (fun s => if h : ∃ t, j t = s then TwistedCoefficientModule.of (Units.coeHom κ) h.choose else 0) (by
    intro a s
    by_cases h : ∃ t, j t = s
    · have h' : ∃ t, j t = a • s := ⟨a • h.choose, by rw [hj, h.choose_spec]⟩
      rw [dif_pos h', dif_pos h]
      have : h'.choose = a • h.choose := hji (by rw [h'.choose_spec, hj, h.choose_spec])
      rw [this, TwistedCoefficientModule.of_smul]
    · have h' : ¬ ∃ t, j t = a • s := fun ⟨t, ht⟩ => h ⟨a⁻¹ • t, by rw [hj, ht, inv_smul_smul]⟩
      rw [dif_neg h', dif_neg h, smul_zero])

theorem rho_of_mem {j : T → S} (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j) (t : T) :
    rho j hj hji (TwistedCoefficientModule.of (Units.coeHom κ) (j t)) = TwistedCoefficientModule.of (Units.coeHom κ) t := by
  classical
  have h : ∃ t', j t' = j t := ⟨t, rfl⟩
  simp only [rho, TwistedCoefficientModule.lift_of]
  rw [dif_pos h, hji h.choose_spec]

theorem rho_of_not_mem {j : T → S} (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j) {s : S}
    (hs : ¬ ∃ t, j t = s) : rho j hj hji (TwistedCoefficientModule.of (Units.coeHom κ) s) = 0 := by
  classical
  simp only [rho, TwistedCoefficientModule.lift_of]
  rw [dif_neg hs]

theorem rho_iota {j : T → S} (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j) (z : TwP κ T) :
    rho j hj hji (TwistedCoefficientModule.map (Units.coeHom κ) j hj z) = z := by
  have : rho j hj hji ∘ₗ TwistedCoefficientModule.map (Units.coeHom κ) j hj = LinearMap.id :=
    TwistedCoefficientModule.hom_ext _ fun t => by simp [rho_of_mem]
  exact congrArg (fun f : TwP κ T →ₗ[κ] TwP κ T => f z) this

theorem rho_G {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id)
    {j : T → S} (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j)
    (hjr : ∀ s, γ s = s ↔ s ∈ Set.range j) (x : TwP κ S) :
    rho j hj hji (TwistedCoefficientModule.map (Units.coeHom κ) γ hγ x) = rho j hj hji x := by
  have : rho j hj hji ∘ₗ TwistedCoefficientModule.map (Units.coeHom κ) γ hγ = rho j hj hji := TwistedCoefficientModule.hom_ext _ fun s => by
    simp only [LinearMap.comp_apply, TwistedCoefficientModule.map_of]
    by_cases hs : γ s = s
    · rw [hs]
    · have h1 : ¬ ∃ t, j t = s := fun h => hs ((hjr s).2 h)
      have h2 : ¬ ∃ t, j t = γ s := fun h => hs (iter_injective hp 1 ((hjr (γ s)).2 h))
      rw [rho_of_not_mem hj hji h1, rho_of_not_mem hj hji h2]
  exact congrArg (fun f : TwP κ S →ₗ[κ] TwP κ T => f x) this

theorem map_iter {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (i : ℕ) (x : TwP κ S) :
    (TwistedCoefficientModule.map (Units.coeHom κ) γ hγ ^ i) x = TwistedCoefficientModule.map (Units.coeHom κ) (γ^[i]) (iter_smul hγ i) x := by
  induction i generalizing x with
  | zero =>
    have : TwistedCoefficientModule.map (Units.coeHom κ) (γ^[0]) (iter_smul hγ 0) = (LinearMap.id : TwP κ S →ₗ[κ] TwP κ S) :=
      TwistedCoefficientModule.hom_ext _ fun s => by simp
    rw [this]; rfl
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    have : TwistedCoefficientModule.map (Units.coeHom κ) (γ^[i]) (iter_smul hγ i) ∘ₗ TwistedCoefficientModule.map (Units.coeHom κ) γ hγ =
        TwistedCoefficientModule.map (Units.coeHom κ) (γ^[i + 1]) (iter_smul hγ (i + 1)) :=
      TwistedCoefficientModule.hom_ext _ fun s => by simp
    exact congrArg (fun f : TwP κ S →ₗ[κ] TwP κ S => f x) this

open scoped Classical in
def piR (γ : S → S) (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id) : TwP κ S →ₗ[κ] TwP κ S :=
  TwistedCoefficientModule.lift (Units.coeHom κ) (fun u => if u ∈ FreeOrbitFundamentalDomain γ hγ hp then TwistedCoefficientModule.of (Units.coeHom κ) u else 0) (by
    intro a u
    by_cases h : u ∈ FreeOrbitFundamentalDomain γ hγ hp
    · rw [if_pos ((smul_mem_Rset_iff hγ hp a u).2 h), if_pos h, TwistedCoefficientModule.of_smul]
    · rw [if_neg (fun h' => h ((smul_mem_Rset_iff hγ hp a u).1 h')), if_neg h, smul_zero])

theorem reducedGammaSet_isFreeNonFixed {γ : S → S} {hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s} {hp : γ^[p] = id} {u : S}
    (h : u ∈ FreeOrbitFundamentalDomain γ hγ hp) : Fr κ γ u := h.1

theorem ki {γ : S → S} (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id)
    (δ : S → S) (hδ : ∀ (a : κˣ) s, δ (a • s) = a • δ s) (hδe : ∀ s, δ s = γ^[p - 1] s)
    {j : T → S} (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j)
    (hjr : ∀ s, γ s = s ↔ s ∈ Set.range j) (x : TwP κ S) :
    ∑ i ∈ Finset.range p, (TwistedCoefficientModule.map (Units.coeHom κ) γ hγ ^ i) (piR γ hγ hp ((TwistedCoefficientModule.map (Units.coeHom κ) δ hδ ^ i) x)) =
      x - TwistedCoefficientModule.map (Units.coeHom κ) j hj (rho j hj hji x) := by
  classical
  have hδi : ∀ i s, δ^[i] s = γ^[(p - 1) * i] s := by
    intro i; induction i with
    | zero => intro s; rfl
    | succ i ih => intro s; rw [Function.iterate_succ_apply', ih, hδe, ← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm]
  let L : TwP κ S →ₗ[κ] TwP κ S := ∑ i ∈ Finset.range p,
    (TwistedCoefficientModule.map (Units.coeHom κ) γ hγ ^ i) ∘ₗ piR γ hγ hp ∘ₗ (TwistedCoefficientModule.map (Units.coeHom κ) δ hδ ^ i)
  have hL : L = LinearMap.id - TwistedCoefficientModule.map (Units.coeHom κ) j hj ∘ₗ rho j hj hji := TwistedCoefficientModule.hom_ext _ fun s => by
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_iter, TwistedCoefficientModule.map_of]
    have hterm : ∀ i, TwistedCoefficientModule.map (Units.coeHom κ) (γ^[i]) (iter_smul hγ i) (piR γ hγ hp (TwistedCoefficientModule.of (Units.coeHom κ) (δ^[i] s))) =
        if γ^[(p - 1) * i] s ∈ FreeOrbitFundamentalDomain γ hγ hp then TwistedCoefficientModule.of (Units.coeHom κ) s else 0 := by
      intro i
      simp only [piR, TwistedCoefficientModule.lift_of, hδi]
      split_ifs
      · rw [TwistedCoefficientModule.map_of, iter_inv_apply hp]
      · rw [map_zero]
    simp only [hterm]
    by_cases hfix : γ s = s
    · obtain ⟨t, rfl⟩ := (hjr s).1 hfix
      rw [rho_of_mem, TwistedCoefficientModule.map_of, sub_self]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro hm
      have := (reducedGammaSet_isFreeNonFixed hm).1
      rw [Function.iterate_fixed hfix] at this
      exact this hfix
    · have hnm : ¬ ∃ t, j t = s := fun h => hfix ((hjr s).2 h)
      rw [rho_of_not_mem hj hji hnm, map_zero, sub_zero]
      by_cases hfree : ∀ a : κˣ, a • s = s → a = 1
      · obtain ⟨i0, hi0, hmem, huniq⟩ := exists_unique_idx hγ hp (⟨hfix, hfree⟩ : Fr κ γ s)
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hmem]
        · intro i hi hne
          rw [if_neg]
          exact fun h => hne (huniq i (Finset.mem_range.1 hi) h)
        · intro h; exact absurd (Finset.mem_range.2 hi0) h
      · push Not at hfree
        obtain ⟨a, ha, ha1⟩ := hfree
        rw [of_eq_zero_of_smul ha1 ha]
        exact Finset.sum_eq_zero fun i _ => by split_ifs <;> rfl
  have := congrArg (fun f : TwP κ S →ₗ[κ] TwP κ S => f x) hL
  simpa [L, LinearMap.sum_apply] using this

end TwDec
end Abstract4

section Abstract5
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {S T : Type} [MulAction κˣ S] [MulAction κˣ T]
open ArtinAllFields.Tr TwDec

theorem tw_decomp (γ : S → S) (hγ : ∀ (a : κˣ) s, γ (a • s) = a • γ s) (hp : γ^[p] = id)
    (j : T → S) (hj : ∀ (a : κˣ) t, j (a • t) = a • j t) (hji : Function.Injective j)
    (hjr : ∀ s, γ s = s ↔ s ∈ Set.range j) :
    Function.Injective (ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj) ∧
    (∀ y z, (LinearMap.id - ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) γ hγ : TwP κ S →ₗ[κ] TwP κ S) y = ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj z →
      ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj z = 0) ∧
    (∀ y z, (∑ i ∈ Finset.range p, ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) γ hγ ^ i) y = ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj z →
      ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj z = 0) ∧
    (∀ x, (LinearMap.id - ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) γ hγ : TwP κ S →ₗ[κ] TwP κ S) x = 0 → ∃ y z,
      x = (∑ i ∈ Finset.range p, ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) γ hγ ^ i) y + ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj z) ∧
    (∀ x, (∑ i ∈ Finset.range p, ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) γ hγ ^ i) x = 0 → ∃ y z,
      x = (LinearMap.id - ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) γ hγ : TwP κ S →ₗ[κ] TwP κ S) y + ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) j hj z) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set G := TwistedCoefficientModule.map (Units.coeHom κ) γ hγ with hG
  set ι := TwistedCoefficientModule.map (Units.coeHom κ) j hj with hι
  set ρ := rho j hj hji with hρ
  set δ : S → S := γ^[p - 1] with hδdef
  have hδ : ∀ (a : κˣ) s, δ (a • s) = a • δ s := iter_smul hγ (p - 1)
  set Gi := TwistedCoefficientModule.map (Units.coeHom κ) δ hδ with hGi
  have hδp : δ^[p] = id := by
    rw [hδdef, ← Function.iterate_mul, Nat.mul_comm, iter_mul_p hp]
  have hδδ : ∀ s, γ s = δ^[p - 1] s := by
    intro s
    rw [hδdef, ← Function.iterate_mul, iter_mod hp]
    have : (p - 1) * (p - 1) % p = 1 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      have : (q + 2 - 1) * (q + 2 - 1) = (q + 2) * q + 1 := by
        rw [show q + 2 - 1 = q + 1 by omega]; ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [this]; rfl
  have hjrδ : ∀ s, δ s = s ↔ s ∈ Set.range j := by
    intro s; rw [← hjr s]
    constructor
    · intro h
      have : γ^[p] s = γ (δ s) := by
        rw [hδdef, ← Function.iterate_succ_apply' γ (p - 1), show (p - 1).succ = p from Nat.sub_add_cancel hp1]
      rw [hp, h] at this; exact this.symm
    · intro h; rw [hδdef]; exact Function.iterate_fixed h _
  have hGGi : ∀ v, G (Gi v) = v := by
    intro v
    have : G ∘ₗ Gi = LinearMap.id := TwistedCoefficientModule.hom_ext _ fun s => by
      simp only [hG, hGi, LinearMap.comp_apply, TwistedCoefficientModule.map_of, LinearMap.id_apply, hδdef]
      rw [← Function.iterate_succ_apply' γ (p - 1), show (p - 1).succ = p from Nat.sub_add_cancel hp1, hp]; rfl
    exact congrArg (fun f : TwP κ S →ₗ[κ] TwP κ S => f v) this
  have hGi_eq : ∀ v, Gi v = (G ^ (p - 1)) v := by
    intro v; rw [hG, map_iter]
  have hρι : ∀ z, ρ (ι z) = z := rho_iota hj hji
  have hρG : ∀ x, ρ (G x) = ρ x := rho_G hγ hp hj hji hjr
  have hρGi : ∀ i x, ρ ((G ^ i) x) = ρ x := by
    intro i; induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [pow_succ', Module.End.mul_apply, hρG, ih]
  have hρτ : ∀ y, ρ ((∑ i ∈ Finset.range p, G ^ i) y) = 0 := by
    intro y
    rw [LinearMap.sum_apply, map_sum]
    simp only [hρGi, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul κ, CharP.cast_eq_zero, zero_smul]
  refine ⟨Function.LeftInverse.injective hρι, ?_, ?_, ?_, ?_⟩
  · intro y z h
    have := congrArg ρ h
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hρG, sub_self, hρι] at this
    rw [← this, map_zero]
  · intro y z h
    have := congrArg ρ h
    rw [hρτ, hρι] at this
    rw [← this, map_zero]
  · intro x hx
    have hGx : G x = x := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx; exact hx.symm
    have hGpx : ∀ i, (G ^ i) x = x := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hGx, ih]
    have hGix : ∀ i, (Gi ^ i) x = x := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hGi_eq, hGpx, ih]
    have k := ki hγ hp δ hδ (fun s => rfl) hj hji hjr x
    rw [← hGi, ← hG, ← hρ, ← hι] at k
    simp only [hGix] at k
    refine ⟨piR γ hγ hp x, ρ x, ?_⟩
    rw [LinearMap.sum_apply, k, sub_add_cancel]
  · intro x hx
    have k := ki (γ := δ) hδ hδp γ hγ hδδ hj hji hjrδ x
    rw [← hGi, ← hG, ← hρ, ← hι] at k
    set π' := piR δ hδ hδp
    have tele : ∀ i v, (LinearMap.id - G : TwP κ S →ₗ[κ] TwP κ S) ((∑ k ∈ Finset.range (i + 1), Gi ^ k) v) =
        (Gi ^ i) v - G v := by
      intro i; induction i with
      | zero => intro v; simp
      | succ i ih =>
        intro v
        rw [Finset.sum_range_succ, LinearMap.add_apply, map_add, ih]
        have : (LinearMap.id - G : TwP κ S →ₗ[κ] TwP κ S) ((Gi ^ (i + 1)) v) = (Gi ^ (i + 1)) v - (Gi ^ i) v := by
          rw [LinearMap.sub_apply, LinearMap.id_apply, pow_succ', Module.End.mul_apply, hGGi]
        rw [this]; abel
    refine ⟨∑ i ∈ Finset.range p, (∑ k ∈ Finset.range (i + 1), Gi ^ k) (π' ((G ^ i) x)), ρ x, ?_⟩
    rw [map_sum]
    simp only [tele, Finset.sum_sub_distrib]
    rw [← map_sum G, ← map_sum π']
    have hτ0 : ∑ i ∈ Finset.range p, (G ^ i) x = 0 := by rw [← LinearMap.sum_apply]; exact hx
    rw [hτ0, map_zero, map_zero, sub_zero, k, sub_add_cancel]

end Abstract5

end ArtinAllFieldsProofs.SmithTheoryCounting
