import Mathlib
noncomputable section
namespace ArtinSoluble

def IsTorsionKilledByPow (p : ℕ) (A : Type) [AddCommGroup A] : Prop := ∃ n : ℕ, ∀ a : A, p ^ n • a = 0

section
variable {p : ℕ} [hp : Fact p.Prime] {A A' : Type} [AddCommGroup A] [AddCommGroup A']

def pmul (u : ℤ_[p]) : A →+ A :=
  (PadicInt.toZModPow (sInf {n : ℕ | ∀ a : A, p ^ n • a = 0}) u).val • AddMonoidHom.id A

theorem pmul_eq_of_cast {n k : ℕ} (h : ∀ a : A, p ^ n • a = 0) {u : ℤ_[p]}
    (hk : PadicInt.toZModPow n u = k) (a : A) : pmul u a = k • a := by
  have h0 := Nat.sInf_mem (s := {n : ℕ | ∀ a : A, p ^ n • a = 0}) ⟨n, h⟩
  have hle := Nat.sInf_le (s := {n : ℕ | ∀ a : A, p ^ n • a = 0}) h
  have := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ hle) u
  rw [RingHom.comp_apply, hk, map_natCast] at this
  rw [pmul, ← this, ZMod.val_natCast]
  exact (nsmul_eq_mod_nsmul k (h0 a)).symm

theorem pmul_eq {n : ℕ} (h : ∀ a : A, p ^ n • a = 0) (u : ℤ_[p]) (a : A) :
    pmul u a = (PadicInt.toZModPow n u).val • a := pmul_eq_of_cast h (ZMod.natCast_zmod_val _).symm a

theorem pmul_eq_smul [Module ℤ_[p] A] (h : IsTorsionKilledByPow p A) (u : ℤ_[p]) (a : A) : pmul u a = u • a := by
  obtain ⟨n, h⟩ := h
  have : u - ((PadicInt.toZModPow n u).val : ℕ) ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at this
  obtain ⟨t, ht⟩ := this
  rw [pmul_eq h, eq_comm, ← sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_smul, ← ht, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, h, smul_zero]

omit hp in
theorem IsTorsionKilledByPow.zmod (n : ℕ) : IsTorsionKilledByPow p (ZMod (p ^ n)) := ⟨n, fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

theorem pmul_zmod {n : ℕ} (u : ℤ_[p]) (a : ZMod (p ^ n)) : pmul u a = PadicInt.toZModPow n u * a := by
  rw [pmul_eq (n := n) fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul], nsmul_eq_mul,
    ZMod.natCast_zmod_val]

omit hp in
theorem IsTorsionKilledByPow.both (h : IsTorsionKilledByPow p A) (h' : IsTorsionKilledByPow p A') :
    ∃ n : ℕ, (∀ a : A, p ^ n • a = 0) ∧ ∀ a : A', p ^ n • a = 0 := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, fun a => by rw [pow_add, mul_smul, h], fun a => by rw [pow_add, mul_smul, h', smul_zero]⟩

theorem map_pmul (h : IsTorsionKilledByPow p A) (h' : IsTorsionKilledByPow p A') (f : A →+ A') (u : ℤ_[p]) (a : A) :
    f (pmul u a) = pmul u (f a) := by
  obtain ⟨n, h, h'⟩ := h.both h'
  rw [pmul_eq h, pmul_eq h', map_nsmul]

theorem pmul_one (h : IsTorsionKilledByPow p A) (a : A) : pmul (1 : ℤ_[p]) a = a := by
  obtain ⟨n, h⟩ := h
  rw [pmul_eq_of_cast h (k := 1) (by simp), one_smul]

theorem pmul_mul (h : IsTorsionKilledByPow p A) (u v : ℤ_[p]) (a : A) : pmul (u * v) a = pmul u (pmul v a) := by
  obtain ⟨n, h⟩ := h
  rw [pmul_eq h u, pmul_eq h v, ← mul_smul]
  exact pmul_eq_of_cast h (by simp) a
end

def cupOneOne {G M M' A : Type} [Mul G] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
    (B : M →+ M' →+ A) (h : G → M) (h' : G → M') (a b : G) : A := B (h a) (h' (a * b) - h' a)

namespace PoitouTate₃
variable {G X M M' A : Type} [Group G] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]

def IsRightInvariantOneCochain (J : Set G) (f : G → X) : Prop := ∀ a, ∀ j ∈ J, f (a * j) = f a
def IsRightInvariantTwoCochain (J : Set G) (c : G → G → X) : Prop := IsRightInvariantOneCochain J c ∧ ∀ a, IsRightInvariantOneCochain J (c a)
def IsRightInvariantThreeCochain (J : Set G) (t : G → G → G → X) : Prop := IsRightInvariantOneCochain J t ∧ ∀ a, IsRightInvariantTwoCochain J (t a)

variable (ρ : G → M →+ M) (H : Subgroup G)

def d1 (u : G → M) (a b : G) : M := ρ a (u b) - u (a * b) + u a
def d2 (c : G → G → M) (a b e : G) : M := ρ a (c b e) - c (a * b) e + c a (b * e) - c a b

structure IsAct : Prop where
  one : ∀ m, ρ 1 m = m
  mul : ∀ a ∈ H, ∀ b ∈ H, ∀ m, ρ (a * b) m = ρ a (ρ b m)

def H0 : Set M := {m | ∀ a ∈ H, ρ a m = m}
def IsOneCocycleOn (h : G → M) : Prop := ∀ a ∈ H, ∀ b ∈ H, h (a * b) = h a + ρ a (h b)
def IsTwoCocycleOn (c : G → G → M) : Prop := ∀ a ∈ H, ∀ b ∈ H, ∀ e ∈ H, d2 ρ c a b e = 0
def OneCoboundary (h : G → M) : Prop := ∃ m, ∀ a ∈ H, h a = ρ a m - m

def numClasses (C : Set (G → M)) : ℕ := Nat.card (Quot fun x y : C => OneCoboundary ρ H (x.1 - y.1))

def tw {p : ℕ} [Fact p.Prime] (ε : G →* ℤ_[p]ˣ) (A : Type) [AddCommGroup A] (g : G) : A →+ A := pmul (ε g : ℤ_[p])

variable [TopologicalSpace G]

def IsContinuousCochain1 (f : G → X) : Prop := ∃ N : OpenNormalSubgroup G, IsRightInvariantOneCochain N f
def IsContinuousCochain2 (c : G → G → X) : Prop := ∃ N : OpenNormalSubgroup G, IsRightInvariantTwoCochain N c

structure Z1 (h : G → M) : Prop where
  sm : IsContinuousCochain1 h
  cyc : IsOneCocycleOn ρ H h
structure Z2 (c : G → G → M) : Prop where
  sm : IsContinuousCochain2 c
  cyc : IsTwoCocycleOn ρ H c
def IsContinuousCoboundary2 (c : G → G → M) : Prop := ∃ u, IsContinuousCochain1 u ∧ ∀ a ∈ H, ∀ b ∈ H, c a b = d1 ρ u a b

structure IsMod (p : ℕ) : Prop where
  finite : Finite M
  tors : IsTorsionKilledByPow p M
  sm : IsContinuousCochain1 ρ
  act : IsAct ρ H

structure IsDual {p : ℕ} [Fact p.Prime] (ε : G →* ℤ_[p]ˣ) (H : Subgroup G) (ρ : G → M →+ M) (ρ' : G → M' →+ M')
    (B : M →+ M' →+ A) : Prop where
  left : IsMod ρ H p
  right : IsMod ρ' H p
  tors : IsTorsionKilledByPow p A
  cyclic : IsAddCyclic A
  equiv : ∀ g ∈ H, ∀ x y, B (ρ g x) (ρ' g y) = tw ε A g (B x y)
  sepLeft : ∀ x, (∀ y, B x y = 0) → x = 0
  sepRight : ∀ y, (∀ x, B x y = 0) → y = 0

abbrev InvMap (G : Type) : Type 1 := ∀ (A : Type) [AddCommGroup A], (G → G → A) → A

structure IsInv {p : ℕ} [Fact p.Prime] (ε : G →* ℤ_[p]ˣ) (H : Subgroup G) (inv : InvMap G) : Prop where
  map : ∀ {A A' : Type} [AddCommGroup A] [AddCommGroup A'], IsTorsionKilledByPow p A → IsTorsionKilledByPow p A' → ∀ (f : A →+ A') {c},
    Z2 (tw ε A) H c → inv A' (fun a b => f (c a b)) = f (inv A c)
  eq_zero : ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw ε A) H c → (inv A c = 0 ↔ IsContinuousCoboundary2 (tw ε A) H c)
  surj : ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A → ∀ x : A, ∃ c, Z2 (tw ε A) H c ∧ inv A c = x

structure LocalDuality {p : ℕ} [Fact p.Prime] (ε : G →* ℤ_[p]ˣ) (H : Subgroup G) (inv : InvMap G) : Prop
    extends IsInv ε H inv where
  one : ∀ {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A},
    IsDual ε H ρ ρ' B → ∀ {h}, Z1 ρ H h → (∀ h', Z1 ρ' H h' → inv A (cupOneOne B h h') = 0) → OneCoboundary ρ H h
  two : ∀ {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A},
    IsDual ε H ρ ρ' B → ∀ {c}, Z2 ρ H c → (∀ y ∈ H0 ρ' H, inv A (fun a b => B (c a b) y) = 0) → IsContinuousCoboundary2 ρ H c
  zero : ∀ {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A},
    IsDual ε H ρ ρ' B → ∀ y ∈ H0 ρ' H, (∀ c, Z2 ρ H c → inv A (fun a b => B (c a b) y) = 0) → y = 0

def SelmerCocycles₃ {ι : Type} (J : Set G) (D : ι → Subgroup G) (Z : Finset ι) : Set (G → M) :=
  {h | Z1 ρ H h ∧ (∀ j ∈ J, h j = 0) ∧ ∀ i ∈ Z, OneCoboundary ρ (D i) h}

end PoitouTate₃
end ArtinSoluble
