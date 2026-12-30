import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.NormalFormStatement

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP

section G
variable {G : Type*} [Group G]

theorem pow_conj_eq_prod_conj_inv_mul (a b w : G) (h : a * b * a⁻¹ * b⁻¹ * w = 1) (n : ℕ) :
    a ^ n * b * (a ^ n)⁻¹ = ((List.range n).map fun k => a ^ k * w * (a ^ k)⁻¹).prod⁻¹ * b := by
  have h1 : a * b * a⁻¹ * b⁻¹ = w⁻¹ := eq_inv_of_mul_eq_one_left h
  have hab : a * b * a⁻¹ = w⁻¹ * b := by
    calc a * b * a⁻¹ = (a * b * a⁻¹ * b⁻¹) * b := by group
      _ = w⁻¹ * b := by rw [h1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append]
    calc a ^ (n + 1) * b * (a ^ (n + 1))⁻¹ = a ^ n * (a * b * a⁻¹) * (a ^ n)⁻¹ := by group
      _ = (a ^ n * w * (a ^ n)⁻¹)⁻¹ * (a ^ n * b * (a ^ n)⁻¹) := by rw [hab]; group
      _ = _ := by rw [ih]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; group

theorem pow_commutator_mul_prod_conj_eq_one (a b w : G) (h : a * b * a⁻¹ * b⁻¹ * w = 1) (n : ℕ) :
    a ^ n * b * (a ^ n)⁻¹ * b⁻¹ * ((List.range n).map fun k => a ^ k * w * (a ^ k)⁻¹).prod = 1 := by
  rw [pow_conj_eq_prod_conj_inv_mul a b w h n]; group

theorem pow_mul_pow_mod_inv_eq_pow_div (x : G) (p n : ℕ) : x ^ n * (x ^ (n % p))⁻¹ = (x ^ p) ^ (n / p) := by
  have h := Nat.div_add_mod n p
  calc x ^ n * (x ^ (n % p))⁻¹ = x ^ (p * (n / p) + n % p) * (x ^ (n % p))⁻¹ := by rw [h]
    _ = (x ^ p) ^ (n / p) := by rw [pow_add, pow_mul, mul_inv_cancel_right]

end G

theorem ofFn_range {α : Type*} (g : ℕ → α) :
    ∀ n, List.ofFn (fun j : Fin n => g j) = (List.range n).map g
  | 0 => by simp
  | n + 1 => by
    rw [List.ofFn_succ', List.range_succ, List.map_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ofFn_range g n]
    simp

variable (p : ℕ)

def zmodShiftAut (P : Type*) [Group P] : Multiplicative (ZMod p) →* MulAut (ZMod p → P) where
  toFun k :=
    { toFun := fun f j => f (j + Multiplicative.toAdd k)
      invFun := fun f j => f (j - Multiplicative.toAdd k)
      left_inv := fun f => by funext j; simp
      right_inv := fun f => by funext j; simp
      map_mul' := fun f g => rfl }
  map_one' := by ext f j; simp
  map_mul' := fun k l => by ext f j; simp [add_assoc]

@[simp] theorem zmodShiftAut_apply (P : Type*) [Group P] (k : Multiplicative (ZMod p)) (f : ZMod p → P)
    (j : ZMod p) : zmodShiftAut p P k f j = f (j + Multiplicative.toAdd k) := rfl

abbrev zmodWreathProduct₂ (P : Type*) [Group P] := (ZMod p → P) ⋊[zmodShiftAut p P] Multiplicative (ZMod p)

variable {p}

theorem finite_zmodWreathProduct [hp : Fact p.Prime] (P : Type*) [Group P] [Finite P] : Finite (zmodWreathProduct₂ p P) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact Finite.of_injective (fun x : zmodWreathProduct₂ p P => (x.left, x.right))
    (fun x y h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem isPGroup_zmodWreathProduct [hp : Fact p.Prime] (P : Type*) [Group P] [Finite P] (hP : IsPGroup p P) :
    IsPGroup p (zmodWreathProduct₂ p P) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  haveI := finite_zmodWreathProduct (p := p) P
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hP
  refine (IsPGroup.iff_card).2 ⟨n * p + 1, ?_⟩
  have e : zmodWreathProduct₂ p P ≃ (ZMod p → P) × Multiplicative (ZMod p) :=
    ⟨fun x => (x.left, x.right), fun q => ⟨q.1, q.2⟩, fun x => rfl, fun q => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, hn,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p), Nat.card_zmod,
    ← pow_mul, pow_succ]

theorem zmod_pgroup [hp : Fact p.Prime] : IsPGroup p (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine (IsPGroup.iff_card).2 ⟨1, ?_⟩
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p), Nat.card_zmod,
    pow_one]

section W
variable {P : Type*} [Group P]

theorem zmodWreathProduct_pow_right (x : zmodWreathProduct₂ p P) (hx : x.right = Multiplicative.ofAdd 1) (n : ℕ) :
    (x ^ n).right = Multiplicative.ofAdd (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SemidirectProduct.mul_right, ih, hx, ← ofAdd_add]; push_cast; rfl

theorem zmodWreathProduct_pow_left (f : ZMod p → P) (n : ℕ) (j : ZMod p) :
    ((⟨f, Multiplicative.ofAdd 1⟩ : zmodWreathProduct₂ p P) ^ n).left j =
      ((List.range n).map fun k : ℕ => f (j + k)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SemidirectProduct.mul_left, Pi.mul_apply, ih,
      zmodWreathProduct_pow_right _ rfl n, List.range_succ, List.map_append, List.prod_append]
    simp

theorem zmodWreathProduct_conj_inl_left (Y : zmodWreathProduct₂ p P) (X : ZMod p → P) (j : ZMod p) :
    (Y * SemidirectProduct.inl X * Y⁻¹).left j =
      Y.left j * X (j + Multiplicative.toAdd Y.right) * (Y.left j)⁻¹ := by
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]

def wreathCoordA [Fact p.Prime] (α0 : P) : ZMod p → P := fun j => if j.val = p - 1 then α0 else 1

def wreathCoordB [Fact p.Prime] (β0 : P) (Ω : ℕ → P) : ZMod p → P :=
  fun j => ((List.range j.val).map Ω).prod⁻¹ * β0

theorem surfaceIndexP_key [hp : Fact p.Prime] (α0 β0 : P) (Ω : ℕ → P)
    (hrel : α0 * β0 * α0⁻¹ * β0⁻¹ * ((List.range p).map Ω).prod = 1) (j : ZMod p) :
    wreathCoordA α0 j * wreathCoordB β0 Ω (j + 1) * (wreathCoordA α0 j)⁻¹ * (wreathCoordB β0 Ω j)⁻¹ * Ω j.val = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hv : (j + 1).val = (j.val + 1) % p := by rw [ZMod.val_add, ZMod.val_one]
  have hlt := ZMod.val_lt j
  rcases Nat.lt_or_ge (j.val + 1) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hv
    have hne : j.val ≠ p - 1 := by omega
    simp only [wreathCoordA, wreathCoordB, if_neg hne, hv, List.range_succ, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    group
  · have hj : j.val = p - 1 := by omega
    have h0 : (j + 1).val = 0 := by rw [hv, show j.val + 1 = p by omega, Nat.mod_self]
    have hp1 : p = (p - 1) + 1 := by omega
    rw [hp1, List.range_succ, List.map_append, List.prod_append] at hrel
    simp only [wreathCoordA, wreathCoordB, h0, hj, List.range_zero, List.map_nil, List.prod_nil,
      inv_one, one_mul, ite_true]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hrel
    calc _ = α0 * β0 * α0⁻¹ * β0⁻¹ *
          (((List.range (p - 1)).map Ω).prod * Ω (p - 1)) := by group
      _ = 1 := hrel

theorem zmodWreathProduct_commutator_mul_inl_eq_one [hp : Fact p.Prime] (α0 β0 : P) (Ω : ℕ → P)
    (hrel : α0 * β0 * α0⁻¹ * β0⁻¹ * ((List.range p).map Ω).prod = 1) :
    (⟨wreathCoordA α0, Multiplicative.ofAdd 1⟩ : zmodWreathProduct₂ p P) * ⟨wreathCoordB β0 Ω, 1⟩ *
      (⟨wreathCoordA α0, Multiplicative.ofAdd 1⟩ : zmodWreathProduct₂ p P)⁻¹ * (⟨wreathCoordB β0 Ω, 1⟩ : zmodWreathProduct₂ p P)⁻¹ *
      SemidirectProduct.inl (fun j => Ω j.val) = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext j
    have := surfaceIndexP_key α0 β0 Ω hrel j
    simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left] at this ⊢
    convert this using 2
  · simp

theorem prod_wreathCoordA_range_eq_one [hp : Fact p.Prime] (α0 : P) (n : ℕ) (hn : n < p) :
    ((List.range n).map fun k : ℕ => wreathCoordA α0 ((0 : ZMod p) + ((k : ℕ) : ZMod p))).prod = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  apply List.prod_eq_one
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have : k % p ≠ p - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp [wreathCoordA, ZMod.val_natCast, this]

theorem prod_wreathCoordA_range_prime [hp : Fact p.Prime] (α0 : P) :
    ((List.range p).map fun k : ℕ => wreathCoordA α0 ((0 : ZMod p) + ((k : ℕ) : ZMod p))).prod = α0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 := hp.out.one_lt
  have hr : List.range p = List.range (p - 1) ++ [p - 1] := by
    rw [← List.range_succ]; congr 1; omega
  rw [hr, List.map_append, List.prod_append, prod_wreathCoordA_range_eq_one α0 (p - 1) (by omega)]
  have : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp [wreathCoordA, this]

end W
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
