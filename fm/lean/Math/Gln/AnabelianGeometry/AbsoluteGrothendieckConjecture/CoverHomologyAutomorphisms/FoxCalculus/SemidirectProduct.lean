import Mathlib

namespace AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus
noncomputable section

@[ext] structure functionSemidirect₂ (M Q : Type) where
  f : Q → M
  q : Q

section
variable {M Q : Type} [AddCommGroup M] [Group Q]

instance instMulFunctionSemidirect : Mul (functionSemidirect₂ M Q) :=
  ⟨fun x y => ⟨fun r => x.f r + y.f (x.q⁻¹ * r), x.q * y.q⟩⟩
instance instOneFunctionSemidirect : One (functionSemidirect₂ M Q) := ⟨⟨0, 1⟩⟩
instance instInvFunctionSemidirect : Inv (functionSemidirect₂ M Q) := ⟨fun x => ⟨fun r => -x.f (x.q * r), x.q⁻¹⟩⟩

@[simp] theorem SD_mul_f (x y : functionSemidirect₂ M Q) (r : Q) : (x * y).f r = x.f r + y.f (x.q⁻¹ * r) :=
  rfl
@[simp] theorem SD_mul_q (x y : functionSemidirect₂ M Q) : (x * y).q = x.q * y.q := rfl
@[simp] theorem SD_one_f (r : Q) : (1 : functionSemidirect₂ M Q).f r = 0 := rfl
@[simp] theorem SD_one_q : (1 : functionSemidirect₂ M Q).q = 1 := rfl
@[simp] theorem SD_inv_f (x : functionSemidirect₂ M Q) (r : Q) : x⁻¹.f r = -x.f (x.q * r) := rfl
@[simp] theorem SD_inv_q (x : functionSemidirect₂ M Q) : x⁻¹.q = x.q⁻¹ := rfl

instance instGroupFunctionSemidirect : Group (functionSemidirect₂ M Q) where
  mul_assoc x y z := by ext r <;> simp [mul_inv_rev, mul_assoc, add_assoc]
  one_mul x := by ext r <;> simp
  mul_one x := by ext r <;> simp
  inv_mul_cancel x := by ext r <;> simp

def functionSemidirectProj : functionSemidirect₂ M Q →* Q := MonoidHom.mk' (fun x => x.q) (fun _ _ => rfl)

@[simp] theorem semidirectProjection_apply (x : functionSemidirect₂ M Q) : functionSemidirectProj x = x.q := rfl

def functionSemidirectOfCrossed {H : Type} [Group H] (π : H →* Q) (c : H → Q → M)
    (hc : ∀ x y r, c (x * y) r = c x r + c y ((π x)⁻¹ * r)) : H →* functionSemidirect₂ M Q :=
  MonoidHom.mk' (fun x => ⟨c x, π x⟩) (fun x y => by ext r <;> simp [hc])

@[simp] theorem functionSemidirectOfCrossed_f {H : Type} [Group H] (π : H →* Q) (c : H → Q → M)
    (hc : ∀ x y r, c (x * y) r = c x r + c y ((π x)⁻¹ * r)) (x : H) (r : Q) :
    (functionSemidirectOfCrossed π c hc x).f r = c x r := rfl

@[simp] theorem mk_q {H : Type} [Group H] (π : H →* Q) (c : H → Q → M)
    (hc : ∀ x y r, c (x * y) r = c x r + c y ((π x)⁻¹ * r)) (x : H) :
    (functionSemidirectOfCrossed π c hc x).q = π x := rfl

def functionSemidirectMap {M' : Type} [AddCommGroup M'] (φ : M →+ M') : functionSemidirect₂ M Q →* functionSemidirect₂ M' Q :=
  MonoidHom.mk' (fun x => ⟨fun r => φ (x.f r), x.q⟩) (fun x y => by ext r <;> simp)

@[simp] theorem functionSemidirectMap_f {M' : Type} [AddCommGroup M'] (φ : M →+ M') (x : functionSemidirect₂ M Q) (r : Q) :
    (functionSemidirectMap φ x).f r = φ (x.f r) := rfl

@[simp] theorem functionSemidirectMap_q {M' : Type} [AddCommGroup M'] (φ : M →+ M') (x : functionSemidirect₂ M Q) :
    (functionSemidirectMap φ x).q = x.q := rfl

def functionSemidirectEquivProd : functionSemidirect₂ M Q ≃ (Q → M) × Q where
  toFun x := (x.f, x.q)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteFunctionSemidirect [Finite M] [Finite Q] : Finite (functionSemidirect₂ M Q) :=
  Finite.of_equiv _ functionSemidirectEquivProd.symm

end

instance instNeZeroPrimePow (p k : ℕ) [Fact p.Prime] : NeZero (p ^ k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem SD_pgroup {Q : Type} [Group Q] (p : ℕ) [Fact p.Prime] (k : ℕ) [Finite Q]
    (hQ : IsPGroup p Q) : IsPGroup p (functionSemidirect₂ (ZMod (p ^ k)) Q) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
  apply IsPGroup.of_card (n := k * p ^ n + n)
  rw [Nat.card_congr functionSemidirectEquivProd, Nat.card_prod, Nat.card_fun, Nat.card_zmod, hn, pow_add, pow_mul]

theorem ind_crossed {Q M : Type} [Group Q] [DecidableEq Q] [AddCommGroupWithOne M]
    (a b r : Q) :
    ((if r = a * b then (1 : M) else 0) - if r = 1 then 1 else 0) =
      ((if r = a then 1 else 0) - if r = 1 then 1 else 0) +
        ((if a⁻¹ * r = b then 1 else 0) - if a⁻¹ * r = 1 then 1 else 0) := by
  have h1 : (a⁻¹ * r = b) ↔ (r = a * b) := inv_mul_eq_iff_eq_mul
  have h2 : (a⁻¹ * r = 1) ↔ (r = a) := by rw [inv_mul_eq_one, eq_comm]
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  abel

theorem sum_ite_sub_ite_generator {Q M : Type} [Group Q] [DecidableEq Q] [AddCommGroupWithOne M] {h : ℕ}
    (c : Fin h → Q) (j : Fin h) (r : Q) :
    ∑ i, ((if i = j then (if r * (c i)⁻¹ = 1 then (1 : M) else 0) else 0) -
        (if i = j then (if r = 1 then 1 else 0) else 0)) =
      (if r = c j then 1 else 0) - (if r = 1 then 1 else 0) := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij])
    (fun hj => absurd (Finset.mem_univ j) hj)]
  rw [if_pos rfl, if_pos rfl, if_congr mul_inv_eq_one rfl rfl]

end
end AbsoluteGrothendieck.CrossedHomProP.FiniteQuotientFoxCalculus
