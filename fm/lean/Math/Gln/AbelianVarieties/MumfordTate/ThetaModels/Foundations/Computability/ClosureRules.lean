import Mathlib.Computability.Partrec
import Gln.AbelianVarieties.MumfordTate.ThetaModels.AbelianVarieties.ThetaHeightBound.Constants

namespace Abc.Computability.Recursive

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_fun_id : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_fun_const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_fun_comp {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fun_fst {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_fun_snd {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_fun_primrec_binary {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_fun_succ : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_fun_range : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_fun_factorial : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_fun_primrec_binary Primrec.nat_mul (computable_fun_succ
      (computable_fun_fst Computable.snd)) (computable_fun_snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_fun_nat_add : Computable fun a => f a + g a :=
  computable_fun_primrec_binary Primrec.nat_add hf hg

@[fun_prop] theorem computable_fun_nat_sub : Computable fun a => f a - g a :=
  computable_fun_primrec_binary Primrec.nat_sub hf hg

@[fun_prop] theorem computable_fun_nat_mul : Computable fun a => f a * g a :=
  computable_fun_primrec_binary Primrec.nat_mul hf hg

@[fun_prop] theorem computable_fun_nat_pow : Computable fun a => f a ^ g a :=
  computable_fun_primrec_binary (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_fun_iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_fun_snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_fun_cons {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_fun_length : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_fun_reverse : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_fun_foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fun_fst Computable.snd))
      (computable_fun_snd Computable.snd)
      (hh.comp ((computable_fun_fst Computable.fst).pair
        ((computable_fun_snd (computable_fun_snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_fun_length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_fun_foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_fun_foldl (computable_fun_reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_fun_snd Computable.snd).pair
      (computable_fun_fst Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_fun_list_map {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_fun_foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_fun_cons (computable_fun_snd Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fun_fst Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_fun_nat_list_sum {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_fun_foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end Abc.Computability.Recursive

section

namespace Abc.Computability.PrimrecRules

open Encodable
variable {α : Type*} [Primcodable α]

theorem encode_int_natCast (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem encode_int_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem primrec_int_natCast : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (encode_int_natCast n).symm)

theorem primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (encode_int_negSucc n).symm)

theorem primrec_int_natCast_sub_natCast {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (primrec_int_natCast.comp (Primrec.nat_sub.comp hf hg))
      (primrec_int_negSucc.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem primrec_intRange : Primrec intRange :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (primrec_int_natCast_sub_natCast Primrec.snd Primrec.fst))

end Abc.Computability.PrimrecRules

namespace Abc.Computability.ComputableRules

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_comp {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_of_primrec₂ {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_range : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_integers_abs_le : Computable fun a => PrimrecRules.intRange (f a) :=
  PrimrecRules.primrec_intRange.to_comp.comp hf

@[fun_prop] theorem computable_factorial : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_of_primrec₂ Primrec.nat_mul (computable_succ (computable_fst Computable.snd))
      (computable_snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_add : Computable fun a => f a + g a :=
  computable_of_primrec₂ Primrec.nat_add hf hg

@[fun_prop] theorem computable_mul : Computable fun a => f a * g a :=
  computable_of_primrec₂ Primrec.nat_mul hf hg

@[fun_prop] theorem computable_pow : Computable fun a => f a ^ g a :=
  computable_of_primrec₂ (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_cons {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_append (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computable_length : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_reverse : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst Computable.snd))
      (computable_snd Computable.snd)
      (hh.comp ((computable_fst Computable.fst).pair
        ((computable_snd (computable_snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_foldl (computable_reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd Computable.snd).pair
      (computable_fst Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_cons (computable_snd Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_flatMap {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computable_foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_append (hh.comp (Computable.fst.pair (computable_fst Computable.snd)))
      (computable_snd Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_list_sum {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end Abc.Computability.ComputableRules

namespace Abc.Computability.PrimrecRules

open WithZero Module

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end Abc.Computability.PrimrecRules

end
