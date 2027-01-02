namespace HC3

def bx : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

local infixl:65 " ⊞ " => bx

abbrev T2 := Bool → Bool → Bool
abbrev T3 := Bool → Bool → Bool → Bool

def Coherent (a : T3) : Prop :=
  ∀ w x y z : Bool,
    a (w ⊞ x) y z ⊞ a w x (y ⊞ z) =
      a x y z ⊞ (a w (x ⊞ y) z ⊞ a w x y)

def Triangle (a : T3) : Prop :=
  ∀ x z : Bool, a x false z = false

def form (b c t : Bool) : T3
  | false, false, false => false
  | false, false, true => b
  | false, true, false => false
  | false, true, true => b
  | true, false, false => c
  | true, false, true => b ⊞ c
  | true, true, false => c
  | true, true, true => t

private theorem row0 (p : Bool)
    (h : p ⊞ p = p ⊞ (p ⊞ p)) : p = false := by
  cases p <;> simp_all [bx]

private theorem row2 (p q : Bool)
    (h : p ⊞ q = p ⊞ (p ⊞ q)) : p = false := by
  cases p <;> cases q <;> simp_all [bx]

private theorem row3 (p q : Bool)
    (h : p ⊞ false = p ⊞ (p ⊞ q)) : p = q := by
  cases p <;> cases q <;> simp_all [bx]

private theorem row6 (p q : Bool)
    (h : false ⊞ p = q ⊞ (p ⊞ p)) : p = q := by
  cases p <;> cases q <;> simp_all [bx]

private theorem row5 (p q r : Bool)
    (h : p ⊞ p = q ⊞ (p ⊞ r)) : p = q ⊞ r := by
  cases p <;> cases q <;> cases r <;> simp_all [bx]

theorem coherent_form (b c t : Bool) : Coherent (form b c t) := by
  intro w x y z
  cases b <;> cases c <;> cases t <;>
    cases w <;> cases x <;> cases y <;> cases z <;> rfl

theorem coherent_iff_form (a : T3) :
    Coherent a ↔ ∃ b c t : Bool, a = form b c t := by
  constructor
  · intro h
    have h0 := row0 (a false false false) (h false false false false)
    have h2 := row2 (a false true false) (a false false true)
      (h false false true false)
    have h3 := row3 (a false true true) (a false false true) (by
      have H := h false false true true
      change a false true true ⊞ a false false false =
        a false true true ⊞ (a false true true ⊞ a false false true) at H
      rw [h0] at H
      exact H)
    have h6 := row6 (a true true false) (a true false false) (by
      have H := h true true false false
      change a false false false ⊞ a true true false =
        a true false false ⊞ (a true true false ⊞ a true true false) at H
      rw [h0] at H
      exact H)
    have h5 := row5 (a true false true) (a false false true)
      (a true false false) (h true false false true)
    refine ⟨a false false true, a true false false, a true true true, ?_⟩
    funext x y z
    cases x <;> cases y <;> cases z <;>
      first | exact h0 | exact h2 | exact h3 | exact h6 | exact h5 | rfl
  · intro h
    rcases h with ⟨b, c, t, ha⟩
    rw [ha]
    exact coherent_form b c t

theorem form_injective {b c t b' c' t' : Bool}
    (h : form b c t = form b' c' t') : b = b' ∧ c = c' ∧ t = t' :=
  ⟨congrArg (fun a : T3 => a false false true) h,
   congrArg (fun a : T3 => a true false false) h,
   congrArg (fun a : T3 => a true true true) h⟩

def triangleForm (d e f t : Bool) : T3
  | false, false, false => false
  | false, false, true => false
  | false, true, false => d
  | false, true, true => e
  | true, false, false => false
  | true, false, true => false
  | true, true, false => f
  | true, true, true => t

theorem triangle_iff_form (a : T3) :
    Triangle a ↔ ∃ d e f t : Bool, a = triangleForm d e f t := by
  constructor
  · intro h
    refine ⟨a false true false, a false true true, a true true false,
      a true true true, ?_⟩
    funext x y z
    cases x <;> cases y <;> cases z <;>
      first
      | rfl
      | exact h false false
      | exact h false true
      | exact h true false
      | exact h true true
  · intro h
    rcases h with ⟨d, e, f, t, ha⟩
    rw [ha]
    intro x z
    cases x <;> cases z <;> rfl

theorem triangleForm_injective {d e f t d' e' f' t' : Bool}
    (h : triangleForm d e f t = triangleForm d' e' f' t') :
    d = d' ∧ e = e' ∧ f = f' ∧ t = t' :=
  ⟨congrArg (fun a : T3 => a false true false) h,
   congrArg (fun a : T3 => a false true true) h,
   congrArg (fun a : T3 => a true true false) h,
   congrArg (fun a : T3 => a true true true) h⟩

theorem normalized_coherent_iff_form (a : T3) :
    Coherent a ∧ Triangle a ↔ ∃ t : Bool, a = form false false t := by
  constructor
  · intro h
    rcases (coherent_iff_form a).mp h.1 with ⟨b, c, t, ha⟩
    have ht : Triangle (form b c t) := ha ▸ h.2
    have hb : b = false := ht false true
    have hc : c = false := ht true false
    exact ⟨t, ha.trans (congrArg₂ (fun u v => form u v t) hb hc)⟩
  · intro h
    rcases h with ⟨t, ha⟩
    rw [ha]
    refine ⟨coherent_form false false t, ?_⟩
    intro x z
    cases x <;> cases z <;> rfl

def cob (g : T2) : T3 := fun x y z =>
  g y z ⊞ (g (x ⊞ y) z ⊞ (g x (y ⊞ z) ⊞ g x y))

theorem cob_eq_form (g : T2) :
    cob g = form (g false false ⊞ g false true)
      (g false false ⊞ g true false)
      ((g false false ⊞ g false true) ⊞ (g false false ⊞ g true false)) := by
  funext x y z
  cases x <;> cases y <;> cases z <;>
    cases hp : g false false <;> cases hq : g false true <;>
    cases hr : g true false <;> cases hs : g true true <;>
    simp [cob, form, bx, hp, hq, hr, hs]

def chosen (b c : Bool) : T2
  | false, false => false
  | false, true => b
  | true, false => c
  | true, true => false

def IsCoboundary (a : T3) : Prop := ∃ g : T2, a = cob g

theorem coboundary_iff_form (a : T3) :
    IsCoboundary a ↔ ∃ b c : Bool, a = form b c (b ⊞ c) := by
  constructor
  · intro h
    rcases h with ⟨g, ha⟩
    exact ⟨g false false ⊞ g false true, g false false ⊞ g true false,
      ha.trans (cob_eq_form g)⟩
  · intro h
    rcases h with ⟨b, c, ha⟩
    exact ⟨chosen b c, ha.trans (cob_eq_form (chosen b c)).symm⟩

def readout (a : T3) : Bool := a true true true ⊞ a true false true

theorem form_readout (b c t : Bool) :
    readout (form b c t) = t ⊞ (b ⊞ c) := rfl

def rebracket (a : T3) (g : T2) : T3 :=
  fun x y z => a x y z ⊞ cob g x y z

private theorem cancel_readout (p q s : Bool) :
    (p ⊞ s) ⊞ (q ⊞ s) = p ⊞ q := by
  cases p <;> cases q <;> cases s <;> rfl

theorem readout_rebracket_eq (a : T3) (g : T2) :
    readout (rebracket a g) = readout a := by
  change (a true true true ⊞ cob g true true true) ⊞
      (a true false true ⊞ cob g true false true) =
    a true true true ⊞ a true false true
  rw [cob_eq_form g]
  exact cancel_readout _ _ _

def strict : T3 := fun _ _ _ => false
def xyz : T3 := form false false true
def Strictifiable (a : T3) : Prop := ∃ g : T2, rebracket a g = strict

private theorem xor_zero_iff_eq (p q : Bool) : p ⊞ q = false ↔ p = q := by
  cases p <;> cases q <;> simp [bx]

theorem strictifiable_iff_coboundary (a : T3) :
    Strictifiable a ↔ IsCoboundary a := by
  constructor
  · intro h
    rcases h with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    funext x y z
    exact (xor_zero_iff_eq _ _).mp
      (congrArg (fun f : T3 => f x y z) hg)
  · intro h
    rcases h with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    funext x y z
    exact (xor_zero_iff_eq _ _).mpr
      (congrArg (fun f : T3 => f x y z) hg)

theorem xyz_coherent_and_triangle : Coherent xyz ∧ Triangle xyz :=
  (normalized_coherent_iff_form xyz).mpr ⟨true, rfl⟩

theorem strictifiable_readout (a : T3) (h : Strictifiable a) :
    readout a = false := by
  rcases h with ⟨g, hg⟩
  have hr := readout_rebracket_eq a g
  rw [hg] at hr
  exact hr.symm

theorem xyz_not_strictifiable : ¬ Strictifiable xyz := by
  intro h
  have hf : true = false := strictifiable_readout xyz h
  cases hf

theorem strictification_must_change_readout (a : T3)
    (h : Strictifiable a) : readout a ≠ readout xyz := by
  intro he
  rw [strictifiable_readout a h] at he
  have hf : false = true := he
  cases hf

end HC3

#check HC3.coherent_form
#print axioms HC3.coherent_form
#check HC3.coherent_iff_form
#print axioms HC3.coherent_iff_form
#check HC3.form_injective
#print axioms HC3.form_injective
#check HC3.triangle_iff_form
#print axioms HC3.triangle_iff_form
#check HC3.triangleForm_injective
#print axioms HC3.triangleForm_injective
#check HC3.normalized_coherent_iff_form
#print axioms HC3.normalized_coherent_iff_form
#check HC3.cob_eq_form
#print axioms HC3.cob_eq_form
#check HC3.coboundary_iff_form
#print axioms HC3.coboundary_iff_form
#check HC3.form_readout
#print axioms HC3.form_readout
#check HC3.readout_rebracket_eq
#print axioms HC3.readout_rebracket_eq
#check HC3.strictifiable_iff_coboundary
#print axioms HC3.strictifiable_iff_coboundary
#check HC3.xyz_coherent_and_triangle
#print axioms HC3.xyz_coherent_and_triangle
#check HC3.strictifiable_readout
#print axioms HC3.strictifiable_readout
#check HC3.xyz_not_strictifiable
#print axioms HC3.xyz_not_strictifiable
#check HC3.strictification_must_change_readout
#print axioms HC3.strictification_must_change_readout
