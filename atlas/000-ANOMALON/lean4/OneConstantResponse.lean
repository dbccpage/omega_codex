/-!
# OneConstantResponse — 000-ANOMALON

Distilled from the uploaded QM/GR + One-Constant package (2027-01-01).
Core Lean only (no Mathlib, no imports). AuthorityEffect: None.

## Claims mechanized here (evidence class per claim)

1. Report factorization — PROVED (this file, kernel-checked):
   an observable `f` factors through a report `p` (there is `g` with
   `f = g ∘ p`) if and only if `f` is constant on the fibres of `p`.
   The reverse direction uses `Classical.choice` (a standard axiom,
   see the `#print axioms` audit at the end) and a default value.
2. Hidden-signal invisibility — PROVED (this file): if a repair `r`
   is invisible to the report (`p (r x) = p x` for all `x`), then every
   observable factoring through `p` is unchanged by `r`. A signal that
   lives only in the repair image and moves nothing the report sees is
   invisible to every report-based observable.
3. Response-kernel non-inclusion, witness form — PROVED (this file):
   `ker p ⊄ ≡_D` if and only if there is an explicit witness pair
   `x, y` with `p x = p y` and `¬ (x ≡_D y)`. Non-inclusion is a
   witnessed finite fact, not a schematic one.

## Does NOT establish

- Nothing here derives GR, QM, or a physical dynamics: these are
  factorization / kernel facts about arbitrary functions and relations.
- REFUTED in the source package and excluded here: `C_rel` deriving
  GR or QM; parameter limits (G → 0, ħ → 0) as presentation maps;
  dynamical halting. They are named as fences, never as theorems.
-/

namespace AnomalonOneConstant

/-- An observable factors through a report iff it is constant on the
report's fibres. The `default` value is used only off the report's range. -/
theorem factors_through_iff_fibre_constant {α β γ : Type} (p : α → β) (f : α → γ)
    (default : γ) :
    (∃ g : β → γ, ∀ x, f x = g (p x)) ↔ (∀ x y, p x = p y → f x = f y) := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    rw [hg x, hg y, hxy]
  · intro h
    classical
    refine ⟨fun r => if h : ∃ x, p x = r then f (Classical.choose h) else default, ?_⟩
    intro x
    show f x = (if h : ∃ y, p y = p x then f (Classical.choose h) else default)
    rw [dif_pos ⟨x, rfl⟩]
    exact h _ _ (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, p y = p x)).symm

/-- If the repair is invisible to the report, it is invisible to every
observable that factors through the report. -/
theorem repair_invisible_to_factored {α β γ : Type} (p : α → β) (r : α → α)
    (g : β → γ) (hr : ∀ x, p (r x) = p x) (x : α) :
    g (p (r x)) = g (p x) := by
  rw [hr x]

/-- Corollary in observable form: for `f = g ∘ p`, repair changes nothing. -/
theorem repair_invisible_observable {α β γ : Type} (p : α → β) (r : α → α)
    (g : β → γ) (hr : ∀ x, p (r x) = p x) (x : α) :
    (fun a => g (p a)) (r x) = (fun a => g (p a)) x :=
  repair_invisible_to_factored p r g hr x

/-- Response-kernel non-inclusion has a witness pair, and a witness pair
gives non-inclusion. `D` is any binary relation (the demand congruence). -/
theorem kernel_not_subset_iff_witness {α β : Type} (p : α → β) (D : α → α → Prop) :
    (¬ ∀ x y, p x = p y → D x y) ↔ (∃ x y, p x = p y ∧ ¬ D x y) := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hcon => h (fun x y hxy =>
      Classical.byContradiction (fun hD => hcon ⟨x, y, hxy, hD⟩)))
  · rintro ⟨x, y, hxy, hD⟩ h
    exact hD (h x y hxy)

end AnomalonOneConstant

#print axioms AnomalonOneConstant.factors_through_iff_fibre_constant
#print axioms AnomalonOneConstant.repair_invisible_to_factored
#print axioms AnomalonOneConstant.kernel_not_subset_iff_witness
