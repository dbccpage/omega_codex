import Init.Data.List.Sublist

/-!
# Growth of the repair cost under restriction and subdivision

This module reuses the weighted ℓ¹ residual `Σ_e w e * |δ e - (d0 f) e|`
over a finite edge list.

Infima are not constructed. Each theorem takes the halves of the infimum
characterization that it uses as named hypotheses. This file declares no
synthetic axioms and uses zero Classical.choice.
-/

namespace WitnessedDifference.ComplexGrowth

set_option linter.unusedSimpArgs false

/-- Absolute value on `Int`. -/
def qabs (x : Int) : Int := if x < 0 then -x else x

def sumOver {E : Type} (es : List E) (g : E → Int) : Int :=
  match es with
  | [] => 0
  | e :: rest => g e + sumOver rest g

@[simp] theorem sumOver_nil {E : Type} (g : E → Int) : sumOver [] g = 0 := rfl
@[simp] theorem sumOver_cons {E : Type} (e : E) (es : List E) (g : E → Int) :
    sumOver (e :: es) g = g e + sumOver es g := rfl

/-! ## Finite sums and absolute values -/

theorem sumOver_append {E : Type} (es extra : List E) (g : E → Int) :
    sumOver (es ++ extra) g = sumOver es g + sumOver extra g := by
  induction es with
  | nil => simp only [List.nil_append, sumOver_nil, Int.zero_add]
  | cons e es ih =>
    simp only [List.cons_append, sumOver_cons, ih]
    omega

theorem sumOver_nonneg {E : Type} (es : List E) (g : E → Int)
    (hnonneg : ∀ e ∈ es, 0 ≤ g e) :
    0 ≤ sumOver es g := by
  induction es with
  | nil => exact Int.le_refl 0
  | cons e es ih =>
    simp only [sumOver_cons]
    have hhead := hnonneg e (List.mem_cons_self ..)
    have htail := ih (fun x hx => hnonneg x (List.mem_cons_of_mem _ hx))
    omega

/-- A sum over a sublist is at most the sum over the full list when the
summand is nonnegative on the full list. -/
theorem sumOver_le_of_sublist {E : Type} {es es' : List E}
    (hsub : List.Sublist es es') (g : E → Int)
    (hnonneg : ∀ e ∈ es', 0 ≤ g e) :
    sumOver es g ≤ sumOver es' g := by
  induction hsub with
  | slnil => exact Int.le_refl 0
  | cons a _ ih =>
    simp only [sumOver_cons]
    have hhead := hnonneg a (List.mem_cons_self ..)
    have htail := ih (fun x hx => hnonneg x (List.mem_cons_of_mem _ hx))
    omega
  | cons_cons a _ ih =>
    simp only [sumOver_cons]
    have htail := ih (fun x hx => hnonneg x (List.mem_cons_of_mem _ hx))
    omega

theorem qabs_nonneg (x : Int) : 0 ≤ qabs x := by
  unfold qabs
  if h : x < 0 then
    rw [if_pos h]; omega
  else
    rw [if_neg h]; omega

theorem qabs_add_le (x y : Int) : qabs (x + y) ≤ qabs x + qabs y := by
  unfold qabs
  if hx : x < 0 then
    rw [if_pos hx]
    if hy : y < 0 then
      rw [if_pos hy]
      have hxy : x + y < 0 := by omega
      rw [if_pos hxy]; omega
    else
      rw [if_neg hy]
      if hxy : x + y < 0 then
        rw [if_pos hxy]; omega
      else
        rw [if_neg hxy]; omega
  else
    rw [if_neg hx]
    if hy : y < 0 then
      rw [if_pos hy]
      if hxy : x + y < 0 then
        rw [if_pos hxy]; omega
      else
        rw [if_neg hxy]; omega
    else
      rw [if_neg hy]
      have hxy : ¬ (x + y < 0) := by omega
      rw [if_neg hxy]; omega

theorem weight_mul_qabs_nonneg (w x : Int) (hw : 0 ≤ w) : 0 ≤ w * qabs x :=
  Int.mul_nonneg hw (qabs_nonneg x)

/-! ## Restriction -/

theorem restriction_mass_le {C0 E : Type}
    (es extra : List E) (w δ : E → Int) (d0 : C0 → E → Int)
    (hw : ∀ e ∈ extra, 0 ≤ w e) (f : C0) :
    sumOver es (fun e => w e * qabs (δ e - d0 f e)) ≤
      sumOver (es ++ extra) (fun e => w e * qabs (δ e - d0 f e)) := by
  rw [sumOver_append]
  have hextra := sumOver_nonneg extra (fun e => w e * qabs (δ e - d0 f e))
    (fun e he => weight_mul_qabs_nonneg (w e) (δ e - d0 f e) (hw e he))
  omega

theorem restriction_mass_le_sublist {C0 E : Type} {es es' : List E}
    (hsub : List.Sublist es es') (w δ : E → Int) (d0 : C0 → E → Int)
    (hw : ∀ e ∈ es', 0 ≤ w e) (f : C0) :
    sumOver es (fun e => w e * qabs (δ e - d0 f e)) ≤
      sumOver es' (fun e => w e * qabs (δ e - d0 f e)) :=
  sumOver_le_of_sublist hsub (fun e => w e * qabs (δ e - d0 f e))
    (fun e he => weight_mul_qabs_nonneg (w e) (δ e - d0 f e) (hw e he))

theorem phi_le_of_restriction {As Al : Type}
    (Js : As → Int) (Jl : Al → Int) (ρ : Al → As) (Φs Φl : Int)
    (lower_small : ∀ α, Φs ≤ Js α)
    (restricts : ∀ β, Js (ρ β) ≤ Jl β)
    (glb_large : ∀ b : Int, (∀ β, b ≤ Jl β) → b ≤ Φl) :
    (∀ β, Φs ≤ Jl β) ∧ Φs ≤ Φl := by
  have hlower : ∀ β, Φs ≤ Jl β := fun β =>
    Int.le_trans (lower_small (ρ β)) (restricts β)
  exact ⟨hlower, glb_large Φs hlower⟩

theorem restriction_phi_le {C0 E : Type}
    (es extra : List E) (w δ : E → Int) (d0 : C0 → E → Int)
    (hw : ∀ e ∈ extra, 0 ≤ w e) (Φs Φl : Int)
    (lower_small : ∀ f, Φs ≤ sumOver es (fun e => w e * qabs (δ e - d0 f e)))
    (glb_large : ∀ b : Int,
      (∀ f, b ≤ sumOver (es ++ extra) (fun e => w e * qabs (δ e - d0 f e))) →
        b ≤ Φl) :
    (∀ f, Φs ≤ sumOver (es ++ extra) (fun e => w e * qabs (δ e - d0 f e)))
      ∧ Φs ≤ Φl :=
  phi_le_of_restriction
    (fun f => sumOver es (fun e => w e * qabs (δ e - d0 f e)))
    (fun f => sumOver (es ++ extra) (fun e => w e * qabs (δ e - d0 f e)))
    id Φs Φl lower_small (restriction_mass_le es extra w δ d0 hw) glb_large

/-! ## Subdivision -/

theorem subdivision_residual_eq (w x1 x2 fu fv : Int) (hw : 0 ≤ w) :
    (∀ fm : Int, w * qabs (x1 + x2 - (fv - fu)) ≤
        w * qabs (x1 - (fm - fu)) + w * qabs (x2 - (fv - fm)))
      ∧ w * qabs (x1 - ((fu + x1) - fu)) + w * qabs (x2 - (fv - (fu + x1))) =
        w * qabs (x1 + x2 - (fv - fu)) := by
  constructor
  · intro fm
    have hsplit : x1 + x2 - (fv - fu) = (x1 - (fm - fu)) + (x2 - (fv - fm)) := by omega
    rw [hsplit, ← Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left
      (qabs_add_le (x1 - (fm - fu)) (x2 - (fv - fm))) hw
  · have hzero : x1 - ((fu + x1) - fu) = 0 := by omega
    have hrest : x2 - (fv - (fu + x1)) = x1 + x2 - (fv - fu) := by omega
    have hqzero : qabs 0 = 0 := rfl
    rw [hzero, hrest, hqzero, Int.mul_zero, Int.zero_add]

theorem subdivision_phi_eq {C0 : Type}
    (Jrest pu pv : C0 → Int) (w x1 x2 : Int) (hw : 0 ≤ w) (Φ Φ' : Int)
    (lower : ∀ f, Φ ≤ Jrest f + w * qabs (x1 + x2 - (pv f - pu f)))
    (glb : ∀ b : Int,
      (∀ f, b ≤ Jrest f + w * qabs (x1 + x2 - (pv f - pu f))) → b ≤ Φ)
    (lower' : ∀ f fm, Φ' ≤ Jrest f +
      (w * qabs (x1 - (fm - pu f)) + w * qabs (x2 - (pv f - fm))))
    (glb' : ∀ b : Int,
      (∀ f fm, b ≤ Jrest f +
        (w * qabs (x1 - (fm - pu f)) + w * qabs (x2 - (pv f - fm)))) → b ≤ Φ') :
    Φ = Φ' := by
  have hle : Φ ≤ Φ' := by
    apply glb' Φ
    intro f fm
    have hlocal := (subdivision_residual_eq w x1 x2 (pu f) (pv f) hw).1 fm
    have hphi := lower f
    omega
  have hge : Φ' ≤ Φ := by
    apply glb Φ'
    intro f
    have hattain := (subdivision_residual_eq w x1 x2 (pu f) (pv f) hw).2
    have hphi := lower' f (pu f + x1)
    rw [hattain] at hphi
    exact hphi
  exact Int.le_antisymm hle hge

end WitnessedDifference.ComplexGrowth
