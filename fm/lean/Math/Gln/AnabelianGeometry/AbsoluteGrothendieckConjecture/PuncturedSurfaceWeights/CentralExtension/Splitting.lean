import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Defs

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F]

theorem spl_prod (l l' f : F → ZMod p) (hf : ∀ x y, l x * l' y = f x + f y - f (x * y))
    (hl : ∀ x y, l (x * y) = l x + l y) (L : List F) (hL : ∀ z ∈ L, l z = 0) :
    f L.prod = (L.map f).sum ∧ l L.prod = 0 := by
  have h1 : f 1 = 0 := by
    have e := hf 1 1
    have e2 := hl 1 1
    rw [mul_one] at e e2
    have : l 1 = 0 := by linear_combination -e2
    rw [this, zero_mul] at e
    linear_combination -e
  induction L with
  | nil =>
    have e2 := hl 1 1
    rw [mul_one] at e2
    exact ⟨by simp [h1], by simp; linear_combination -e2⟩
  | cons z L ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    have hz := hL z List.mem_cons_self
    have e := hf z L.prod
    rw [hz, zero_mul] at e
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, List.map_cons, List.sum_cons, ← ih1]
      linear_combination e
    · rw [List.prod_cons, hl, hz, ih2, add_zero]

theorem spl_comm (l l' f : F → ZMod p) (hf : ∀ x y, l x * l' y = f x + f y - f (x * y))
    (hl : ∀ x y, l (x * y) = l x + l y) (hl' : ∀ x y, l' (x * y) = l' x + l' y) (a b : F) :
    f (a * b * a⁻¹ * b⁻¹) = - (l a * l' b - l b * l' a) := by
  have l1 : l 1 = 0 := by have e := hl 1 1; rw [mul_one] at e; linear_combination -e
  have l1' : l' 1 = 0 := by have e := hl' 1 1; rw [mul_one] at e; linear_combination -e
  have li : ∀ x, l x⁻¹ = - l x := fun x => by
    have e := hl x x⁻¹; rw [mul_inv_cancel, l1] at e; linear_combination -e
  have li' : ∀ x, l' x⁻¹ = - l' x := fun x => by
    have e := hl' x x⁻¹; rw [mul_inv_cancel, l1'] at e; linear_combination -e
  have k1 := hf a b
  have k2 := hf (a * b) a⁻¹
  have k3 := hf (a * b * a⁻¹) b⁻¹
  have k4 := hf a a⁻¹
  have k5 := hf b b⁻¹
  have k6 := hf 1 1
  rw [hl, li'] at k2
  rw [hl, hl, li, li'] at k3
  rw [li', mul_inv_cancel] at k4
  rw [li', mul_inv_cancel] at k5
  rw [l1, mul_one] at k6
  linear_combination k3 + k2 + k1 - k4 - k5 - 2 * k6

theorem centralRetractionKillsForm_holds : centralRetractionKillsForm p := by
  intro F _ _ g a b hS l l' ch hch hc1
  have hl := contHomZMod_map_mul p l
  have hl' := contHomZMod_map_mul p l'
  have hf : ∀ x y, (l : F → ZMod p) x * (l' : F → ZMod p) y =
      ch (cupExtensionMk l l' x 0) + ch (cupExtensionMk l l' y 0) - ch (cupExtensionMk l l' (x * y) 0) := by
    intro x y
    have e : cupExtensionMk l l' x 0 * cupExtensionMk l l' y 0 =
        cupExtensionMk l l' (x * y) 0 * cupExtensionMk l l' 1 ((l : F → ZMod p) x * (l' : F → ZMod p) y) := by
      rw [cupExtension_ext_iff]
      refine ⟨by simp, ?_⟩
      simp [contHomZMod_map_one]
    have e2 := congrArg ch e
    rw [hch, hch, hc1] at e2
    linear_combination -e2
  set f : F → ZMod p := fun x => ch (cupExtensionMk l l' x 0) with hfdef
  have hrel := congrArg (fun z : (⊤ : Subgroup F) => (z : F)) hS.2.1
  simp only [Subgroup.coe_one] at hrel
  rw [show ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod : (⊤ : Subgroup F)) =
      ((⊤ : Subgroup F).subtype (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod) from rfl,
    map_list_prod, List.map_ofFn] at hrel
  have hcm : ∀ i, (l : F → ZMod p) (((⊤ : Subgroup F).subtype ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) i) = 0 := by
    intro i
    simp only [Function.comp_apply, Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, hl,
      contHomZMod_map_inv]
    ring
  obtain ⟨hp1, -⟩ := spl_prod p l l' f hf hl _ (fun z hz => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact hcm i)
  rw [hrel, List.map_ofFn, List.sum_ofFn] at hp1
  have hf1 : f 1 = 0 := by
    have e := hf 1 1
    rw [mul_one, contHomZMod_map_one, zero_mul] at e
    linear_combination -e
  rw [hf1] at hp1
  have hterm : ∀ i, (f ∘ ((⊤ : Subgroup F).subtype ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹)) i =
      - ((l : F → ZMod p) (a i) * (l' : F → ZMod p) (b i) - (l : F → ZMod p) (b i) * (l' : F → ZMod p) (a i)) := by
    intro i
    simp only [Function.comp_apply, Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    exact spl_comm p _ _ f hf hl hl' _ _
  simp only [hterm, Finset.sum_neg_distrib] at hp1
  unfold intersectionFormModP
  linear_combination hp1
end
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
