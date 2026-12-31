import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.ExponentialGroup.BoundedHolomorphic

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.ExponentialGroup
open NormedSpace
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

theorem boundedHolomorphic_prod_exp {U : Set ℂ} (l : List (ℂ → E)) (hl : ∀ F ∈ l, IsBoundedHolomorphicOn U F) :
    IsBoundedHolomorphicOn U fun u : ℂ => (l.map fun F : ℂ → E => exp (F u)).prod := by
  induction l with
  | nil => exact boundedHolomorphic_congr (boundedHolomorphic_const U (1 : E)) fun _ _ => by simp
  | cons F l ih =>
    exact boundedHolomorphic_congr (boundedHolomorphic_mul (boundedHolomorphic_exp (hl F List.mem_cons_self))
      (ih fun G hG => hl G (List.mem_cons_of_mem _ hG))) fun _ _ => by simp

theorem prod_exp_neg_reverse_mul_prod_exp (l : List (ℂ → E)) (u : ℂ) :
    (l.map fun F : ℂ → E => exp (F u)).prod *
      (((l.map fun (F : ℂ → E) (z : ℂ) => -F z).reverse).map fun F : ℂ → E => exp (F u)).prod = 1 ∧
    (((l.map fun (F : ℂ → E) (z : ℂ) => -F z).reverse).map fun F : ℂ → E => exp (F u)).prod *
      (l.map fun F : ℂ → E => exp (F u)).prod = 1 := by
  induction l with
  | nil => simp
  | cons F l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one]
    constructor
    · rw [mul_assoc, ← mul_assoc (List.prod _), ih.1, one_mul, exp_mul_exp_neg_banachAlgebra]
    · rw [mul_assoc, ← mul_assoc (exp _), exp_neg_mul_exp_banachAlgebra, one_mul, ih.2]

theorem boundedHolomorphic_of_expProduct {U : Set ℂ} {T : ℂ → E} (h : GG U T) : IsBoundedHolomorphicOn U T := by
  obtain ⟨l, hl, hT⟩ := h
  exact boundedHolomorphic_congr (boundedHolomorphic_prod_exp l hl) hT

theorem isUnit_of_expProduct {U : Set ℂ} {T : ℂ → E} (h : GG U T) : ∀ u ∈ U, IsUnit (T u) := by
  obtain ⟨l, _, hT⟩ := h
  intro u hu
  rw [hT u hu]
  exact ⟨⟨_, _, (prod_exp_neg_reverse_mul_prod_exp l u).1, (prod_exp_neg_reverse_mul_prod_exp l u).2⟩, rfl⟩

theorem expProduct_inverse {U : Set ℂ} {T : ℂ → E} (h : GG U T) :
    GG U fun u : ℂ => Ring.inverse (T u) := by
  obtain ⟨l, hl, hT⟩ := h
  refine ⟨(l.map fun (F : ℂ → E) (z : ℂ) => -F z).reverse, fun G hG => ?_, fun u hu => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hG)
    exact boundedHolomorphic_neg (hl F hF)
  · show Ring.inverse (T u) = _
    rw [hT u hu]
    exact Ring.inverse_unit ⟨_, _, (prod_exp_neg_reverse_mul_prod_exp l u).1, (prod_exp_neg_reverse_mul_prod_exp l u).2⟩

omit [CompleteSpace E] in
theorem expProduct_mono {U V : Set ℂ} {T : ℂ → E} (h : GG U T) (hV : V ⊆ U) : GG V T := by
  obtain ⟨l, hl, hT⟩ := h
  exact ⟨l, fun F hF => boundedHolomorphic_mono (hl F hF) hV, fun u hu => hT u (hV hu)⟩

omit [CompleteSpace E] in
theorem expProduct_mul {U : Set ℂ} {T T' : ℂ → E} (h : GG U T) (h' : GG U T') :
    GG U fun u : ℂ => T u * T' u := by
  obtain ⟨l, hl, hT⟩ := h
  obtain ⟨l', hl', hT'⟩ := h'
  refine ⟨l ++ l', fun F hF => (List.mem_append.mp hF).elim (hl F) (hl' F), fun u hu => ?_⟩
  show T u * T' u = _
  rw [hT u hu, hT' u hu, List.map_append, List.prod_append]

omit [CompleteSpace E] in
theorem expProduct_exp {U : Set ℂ} {f : ℂ → E} (h : IsBoundedHolomorphicOn U f) : GG U fun u : ℂ => exp (f u) :=
  ⟨[f], fun F hF => by rw [List.mem_singleton.mp hF]; exact h, fun _ _ => by simp⟩

omit [CompleteSpace E] in
theorem expProduct_congr {U : Set ℂ} {T T' : ℂ → E} (h : GG U T) (h' : ∀ u ∈ U, T' u = T u) : GG U T' := by
  obtain ⟨l, hl, hT⟩ := h
  exact ⟨l, hl, fun u hu => (h' u hu).trans (hT u hu)⟩

end

theorem groupProperty_prod_exp : GroupProperty := fun _ _ _ _ _ _ _ h =>
  ⟨boundedHolomorphic_of_expProduct h, isUnit_of_expProduct h, expProduct_inverse h, fun _ hV => expProduct_mono h hV, expProduct_mul h⟩

end AbsoluteGrothendieck.BanachHolomorphicSplitting.ExponentialGroup
