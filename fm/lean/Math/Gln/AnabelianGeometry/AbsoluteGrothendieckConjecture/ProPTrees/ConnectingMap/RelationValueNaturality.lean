import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Defs

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
noncomputable section

section
variable {F : Type} [Group F] {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem fold_fst (β : F → F → A) (L : List (F × A)) :
    (L.foldr (twistedMul₂ β) (1, 0)).1 = (L.map Prod.fst).prod := by
  induction L with
  | nil => rfl
  | cons q L ih => simp [twistedMul₂, ih]

theorem foldr_twistedMul_map_snd (f : A →+ B) (β : F → F → A) (L : List (F × A)) :
    (L.map (fun q => (q.1, f q.2))).foldr (twistedMul₂ (fun x y => f (β x y))) (1, 0) =
      ((L.foldr (twistedMul₂ β) (1, 0)).1, f (L.foldr (twistedMul₂ β) (1, 0)).2) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp [twistedMul₂, map_add]

theorem liftCommutator_map (f : A →+ B) (β : F → F → A) (x y : F) :
    liftCommutator (fun x y => f (β x y)) x y = ((liftCommutator β x y).1, f (liftCommutator β x y).2) := by
  simp [liftCommutator, twistedMul₂, twistedInv, map_add, map_neg]

theorem relatorCentralPart_map (f : A →+ B) (β : F → F → A) {g : ℕ} (a b : Fin g → F) :
    relatorCentralPart (fun x y => f (β x y)) a b = f (relatorCentralPart β a b) := by
  unfold relatorCentralPart
  have e : (List.ofFn fun i => liftCommutator (fun x y => f (β x y)) (a i) (b i)) =
      (List.ofFn fun i => liftCommutator β (a i) (b i)).map (fun q => (q.1, f q.2)) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact liftCommutator_map f β (a i) (b i)
  rw [e, foldr_twistedMul_map_snd]

theorem fold_cob (β : F → F → A) (κ : F → A) (hβ : ∀ x y, β x y = κ x + κ y - κ (x * y))
    (L : List (F × A)) :
    (L.foldr (twistedMul₂ β) (1, 0)).2 + κ (L.foldr (twistedMul₂ β) (1, 0)).1 =
      (L.map (fun q => q.2 + κ q.1)).sum + κ 1 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [add_assoc (q.2 + κ q.1), ← ih]
    simp only [twistedMul₂, hβ]
    abel

theorem liftCommutator_cob (β : F → F → A) (κ : F → A) (hβ : ∀ x y, β x y = κ x + κ y - κ (x * y))
    (h1 : κ 1 = 0) (x y : F) : (liftCommutator β x y).2 + κ (liftCommutator β x y).1 = 0 := by
  simp only [liftCommutator, twistedMul₂, twistedInv, hβ, mul_inv_cancel, h1]
  abel

theorem liftCommutator_fst (β : F → F → A) (x y : F) : (liftCommutator β x y).1 = x * y * x⁻¹ * y⁻¹ := rfl

theorem nu_cob (β : F → F → A) (κ : F → A) (hβ : ∀ x y, β x y = κ x + κ y - κ (x * y))
    (h1 : κ 1 = 0) {g : ℕ} (a b : Fin g → F)
    (hrel : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) : relatorCentralPart β a b = 0 := by
  unfold relatorCentralPart
  have h := fold_cob β κ hβ (List.ofFn fun i => liftCommutator β (a i) (b i))
  have hf := fold_fst β (List.ofFn fun i => liftCommutator β (a i) (b i))
  rw [List.map_ofFn] at hf
  have hf' : (List.ofFn (Prod.fst ∘ fun i => liftCommutator β (a i) (b i))) =
      List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹ := rfl
  rw [hf', hrel] at hf
  rw [hf, h1, add_zero, List.map_ofFn] at h
  have hz : (List.ofFn ((fun q : F × A => q.2 + κ q.1) ∘ fun i => liftCommutator β (a i) (b i))) =
      List.ofFn fun _ : Fin g => (0 : A) := by
    congr 1; funext i; exact liftCommutator_cob β κ hβ h1 (a i) (b i)
  rw [hz] at h
  simpa using h
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
