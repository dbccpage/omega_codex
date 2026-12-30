import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.RelationValueNaturality

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
noncomputable section

section
variable {Q : Type} [Group Q] {A : Type} [AddCommGroup A]

def CocycleExtension₂ (_β : Q → Q → A) : Type := Q × A

instance instMulCocycleExtension (β : Q → Q → A) : Mul (CocycleExtension₂ β) := ⟨fun x y => twistedMul₂ β x y⟩
instance instOneCocycleExtension (β : Q → Q → A) : One (CocycleExtension₂ β) := ⟨((1 : Q), (0 : A))⟩
instance instInvCocycleExtension (β : Q → Q → A) : Inv (CocycleExtension₂ β) := ⟨fun x => twistedInv β x⟩

theorem cocycleExtension_ext (β : Q → Q → A) (x y : CocycleExtension₂ β) (h1 : Prod.fst (β := A) x = Prod.fst (β := A) y)
    (h2 : Prod.snd (α := Q) x = Prod.snd (α := Q) y) : x = y := Prod.ext h1 h2

@[instance_reducible]
def cocycleExtensionGroup₂ (β : Q → Q → A) (h1 : ∀ x, β 1 x = 0) (h2 : ∀ x, β x 1 = 0)
    (hc : ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)) : Group (CocycleExtension₂ β) :=
  Group.ofLeftAxioms
    (fun a b c => by
      apply cocycleExtension_ext
      · show a.1 * b.1 * c.1 = a.1 * (b.1 * c.1); rw [mul_assoc]
      · show a.2 + b.2 + β a.1 b.1 + c.2 + β (a.1 * b.1) c.1 =
          a.2 + (b.2 + c.2 + β b.1 c.1) + β a.1 (b.1 * c.1)
        have := hc a.1 b.1 c.1
        rw [add_assoc (a.2 + b.2 + β a.1 b.1), add_comm c.2, ← add_assoc, add_assoc (a.2 + b.2),
          this]
        abel)
    (fun a => by
      apply cocycleExtension_ext
      · show 1 * a.1 = a.1; rw [one_mul]
      · show 0 + a.2 + β 1 a.1 = a.2; rw [h1]; abel)
    (fun a => by
      apply cocycleExtension_ext
      · show a.1⁻¹ * a.1 = 1; rw [inv_mul_cancel]
      · show -a.2 - β a.1 a.1⁻¹ + a.2 + β a.1⁻¹ a.1 = 0
        have := hc a.1 a.1⁻¹ a.1
        rw [mul_inv_cancel, inv_mul_cancel, h1, h2, add_zero, add_zero] at this
        rw [this]; abel)
end

section
variable {F Q : Type} [Group F] [Group Q] {A : Type} [AddCommGroup A]

theorem foldr_twistedMul_map_fst (π : F →* Q) (β : F → F → A) (β' : Q → Q → A)
    (hβ : ∀ x y, β x y = β' (π x) (π y)) (L : List (F × A)) :
    (L.map (fun q => (π q.1, q.2))).foldr (twistedMul₂ β') (1, 0) =
      (π (L.foldr (twistedMul₂ β) (1, 0)).1, (L.foldr (twistedMul₂ β) (1, 0)).2) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp [twistedMul₂, hβ, map_mul]

theorem nu_hom (π : F →* Q) (β : F → F → A) (β' : Q → Q → A)
    (hβ : ∀ x y, β x y = β' (π x) (π y)) {g : ℕ} (a b : Fin g → F) :
    relatorCentralPart β' (fun i => π (a i)) (fun i => π (b i)) = relatorCentralPart β a b := by
  unfold relatorCentralPart
  have e : (List.ofFn fun i => liftCommutator β' (π (a i)) (π (b i))) =
      (List.ofFn fun i => liftCommutator β (a i) (b i)).map (fun q => (π q.1, q.2)) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp [liftCommutator, twistedMul₂, twistedInv, hβ, map_mul, map_inv]
  rw [e, foldr_twistedMul_map_fst π β β' hβ]

def cocycleExtensionFst {β : Q → Q → A} (x : CocycleExtension₂ β) : Q := Prod.fst (β := A) x
def cocycleExtensionSnd {β : Q → Q → A} (x : CocycleExtension₂ β) : A := Prod.snd (α := Q) x

def cocycleExtensionLift (β : Q → Q → A) (x : Q) : CocycleExtension₂ β := (x, 0)

theorem prod_commutators_cocycleExtensionLift (β : Q → Q → A) (h1 : ∀ x, β 1 x = 0) (h2 : ∀ x, β x 1 = 0)
    (hc : ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)) {g : ℕ} (a b : Fin g → Q) :
    letI := cocycleExtensionGroup₂ β h1 h2 hc
    (List.ofFn fun i => cocycleExtensionLift β (a i) * cocycleExtensionLift β (b i) * (cocycleExtensionLift β (a i))⁻¹ *
      (cocycleExtensionLift β (b i))⁻¹).prod =
      (show CocycleExtension₂ β from ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod, relatorCentralPart β a b)) := by
  let _ := cocycleExtensionGroup₂ β h1 h2 hc
  rw [List.prod_eq_foldr]
  unfold relatorCentralPart
  have hf := fold_fst β (List.ofFn fun i => liftCommutator β (a i) (b i))
  rw [List.map_ofFn] at hf
  have hf' : (List.ofFn (Prod.fst ∘ fun i => liftCommutator β (a i) (b i))) =
      List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹ := rfl
  rw [hf'] at hf
  rw [← hf]
  rfl
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
