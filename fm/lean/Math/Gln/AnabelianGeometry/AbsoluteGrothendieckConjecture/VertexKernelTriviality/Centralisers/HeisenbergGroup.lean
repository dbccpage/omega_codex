import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
noncomputable section

@[ext] structure heisenbergGroupZMod (l : ℕ) where
  x : ZMod l
  y : ZMod l
  z : ZMod l

variable {l : ℕ}

instance instMulHeisenbergGroupZMod : Mul (heisenbergGroupZMod l) := ⟨fun a b : heisenbergGroupZMod l => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance instOneHeisenbergGroupZMod : One (heisenbergGroupZMod l) := ⟨⟨0, 0, 0⟩⟩
instance instInvHeisenbergGroupZMod : Inv (heisenbergGroupZMod l) := ⟨fun a : heisenbergGroupZMod l => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

theorem heisenbergGroupZMod_mul_def (a b : heisenbergGroupZMod l) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl
theorem heisenbergGroupZMod_one_def : (1 : heisenbergGroupZMod l) = ⟨0, 0, 0⟩ := rfl
theorem heisenbergGroupZMod_inv_def (a : heisenbergGroupZMod l) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

instance instGroupHeisenbergGroupZMod : Group (heisenbergGroupZMod l) := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp only [heisenbergGroupZMod_mul_def] <;> ring)
  (fun a => by ext <;> simp only [heisenbergGroupZMod_mul_def, heisenbergGroupZMod_one_def] <;> ring)
  (fun a => by ext <;> simp only [heisenbergGroupZMod_mul_def, heisenbergGroupZMod_one_def, heisenbergGroupZMod_inv_def] <;> ring)

def heisenbergCoordEquiv : heisenbergGroupZMod l ≃ ZMod l × ZMod l × ZMod l :=
  ⟨fun a => (a.x, a.y, a.z), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩

def heisenbergAbelianization : heisenbergGroupZMod l →* Multiplicative (ZMod l) × Multiplicative (ZMod l) where
  toFun := fun a => (Multiplicative.ofAdd a.x, Multiplicative.ofAdd a.y)
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem heisenberg_proj_surjective : Function.Surjective (heisenbergAbelianization (l := l)) :=
  fun t => ⟨⟨Multiplicative.toAdd t.1, Multiplicative.toAdd t.2, 0⟩, rfl⟩

variable [Fact l.Prime]

instance instFiniteHeisenbergGroupZMod : Finite (heisenbergGroupZMod l) := Finite.of_equiv _ heisenbergCoordEquiv.symm

theorem heisenberg_isPGroup : IsPGroup l (heisenbergGroupZMod l) := by
  refine IsPGroup.of_card (n := 3) ?_
  rw [Nat.card_congr heisenbergCoordEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem heisenberg_mul_ne_mul_of_proj_eq_basis (a b : heisenbergGroupZMod l) (ha : heisenbergAbelianization a = (Multiplicative.ofAdd 1, 1)) (hb : heisenbergAbelianization b = (1, Multiplicative.ofAdd 1)) :
    a * b ≠ b * a := by
  intro h
  have h1 : a.x = 1 := congrArg Prod.fst ha
  have h2 : b.x = 0 := congrArg Prod.fst hb
  have h3 : b.y = 1 := congrArg Prod.snd hb
  have h4 : a.z + b.z + a.x * b.y = b.z + a.z + b.x * a.y := congrArg heisenbergGroupZMod.z h
  rw [h1, h2, h3] at h4
  exact one_ne_zero (by linear_combination h4 : (1 : ZMod l) = 0)

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
