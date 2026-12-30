import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
noncomputable section
open AbsoluteGrothendieck.HolonomyTower

@[ext] structure semidirectPermTriple (A Γ B Ω : Type) where
  a : A
  s : Γ
  t : Equiv.Perm B
  w : Equiv.Perm Ω

section
variable {A Γ B Ω : Type} [AddCommGroup A] [Group Γ] [DistribMulAction Γ A]

instance instMulSemidirectPermTriple : Mul (semidirectPermTriple A Γ B Ω) := ⟨fun g h => ⟨g.a + g.s • h.a, g.s * h.s, g.t * h.t, g.w * h.w⟩⟩
instance instOneSemidirectPermTriple : One (semidirectPermTriple A Γ B Ω) := ⟨⟨0, 1, 1, 1⟩⟩
instance instInvSemidirectPermTriple : Inv (semidirectPermTriple A Γ B Ω) := ⟨fun g => ⟨-(g.s⁻¹ • g.a), g.s⁻¹, g.t⁻¹, g.w⁻¹⟩⟩

@[simp] lemma semidirectPermTriple_mul_a (g h : semidirectPermTriple A Γ B Ω) : (g * h).a = g.a + g.s • h.a := rfl
@[simp] lemma semidirectPermTriple_mul_s (g h : semidirectPermTriple A Γ B Ω) : (g * h).s = g.s * h.s := rfl
@[simp] lemma semidirectPermTriple_mul_t (g h : semidirectPermTriple A Γ B Ω) : (g * h).t = g.t * h.t := rfl
@[simp] lemma semidirectPermTriple_mul_w (g h : semidirectPermTriple A Γ B Ω) : (g * h).w = g.w * h.w := rfl
@[simp] lemma semidirectPermTriple_one_a : (1 : semidirectPermTriple A Γ B Ω).a = 0 := rfl
@[simp] lemma one_s : (1 : semidirectPermTriple A Γ B Ω).s = 1 := rfl
@[simp] lemma semidirectPermTriple_one_t : (1 : semidirectPermTriple A Γ B Ω).t = 1 := rfl
@[simp] lemma semidirectPermTriple_one_w : (1 : semidirectPermTriple A Γ B Ω).w = 1 := rfl
@[simp] lemma semidirectPermTriple_inv_a (g : semidirectPermTriple A Γ B Ω) : g⁻¹.a = -(g.s⁻¹ • g.a) := rfl
@[simp] lemma semidirectPermTriple_inv_s (g : semidirectPermTriple A Γ B Ω) : g⁻¹.s = g.s⁻¹ := rfl
@[simp] lemma semidirectPermTriple_inv_t (g : semidirectPermTriple A Γ B Ω) : g⁻¹.t = g.t⁻¹ := rfl
@[simp] lemma semidirectPermTriple_inv_w (g : semidirectPermTriple A Γ B Ω) : g⁻¹.w = g.w⁻¹ := rfl

instance instGroupSemidirectPermTriple : Group (semidirectPermTriple A Γ B Ω) where
  mul_assoc g h k := by
    apply semidirectPermTriple.ext <;> simp [mul_smul, smul_add, add_assoc, mul_assoc]
  one_mul g := by apply semidirectPermTriple.ext <;> simp
  mul_one g := by apply semidirectPermTriple.ext <;> simp
  inv_mul_cancel g := by apply semidirectPermTriple.ext <;> simp

def semidirectPermTripleProj : semidirectPermTriple A Γ B Ω →* Γ where
  toFun g := g.s
  map_one' := rfl
  map_mul' _ _ := rfl

def tripleProjClasses : semidirectPermTriple A Γ B Ω →* Equiv.Perm Ω where
  toFun g := g.w
  map_one' := rfl
  map_mul' _ _ := rfl

def tripleProjPermB : semidirectPermTriple A Γ B Ω →* Equiv.Perm B where
  toFun g := g.t
  map_one' := rfl
  map_mul' _ _ := rfl
end

section
variable {B Ω A : Type} [AddCommGroup B] [AddCommGroup A] {N : AddSubgroup B} {mul : B → ℕ}
  {ed : B → Ω → Prop} {tn : A → Ω → Ω} {ν : Set B → ℕ}

lemma clN_img {τ : B ≃ B} {ω : Ω ≃ Ω} (h2 : ∀ x x', τ x' - τ x ∈ N ↔ x' - x ∈ N)
    (h3 : ∀ x y, ed (τ x) (ω y) ↔ ed x y) {S : Set B} (hS : ClN N ed S) : ClN N ed (τ '' S) := by
  rintro x ⟨z, hz, rfl⟩ x' h
  refine ⟨τ.symm x', ?_, τ.apply_symm_apply x'⟩
  apply hS z hz
  rcases h with h | ⟨y, h1, h2'⟩
  · left
    exact (h2 z (τ.symm x')).1 (by simpa using h)
  · right
    exact ⟨ω.symm y, (h3 z (ω.symm y)).1 (by simpa using h1),
      (h3 (τ.symm x') (ω.symm y)).1 (by simpa using h2')⟩

lemma classPreserving_one : Gd N mul ed tn ν (fun a => a) (1 : Equiv.Perm B) (1 : Equiv.Perm Ω) := by
  refine ⟨fun x => rfl, fun x x' => Iff.rfl, fun x y => Iff.rfl, fun a y => rfl, fun S _ => ?_⟩
  simp

lemma classPreserving_mul {l1 l2 : A → A} {τ1 τ2 : Equiv.Perm B} {ω1 ω2 : Equiv.Perm Ω}
    (h : Gd N mul ed tn ν l1 τ1 ω1) (h' : Gd N mul ed tn ν l2 τ2 ω2) :
    Gd N mul ed tn ν (fun a => l1 (l2 a)) (τ1 * τ2) (ω1 * ω2) := by
  refine ⟨fun x => ?_, fun x x' => ?_, fun x y => ?_, fun a y => ?_, fun S hS => ?_⟩
  · simp [h.1, h'.1]
  · simp only [Equiv.Perm.coe_mul, Function.comp]
    rw [h.2.1, h'.2.1]
  · simp only [Equiv.Perm.coe_mul, Function.comp]
    rw [h.2.2.1, h'.2.2.1]
  · simp only [Equiv.Perm.coe_mul, Function.comp]
    rw [h'.2.2.2.1, h.2.2.2.1]
  · rw [Equiv.Perm.coe_mul, Set.image_comp]
    rw [h.2.2.2.2 _ (clN_img h'.2.1 h'.2.2.1 hS), h'.2.2.2.2 S hS]

lemma classPreserving_inv {l l' : A → A} {τ : Equiv.Perm B} {ω : Equiv.Perm Ω}
    (h : Gd N mul ed tn ν l τ ω) (hl : ∀ a, l (l' a) = a) : Gd N mul ed tn ν l' τ⁻¹ ω⁻¹ := by
  have h2 : ∀ x x', τ⁻¹ x' - τ⁻¹ x ∈ N ↔ x' - x ∈ N := fun x x' => by
    rw [← h.2.1 (τ⁻¹ x) (τ⁻¹ x')]; simp
  have h3 : ∀ x y, ed (τ⁻¹ x) (ω⁻¹ y) ↔ ed x y := fun x y => by
    rw [← h.2.2.1 (τ⁻¹ x) (ω⁻¹ y)]; simp
  refine ⟨fun x => ?_, h2, h3, fun a y => ?_, fun S hS => ?_⟩
  · rw [← h.1 (τ⁻¹ x)]; simp
  · apply ω.injective
    rw [h.2.2.2.1, hl]; simp
  · have hS' := clN_img h2 h3 hS
    rw [← h.2.2.2.2 _ hS', Set.image_image]
    simp
end

section
variable {A Γ B Ω : Type} [AddCommGroup A] [Group Γ] [DistribMulAction Γ A] [AddCommGroup B]

def classSymmetrySubgroup (N : AddSubgroup B) (mul : B → ℕ) (ed : B → Ω → Prop) (tn : A → Ω → Ω) (ν : Set B → ℕ) :
    Subgroup (semidirectPermTriple A Γ B Ω) where
  carrier := {g | Gd N mul ed tn ν (fun a => g.s • a) g.t g.w}
  one_mem' := by
    show Gd N mul ed tn ν (fun a => (1 : Γ) • a) 1 1
    simp only [one_smul]
    exact classPreserving_one
  mul_mem' := by
    intro g h hg hh
    show Gd N mul ed tn ν (fun a => (g.s * h.s) • a) (g.t * h.t) (g.w * h.w)
    simp only [mul_smul]
    exact classPreserving_mul hg hh
  inv_mem' := by
    intro g hg
    show Gd N mul ed tn ν (fun a => g.s⁻¹ • a) g.t⁻¹ g.w⁻¹
    exact classPreserving_inv hg (fun a => smul_inv_smul g.s a)
end

end
end AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
