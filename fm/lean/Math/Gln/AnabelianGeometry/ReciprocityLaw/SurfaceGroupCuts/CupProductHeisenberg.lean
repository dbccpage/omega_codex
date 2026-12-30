import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.CuspExponent
open Multiplicative

variable {G H R V : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommRing R]
  [AddCommGroup V]

@[ext] structure Heisenberg (β : V →+ V →+ R) where
  base : V
  centre : R

namespace Heisenberg
variable {β : V →+ V →+ R}

@[simps] instance instMul : Mul (Heisenberg β) :=
  ⟨fun x y => ⟨x.base + y.base, x.centre + y.centre + β x.base y.base⟩⟩

@[simps] instance instOne : One (Heisenberg β) := ⟨⟨0, 0⟩⟩

@[simps] instance instInv : Inv (Heisenberg β) := ⟨fun x => ⟨-x.base, β x.base x.base - x.centre⟩⟩

instance instGroup : Group (Heisenberg β) := .ofLeftAxioms (fun _ _ _ => by ext <;> simp <;> abel)
  (fun _ => by ext <;> simp) fun _ => by ext <;> simp

instance instFinite [Finite V] [Finite R] : Finite (Heisenberg β) :=
  .of_surjective (fun x : V × R => ⟨x.1, x.2⟩) fun x => ⟨(x.1, x.2), rfl⟩

variable (β) in
def proj : Heisenberg β →* Multiplicative V := .mk' (ofAdd ·.base) fun _ _ => rfl

theorem prod_ofFn {n : ℕ} (v : Fin n → V) (r : Fin n → R) :
    (List.ofFn fun i => (⟨v i, r i⟩ : Heisenberg β)).prod =
      (List.ofFn fun i => (⟨v i, 0⟩ : Heisenberg β)).prod * ⟨0, ∑ i, r i⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ]
    ext <;> simp
    ring

end Heisenberg

variable (G R) in
structure CupProduct where
  V : Type
  [addCommGroup : AddCommGroup V]
  [finite : Finite V]
  pairing : V →+ V →+ R
  character : G →* Multiplicative V
  isLocallyConstant : IsLocallyConstant character

namespace CupProduct
attribute [instance] addCommGroup finite

instance instCoeFunForallForall : CoeFun (CupProduct G R) fun _ => G → G → R :=
  ⟨fun B x y => B.pairing (B.character x).toAdd (B.character y).toAdd⟩

abbrev ofPair [Finite R] (f : G →* Multiplicative (R × R)) (hf : IsLocallyConstant f) :
    CupProduct G R := ⟨R × R, (AddMonoidHom.mul.comp (.fst R R)).compl₂ (.snd R R), f, hf⟩

variable (B : CupProduct G R)

abbrev comap (φ : H →* G) (hφ : Continuous φ) : CupProduct H R :=
  ⟨B.V, B.pairing, B.character.comp φ, B.isLocallyConstant.comp_continuous hφ⟩

theorem exists_sub (B' : CupProduct G R) (u : R) :
    ∃ D : CupProduct G R, ∀ x y, D x y = B x y - u * B' x y :=
  ⟨⟨B.V × B'.V, (B.pairing.comp (.fst _ _)).compl₂ (.fst _ _) -
      u • (B'.pairing.comp (.snd _ _)).compl₂ (.snd _ _), B.character.prod B'.character,
    B.isLocallyConstant.prodMk B'.isLocallyConstant⟩, fun _ _ => rfl⟩

end CupProduct

structure IsPrimitive (B : G → G → R) (h : G → R) : Prop where
  isLocallyConstant : IsLocallyConstant h
  map_mul : ∀ x y, h (x * y) = h x + h y + B x y

namespace IsPrimitive
variable {B : CupProduct G R} {h : G → R} (hh : IsPrimitive B h)

theorem of_lift {ψ : G →* Heisenberg B.pairing} (hψ : IsLocallyConstant ψ)
    (base : (Heisenberg.proj _).comp ψ = B.character) : IsPrimitive B fun x => (ψ x).centre :=
  ⟨hψ.comp _, fun x y => by rw [← base, ψ.map_mul]; rfl⟩

def lift : G →* Heisenberg B.pairing :=
  .mk' (fun x => ⟨(B.character x).toAdd, h x⟩) fun x y => by ext <;> simp [hh.map_mul]

@[simp] theorem lift_apply (x : G) : hh.lift x = ⟨(B.character x).toAdd, h x⟩ := rfl

theorem isLocallyConstant_lift : IsLocallyConstant hh.lift :=
  B.isLocallyConstant.comp₂ hh.1 fun v r => Heisenberg.mk v.toAdd r

include hh

theorem comap (φ : H →* G) (hφ : Continuous φ) : IsPrimitive (B.comap φ hφ) fun x => h (φ x) :=
  ⟨hh.1.comp_continuous hφ, by simp [hh.map_mul]⟩

theorem map_one : h 1 = 0 := congrArg Heisenberg.centre hh.lift.map_one

theorem map_inv (x : G) : h x⁻¹ = B x x - h x := congrArg Heisenberg.centre (hh.lift.map_inv x)

theorem map_conj (d x : G) : h (d * x * d⁻¹) = h x + (B d x - B x d) := by
  simp [hh.map_mul, hh.map_inv]
  ring

theorem map_pow (x : G) (k : ℕ) : h (x ^ k) = k * h x + k.choose 2 * B x x := by
  induction k with
  | zero => simp [hh.map_one]
  | succ k ih =>
    simp [pow_succ, hh.map_mul, ih, Nat.choose_succ_succ]
    ring

theorem map_mul_prod {n : ℕ} {w : Fin n → G} (hw : ∀ i, B.character (w i) = 1) (x : G) :
    h (x * (List.ofFn w).prod) = h x + ∑ i, h (w i) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ih fun _ => hw _]
    simp [hh.map_mul, hw, Fin.sum_univ_succ, add_assoc]

theorem residue {g n : ℕ} {a b : Fin g → G} {c : Fin n → G} (hw : surfaceWord a b c = 1)
    (hc : ∀ i, B.character (c i) = 1) :
    ∑ i, (B (a i) (b i) - B (b i) (a i)) + ∑ i, h (c i) = 0 := by
  rw [← hh.map_one, ← hw, surfaceWord, hh.map_mul_prod hc, ← one_mul (List.prod _),
    hh.map_mul_prod (by simp), hh.map_one, zero_add]
  congr! 2 with i
  simp [hh.map_mul, hh.map_inv]
  ring

end IsPrimitive

theorem CupProduct.exists_isPrimitive [Finite R] (B : CupProduct G R) {g n : ℕ} {a b : Fin g → G}
    {c : Fin n → G} (h : IsSurfacePresentation a b c) (j : Fin n) :
    ∃ h, IsPrimitive B h ∧ ∀ i ≠ j, h (c i) = 0 := by
  let s (x : G) : Heisenberg B.pairing := ⟨(B.character x).toAdd, 0⟩
  let w := surfaceWord (s ∘ a) (s ∘ b) (s ∘ c)
  have relation : surfaceWord (B.character ∘ a) (B.character ∘ b) (B.character ∘ c) = 1 := by
    rw [← Layers.Cusps.map_surfaceWord, h.1, map_one]
  have central : Heisenberg.proj _ w = 1 := (Layers.Cusps.map_surfaceWord _).trans relation
  change w.base = 0 at central
  obtain ⟨ψ, ⟨hψ, ha, hb, hc⟩, -⟩ := h.2 _ (s ∘ a) (s ∘ b)
    (fun i => ⟨(B.character (c i)).toAdd, if i = j then -w.centre else 0⟩) <| by
      rw [surfaceWord, Heisenberg.prod_ofFn (fun i => (B.character (c i)).toAdd), ← mul_assoc]
      change w * _ = 1
      ext <;> simp [central]
  refine ⟨_, .of_lift hψ ((h.2 _ _ _ _ relation).unique ?_ ⟨B.isLocallyConstant, rfl, rfl, rfl⟩),
    fun i hi => (congrArg (· i |>.centre) hc).trans (if_neg hi)⟩
  exact ⟨hψ.comp (Heisenberg.proj _), congrArg (Heisenberg.proj _ ∘ ·) ha,
    congrArg (Heisenberg.proj _ ∘ ·) hb, congrArg (Heisenberg.proj _ ∘ ·) hc⟩

theorem exists_factor [CompactSpace G] [T2Space H] {Q : Type} [Group Q] {q : G →* H}
    (hc : Continuous q) (hs : Function.Surjective q) {ψ : G →* Q} (hψ : IsLocallyConstant ψ)
    (h : q.ker ≤ ψ.ker) : ∃ ψ' : H →* Q, IsLocallyConstant ψ' ∧ ψ'.comp q = ψ := by
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : H →* Q, ψ'.comp q = ψ :=
    ⟨q.liftOfSurjective hs ⟨ψ, h⟩, q.liftOfRightInverse_comp _ _ _⟩
  exact ⟨ψ', fun S => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (hψ S), rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.CuspExponent
