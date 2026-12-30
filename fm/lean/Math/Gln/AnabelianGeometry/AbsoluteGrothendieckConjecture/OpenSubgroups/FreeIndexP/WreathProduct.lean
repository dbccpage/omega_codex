import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.FreeIndexP
noncomputable section

def cyclicWreath (p : ℕ) (P : Type) : Type := (ZMod p → P) × ZMod p

variable {p : ℕ} {P : Type} [Group P]

instance : Mul (cyclicWreath p P) := ⟨fun x y => ((fun j => x.1 j * y.1 (j + x.2)), x.2 + y.2)⟩
instance : One (cyclicWreath p P) := ⟨((fun _ => 1), 0)⟩
instance : Inv (cyclicWreath p P) := ⟨fun x => ((fun j => (x.1 (j - x.2))⁻¹), -x.2)⟩

@[simp] lemma cyclicWreath_mul_fst (x y : cyclicWreath p P) (j : ZMod p) : (x * y).1 j = x.1 j * y.1 (j + x.2) := rfl
@[simp] lemma cyclicWreath_mul_snd (x y : cyclicWreath p P) : (x * y).2 = x.2 + y.2 := rfl
@[simp] lemma cyclicWreath_one_fst (j : ZMod p) : (1 : cyclicWreath p P).1 j = 1 := rfl
@[simp] lemma cyclicWreath_one_snd : (1 : cyclicWreath p P).2 = 0 := rfl
@[simp] lemma cyclicWreath_inv_fst (x : cyclicWreath p P) (j : ZMod p) : (x⁻¹).1 j = (x.1 (j - x.2))⁻¹ := rfl
@[simp] lemma cyclicWreath_inv_snd (x : cyclicWreath p P) : (x⁻¹).2 = -x.2 := rfl

lemma cyclicWreath_ext {x y : cyclicWreath p P} (h1 : ∀ j, x.1 j = y.1 j) (h2 : x.2 = y.2) : x = y :=
  Prod.ext (funext h1) h2

instance : Group (cyclicWreath p P) where
  mul_assoc x y z := cyclicWreath_ext (fun j => by simp [mul_assoc, add_assoc]) (by simp [add_assoc])
  one_mul x := cyclicWreath_ext (fun j => by simp) (by simp)
  mul_one x := cyclicWreath_ext (fun j => by simp) (by simp)
  inv_mul_cancel x := cyclicWreath_ext (fun j => by simp [sub_eq_add_neg]) (by simp)

def cyclicWreathSnd : cyclicWreath p P →* Multiplicative (ZMod p) where
  toFun z := Multiplicative.ofAdd z.2
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fact p.Prime]

instance instNeZeroPrimeWreath : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

instance [Finite P] : Finite (cyclicWreath p P) := inferInstanceAs (Finite ((ZMod p → P) × ZMod p))

lemma isPGroup_cyclicWreath [Finite P] (hP : IsPGroup p P) : IsPGroup p (cyclicWreath p P) := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hP
  apply IsPGroup.of_card (n := n * p + 1)
  show Nat.card ((ZMod p → P) × ZMod p) = _
  rw [Nat.card_prod, Nat.card_fun, hn, Nat.card_zmod]
  ring

lemma isPGroup_Z : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.FreeIndexP
