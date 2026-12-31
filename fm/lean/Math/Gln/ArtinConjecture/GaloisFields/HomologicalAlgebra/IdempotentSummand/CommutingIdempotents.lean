import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentSummand.IdempotentRange
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.Linear
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.CommutingIdempotentAlgebra

section lists
variable {K : Type} [Monoid K]

theorem mul_list_prod_eq_self (p : K) : ∀ L : List K, (∀ x ∈ L, p * x = p) → p * L.prod = p
  | [], _ => by simp
  | x :: L, h => by
    rw [List.prod_cons, ← mul_assoc, h x (by simp)]
    exact mul_list_prod_eq_self p L fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem list_prod_mul_of_idempotent (L : List K) (hc : ∀ x ∈ L, ∀ y ∈ L, Commute x y) (hi : ∀ x ∈ L, x * x = x) :
    ∀ x ∈ L, L.prod * x = L.prod := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons a L ih =>
    intro x hx
    rw [List.prod_cons]
    have hc' : ∀ x ∈ L, ∀ y ∈ L, Commute x y := fun x hx y hy =>
      hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.1 hx with rfl | hx
    · have : Commute x L.prod :=
        Commute.list_prod_right _ _ fun y hy => hc x (by simp) y (List.mem_cons_of_mem _ hy)
      rw [mul_assoc, ← this.eq, ← mul_assoc, hi x (by simp)]
    · rw [mul_assoc, ih hc' (fun y hy => hi y (List.mem_cons_of_mem _ hy)) x hx]

theorem lprod_eq (L1 L2 : List K) (hc : ∀ x ∈ L1 ++ L2, ∀ y ∈ L1 ++ L2, Commute x y)
    (hi : ∀ x ∈ L1 ++ L2, x * x = x) (h12 : ∀ x ∈ L1, x ∈ L2) (h21 : ∀ x ∈ L2, x ∈ L1) : L1.prod = L2.prod := by
  have m1 := list_prod_mul_of_idempotent L1 (fun x hx y hy => hc x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))
    (fun x hx => hi x (List.mem_append_left _ hx))
  have m2 := list_prod_mul_of_idempotent L2 (fun x hx y hy => hc x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
    (fun x hx => hi x (List.mem_append_right _ hx))
  have e1 : L1.prod * L2.prod = L1.prod := mul_list_prod_eq_self _ _ fun x hx => m1 x (h21 x hx)
  have e2 : L2.prod * L1.prod = L2.prod := mul_list_prod_eq_self _ _ fun x hx => m2 x (h12 x hx)
  have hcm : Commute L1.prod L2.prod := Commute.list_prod_left _ _ fun x hx =>
    Commute.list_prod_right _ _ fun y hy => hc x (List.mem_append_left _ hx) y (List.mem_append_right _ hy)
  rw [← e2, ← hcm.eq, e1]

theorem prod_cover {α : Type} (g : α → K) (hc : ∀ a b, Commute (g a) (g b)) (hi : ∀ a, g a * g a = g a)
    (l : List α) (hl : ∀ c, ∃ b ∈ l, g b = g c) (L : List α) (g' : α → K) (hg' : ∀ b, ∃ c, g' b = g c)
    (hL : ∀ c, ∃ b ∈ L, g' b = g c) : (L.map g').prod = (l.map g).prod := by
  have hv : ∀ x ∈ L.map g' ++ l.map g, ∃ c, x = g c := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h
      obtain ⟨c, hc⟩ := hg' b
      exact ⟨c, hc⟩
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h
      exact ⟨b, rfl⟩
  refine lprod_eq _ _ (fun x hx y hy => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨c, rfl⟩ := hv x hx
    obtain ⟨c', rfl⟩ := hv y hy
    exact hc c c'
  · obtain ⟨c, rfl⟩ := hv x hx
    exact hi c
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, hc⟩ := hg' b
    obtain ⟨b', hb', e⟩ := hl c
    exact List.mem_map.2 ⟨b', hb', e.trans hc.symm⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, e⟩ := hL c
    exact List.mem_map.2 ⟨b, hb, e⟩

theorem pow_idem {e : K} (he : e * e = e) : ∀ k, e ^ (k + 1) = e
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_idem he k, he]

end lists

variable {R : Type} [CommRing R]

abbrev HomotopyQuotientFunctor₂ (R : Type) [CommRing R] := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℕ)

def qR (X : CochainComplex (ModuleCat.{0} R) ℕ) : End X →+* End ((HomotopyQuotientFunctor₂ R).obj X) where
  toFun f := (HomotopyQuotientFunctor₂ R).map f
  map_one' := (HomotopyQuotientFunctor₂ R).map_id X
  map_mul' f g := (HomotopyQuotientFunctor₂ R).map_comp g f
  map_zero' := (HomotopyQuotientFunctor₂ R).map_zero X X
  map_add' _ _ := (HomotopyQuotientFunctor₂ R).map_add

def hR (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) : End X →+* Module.End R (X.homology i) where
  toFun f := (homologyMap f i).hom
  map_one' := ArtinGaloisProofs.CochainHomotopyLifting.cohomologyEnd_id i
  map_mul' f g := ArtinGaloisProofs.CochainHomotopyLifting.cohomologyEnd_comp₂ g f i
  map_zero' := by rw [HomologicalComplex.homologyMap_zero]; rfl
  map_add' f g := by rw [HomologicalComplex.homologyMap_add]; rfl

theorem hom_eq_of_q {P X : CochainComplex (ModuleCat.{0} R) ℕ} {f g : P ⟶ X} (h : (HomotopyQuotientFunctor₂ R).map f = (HomotopyQuotientFunctor₂ R).map g)
    (i : ℕ) : homologyMap f i = homologyMap g i :=
  (HomotopyCategory.homotopyOfEq f g h).homologyMap_eq i

theorem hR_eq_of_qR_eq {X : CochainComplex (ModuleCat.{0} R) ℕ} {f g : End X} (h : qR X f = qR X g) (i : ℕ) :
    hR X i f = hR X i g :=
  congrArg ModuleCat.Hom.hom (hom_eq_of_q h i)

end ArtinGaloisProofs.CommutingIdempotentAlgebra
