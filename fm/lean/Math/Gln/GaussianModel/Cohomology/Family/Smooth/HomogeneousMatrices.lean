import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace GaussianCohomology.Family.Smooth
open AddMonoidAlgebra (single)
variable {R J ι κ μ : Type} [Ring R] {a b n : ℤ}

abbrev Pol (R J : Type) [Ring R] := AddMonoidAlgebra R (J →₀ ℕ)

abbrev wt : (J →₀ ℕ) →+ ℤ := Finsupp.weight fun _ => (1 : ℤ)

theorem wt_eq (m : J →₀ ℕ) : wt m = m.degree := by simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

abbrev Mono (J : Type) (a : ℤ) := {m : J →₀ ℕ // wt m = a}

instance [Finite J] : Fintype (Mono J a) :=
  ((Finsupp.finite_of_degree_le a.toNat).subset (t := {m : J →₀ ℕ | wt m = a}) fun m h => by simp [wt_eq] at h ⊢; omega).fintype

inductive IsForm (a : ℤ) : Pol R J → Prop
  | zero : IsForm a 0
  | single {m} (c) : wt m = a → IsForm a (single m c)
  | add {f g} : IsForm a f → IsForm a g → IsForm a (f + g)

theorem IsForm.sum {s : Finset ι} {f : ι → Pol R J} (h : ∀ i ∈ s, IsForm a (f i)) : IsForm a (∑ i ∈ s, f i) := Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem IsForm.mul {f g : Pol R J} (h : IsForm a f) (k : IsForm b g) : IsForm (a + b) (f * g) := by
  induction h with
  | zero => simpa using zero
  | add _ _ p q => rw [add_mul]; exact p.add q
  | single c e => induction k with
    | zero => simpa using zero
    | add _ _ p q => rw [mul_add]; exact p.add q
    | single d h => rw [AddMonoidAlgebra.single_mul_single]; exact single _ (by rw [map_add, e, h])

def Graded (α : ι → ℤ) (β : κ → ℤ) (A : Matrix ι κ (Pol R J)) : Prop := ∀ s t, IsForm (β t - α s) (A s t)

theorem Graded.mul [Fintype κ] {α β γ} {A : Matrix ι κ (Pol R J)} {B : Matrix κ μ (Pol R J)} (h : Graded α β A) (k : Graded β γ B) : Graded α γ (A * B) :=
  fun s u => .sum fun t _ => by simpa using (h s t).mul (k t u)

structure Obj (n : ℤ) where
  ι : Type
  [fintype : Fintype ι]
  tw : ι → ℤ
  le (i) : n ≤ tw i

attribute [instance] Obj.fintype

variable (R J) in
structure Mat (E F : Obj n) where
  val : Matrix E.ι F.ι (Pol R J)
  graded : Graded E.tw F.tw val

inductive Tail (P : ∀ {E F G : Obj n}, Mat R J E F → Mat R J F G → Prop) : ∀ {E F G : Obj n}, Mat R J E F → Mat R J F G → Prop
  | nil {E F G} {A : Mat R J E F} {B : Mat R J F G} : IsEmpty F.ι → Tail P A B
  | cons {E F G H} {A : Mat R J E F} {B : Mat R J F G} {C : Mat R J G H} : A.1 * B.1 = 0 → P A B → Tail P B C → Tail P A B

variable {P Q : ∀ {E F G : Obj n}, Mat R J E F → Mat R J F G → Prop} {E F G : Obj n} {A : Mat R J E F} {B : Mat R J F G}

theorem Tail.zero (h : Tail P A B) : A.1 * B.1 = 0 := by
  cases h with
  | nil => exact Matrix.ext fun _ _ => Finset.sum_of_isEmpty _
  | cons z => exact z

theorem Tail.mono (h : Tail P A B) (l : ∀ {E F G : Obj n} (A : Mat R J E F) (B : Mat R J F G), A.1 * B.1 = 0 → P A B → Q A B) : Tail Q A B := by
  induction h with
  | nil e => exact nil e
  | cons z p _ ih => exact cons z (l _ _ z p) ih

end GaussianCohomology.Family.Smooth
