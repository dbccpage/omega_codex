import ForkUniverse

namespace Owe200.ForkSets

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u

/-- The restrictions of a body are defined for arbitrary leaf arguments. -/
@[ext] structure Family (V : Type u) where
  left : V → V
  right : V → V
  witness : Value V → V

def Family.val {V : Type u} (F : Family V) (x : Value V) : Value V :=
  ⟨F.left x.left, F.right x.right, F.witness x⟩

def constant {V : Type u} (x : Value V) : Family V := ⟨fun _ => x.left, fun _ => x.right, fun _ => x.witness⟩

variable {V : Type u} [SetTheory V]
noncomputable section

structure EqualOn (A : Value V) (F G : Family V) : Prop where
  left : ∀ x, x ∈ˢ A.left → F.left x = G.left x
  right : ∀ x, x ∈ˢ A.right → F.right x = G.right x
  root : ∀ x, Member x A → F.val x = G.val x

structure InFamily (A : Value V) (F B : Family V) : Prop where
  left : ∀ x, x ∈ˢ A.left → F.left x ∈ˢ B.left x
  right : ∀ x, x ∈ˢ A.right → F.right x ∈ˢ B.right x
  root : ∀ x, Member x A → Member (F.val x) (B.val x)

def applyFn (f x : Value V) : Value V :=
  ⟨app f.left x.left, app f.right x.right, rootApp f.witness x⟩

def abstractFn (A : Value V) (F : Family V) : Value V :=
  ⟨lamV A.left F.left, lamV A.right F.right, rootLam A F.witness⟩

private def result (B : Family V) (fl fr : V) (x : Value V) : V :=
  fibre (B.val x) (app fl x.left) (app fr x.right)

def product (A : Value V) (B : Family V) : Value V :=
  let L := piV A.left B.left
  let R := piV A.right B.right
  ⟨L, R, pairLam L R (fun fl fr => rootSpace A (result B fl fr))⟩

private theorem fibre_product {A : Value V} {B : Family V} {fl fr}
    (hl : fl ∈ˢ piV A.left B.left) (hr : fr ∈ˢ piV A.right B.right) :
    fibre (product A B) fl fr = rootSpace A (result B fl fr) := pair_beta hl hr

theorem product_congr {A : Value V} {B C : Family V} (h : EqualOn A B C) :
    product A B = product A C := by
  have l := piV_congr h.left
  have r := piV_congr h.right
  apply Value.ext l r
  change pairLam _ _ _ = pairLam _ _ _
  rw [← l, ← r]
  apply lamV_congr
  intro fl _
  apply lamV_congr
  intro fr _
  exact root_pi_congr (fun x hx => congrArg (fun z => fibre z (app fl x.left) (app fr x.right)) (h.root x hx))

theorem abstraction_congr {A : Value V} {F G : Family V} (h : EqualOn A F G) :
    abstractFn A F = abstractFn A G :=
  Value.ext (lamV_congr h.left) (lamV_congr h.right)
    (root_lam_congr (fun x hx => congrArg Value.witness (h.root x hx)))

theorem product_small {i j} {A : Value V} {B : Family V} (hA : Member A (sort i))
    (hB : InFamily A B (constant (sort j))) : Member (product A B) (sort (Lean.Nat.imax i j)) := by
  have l : piV A.left B.left ∈ˢ univ (Lean.Nat.imax i j) := piV_mem_univ hA.left hB.left
  have r : piV A.right B.right ∈ˢ univ (Lean.Nat.imax i j) := piV_mem_univ hA.right hB.right
  refine ⟨l, r, ?_⟩
  change (product A B).witness ∈ˢ fibre (sort _) (piV A.left B.left) (piV A.right B.right)
  rw [fibre_sort l r]
  apply pair_intro _ (fun _ _ _ _ => IsTy_univ _)
  intro fl hfl fr hfr
  exact root_small hA (fun x hx => small_fibre (hB.root x hx)
    (app_mem_piV hfl hx.left) (app_mem_piV hfr hx.right))

private theorem result_formed {A : Value V} {B : Family V} {j fl fr}
    (small : InFamily A B (constant (sort j))) (hl : fl ∈ˢ piV A.left B.left)
    (hr : fr ∈ˢ piV A.right B.right) {x} (hx : Member x A) : IsTy (result B fl fr x) :=
  IsTy_of_mem_univ (small_fibre (small.root x hx) (app_mem_piV hl hx.left) (app_mem_piV hr hx.right))

theorem abstract_member {A : Value V} {F B : Family V} {j}
    (body : InFamily A F B) (formed : InFamily A B (constant (sort j))) :
    Member (abstractFn A F) (product A B) := by
  have l := lamV_mem body.left (fun x hx => IsTy_of_mem_univ (formed.left x hx))
  have r := lamV_mem body.right (fun x hx => IsTy_of_mem_univ (formed.right x hx))
  refine ⟨l, r, ?_⟩
  change rootLam A F.witness ∈ˢ fibre (product A B) (lamV A.left F.left) (lamV A.right F.right)
  rw [fibre_product l r]
  apply root_intro _ (fun _ hx => result_formed formed l r hx)
  intro x hx
  simpa only [result, Family.val, app_lamV hx.left, app_lamV hx.right] using (body.root x hx).witness

theorem apply_member {A f x : Value V} {B : Family V} (hf : Member f (product A B)) (hx : Member x A) :
    Member (applyFn f x) (B.val x) := by
  refine ⟨app_mem_piV hf.left hx.left, app_mem_piV hf.right hx.right, ?_⟩
  have rel := hf.witness
  rw [fibre_product hf.left hf.right] at rel
  exact root_apply (B := result B f.left f.right) rel hx

theorem beta {A x : Value V} (F : Family V) (hx : Member x A) :
    applyFn (abstractFn A F) x = F.val x :=
  Value.ext (app_lamV hx.left) (app_lamV hx.right) (root_beta hx)

def applied (f : Value V) : Family V := ⟨app f.left, app f.right, rootApp f.witness⟩

theorem eta {A f : Value V} {B : Family V} {j} (hf : Member f (product A B))
    (formed : InFamily A B (constant (sort j))) : abstractFn A (applied f) = f := by
  have rel := hf.witness
  rw [fibre_product hf.left hf.right] at rel
  exact Value.ext
    (lamV_eta hf.left (fun x hx => IsTy_of_mem_univ (formed.left x hx)))
    (lamV_eta hf.right (fun x hx => IsTy_of_mem_univ (formed.right x hx)))
    (root_eta rel (fun _ hx => result_formed formed hf.left hf.right hx))

#print axioms product_congr
#print axioms abstraction_congr
#print axioms product_small
#print axioms abstract_member
#print axioms apply_member
#print axioms beta
#print axioms eta

end
end Owe200.ForkSets
