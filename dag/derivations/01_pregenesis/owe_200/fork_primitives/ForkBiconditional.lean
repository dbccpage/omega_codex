import ForkIdentityCode

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def iffCode (P Q : Value V) : Value V := proposition
  ((pt ∈ˢ P.left) ↔ (pt ∈ˢ Q.left)) ((pt ∈ˢ P.right) ↔ (pt ∈ˢ Q.right)) (Member point P ↔ Member point Q)

theorem iff_equal {P Q h : Value V} (smallP : Member P (sort 0)) (smallQ : Member Q (sort 0))
    (holds : Member h (iffCode P Q)) : P = Q := by
  have w := proof_point (prop_small _ _ _) holds ▸ holds
  obtain ⟨l,r,b⟩ := (point_in_prop _ _ _).mp w
  exact prop_ext smallP smallQ l r b

theorem leaf_equal {P Q h : V} (smallP : P ∈ˢ univ 0) (smallQ : Q ∈ˢ univ 0)
    (holds : h ∈ˢ truthVal ((pt ∈ˢ P) ↔ (pt ∈ˢ Q))) : P = Q := by
  rw [univ_zero] at smallP smallQ
  have eq := of_mem_truthVal holds
  exact univZero_ext smallP smallQ eq.mp eq.mpr

theorem leaf_proof {P x : V} (small : P ∈ˢ univ 0) (h : x ∈ˢ P) : pt ∈ˢ P := by
  rw [univ_zero] at small
  exact eq_pt_of_mem_univZero small h ▸ h

theorem leaf_map {P Q f : V} (smallQ : Q ∈ˢ univ 0) (h : f ∈ˢ piV P (fun _ => Q)) :
    pt ∈ˢ P → pt ∈ˢ Q := fun x => leaf_proof smallQ (app_mem_piV (B := fun _ => Q) h x)

theorem root_map {P Q f : Value V} (smallQ : Member Q (sort 0)) (h : Member f (arrow P Q)) :
    Member point P → Member point Q := by
  intro x
  have a : Member (applyFn f point) Q := apply_member h x
  exact proof_point smallQ a ▸ a

theorem identity_implication {P : Value V} (small : Member P (sort 0)) : Member point (arrow P P) :=
  point_forall (constant_in small) ⟨fun _ h => leaf_proof small.left h, fun _ h => leaf_proof small.right h,
    fun _ h => proof_point small h ▸ h⟩

theorem leaf_identity_implication {P : V} (small : P ∈ˢ univ 0) : pt ∈ˢ piV P (fun _ => P) :=
  (pt_mem_piV_iff (fun _ _ => IsTy_of_mem_univ small)).mpr (fun _ h => leaf_proof small h)

def iffBody : OpenTerm V where
  root ρ := iffCode (ρ 1) (ρ 0)
  leaf _ τ := truthVal ((pt ∈ˢ τ 1) ↔ (pt ∈ˢ τ 0))
  restrict i _ := by cases i <;> rfl

def iffValue (C : Symbols (Value V)) := value C iffH 2 iffBody
def iffEnv := insertH reflEnv iffH
def withIff (V : Type u) [SetTheory V] := replace (withRefl V) iffH (iffValue (withRefl V))

theorem iff_ordered : iffEnv.Ordered := addHeader_ordered (ci := iffH) refl_ordered rfl

theorem iff_model (V : Type u) [SetTheory V] : Satisfies operations (withIff V) iffEnv := by
  apply install_term refl_ordered (refl_model V) (h := iffH) (by rfl)
  intro vs _
  constructor
  · intro ρ _; exact prop_small _ _ _
  · intro i τ _
    change (truthVal ((pt ∈ˢ τ 1) ↔ (pt ∈ˢ τ 0)) : V) ∈ˢ univ 0
    rw [univ_zero]; exact truthVal_mem_univZero _

theorem iff_apply (C : Symbols (Value V)) {p q} (hp : Member p (sort 0)) (hq : Member q (sort 0)) :
    applyFn (applyFn (iffValue C []) p) q = iffCode p q :=
  value_beta (C := C) (h := iffH) (vs := []) (xs := [p,q]) iffBody (.cons hp (.cons hq .nil))

theorem iff_leaf_apply (C : Symbols (Value V)) (i : Bool) {p q} (hp : p ∈ˢ univ 0) (hq : q ∈ˢ univ 0) :
    app (app ((iffValue C []).leaf i) p) q = truthVal ((pt ∈ˢ p) ↔ (pt ∈ˢ q)) :=
  value_leaf_beta (C := C) (h := iffH) (i := i) (vs := []) (xs := [p,q]) iffBody (.cons hp (.cons hq .nil))

def introEnv := insertH iffEnv introH
def withIntro (V : Type u) [SetTheory V] := replace (withIff V) introH (fun _ => point)
theorem intro_ordered : introEnv.Ordered := addHeader_ordered (ci := introH) iff_ordered rfl

theorem intro_model (V : Type u) [SetTheory V] : Satisfies operations (withIntro V) introEnv := by
  apply install_value iff_ordered (iff_model V) (h := introH) (by rfl)
  intro vs _
  suffices h : PointAt (withIff V) vs [] introH.type from h.root _ trivial
  iterate 4 apply checked_forall iff_ordered (iff_model V) 0 rfl rfl
  constructor
  · intro ρ h
    have hp : Member (ρ 3) (sort 0) := h.1.1.1.2
    have hq : Member (ρ 2) (sort 0) := h.1.1.2
    have f : Member (ρ 1) (arrow (ρ 3) (ρ 2)) := h.1.2
    have g : Member (ρ 0) (arrow (ρ 2) (ρ 3)) := h.2
    change Member point (applyFn (applyFn (iffValue _ []) (ρ 3)) (ρ 2))
    rw [iff_apply _ hp hq]
    exact (point_in_prop _ _ _).mpr ⟨⟨leaf_map hq.left f.left, leaf_map hp.left g.left⟩,
      ⟨leaf_map hq.right f.right, leaf_map hp.right g.right⟩, ⟨root_map hq f, root_map hp g⟩⟩
  · intro i τ h
    have hp : τ 3 ∈ˢ univ 0 := h.1.1.1.2
    have hq : τ 2 ∈ˢ univ 0 := h.1.1.2
    change pt ∈ˢ app (app ((iffValue _ []).leaf i) (τ 3)) (τ 2)
    rw [iff_leaf_apply _ i hp hq]
    exact pt_mem_truthVal ⟨leaf_map hq h.1.2, leaf_map hp h.2⟩

#print axioms iff_equal
#print axioms iff_model
#print axioms intro_model

end
end Owe200.ForkSets.Primitives
