import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open Filter Polynomial

abbrev Ultrapower (A : Type) := Germ (hyperfilter ℕ : Filter ℕ) A

section ring
variable {A B : Type} [CommRing A] [CommRing B]

def germ : (ℕ → A) →+* Ultrapower A := Germ.coeRingHom _

theorem germ_eq_iff {a b : ℕ → A} : germ a = germ b ↔ ∀ᶠ n in hyperfilter ℕ, a n = b n := Germ.coe_eq

theorem germ_eq_zero {a : ℕ → A} : germ a = 0 ↔ ∀ᶠ n in hyperfilter ℕ, a n = 0 := Germ.coe_eq

theorem germ_surjective : Function.Surjective (germ (A := A)) := Quotient.mk_surjective

def term (a : Ultrapower A) : ℕ → A := (germ_surjective a).choose

@[simp] theorem germ_term (a : Ultrapower A) : germ (term a) = a := (germ_surjective a).choose_spec

theorem eq_germ_iff {a : Ultrapower A} {b : ℕ → A} :
    a = germ b ↔ ∀ᶠ n in hyperfilter ℕ, term a n = b n := by rw [← germ_eq_iff, germ_term]

def ultraMap (f : ℕ → A →+* B) : Ultrapower A →+* Ultrapower B where
  toFun := Germ.map' (fun a n => f n (a n)) fun _ _ h => h.mono fun n => congrArg (f n)
  map_zero' := congrArg germ (funext fun n => map_zero (f n))
  map_one' := congrArg germ (funext fun n => map_one (f n))
  map_add' := by rintro ⟨a⟩ ⟨b⟩; exact congrArg germ (funext fun n => map_add (f n) (a n) (b n))
  map_mul' := by rintro ⟨a⟩ ⟨b⟩; exact congrArg germ (funext fun n => map_mul (f n) (a n) (b n))

@[simp] theorem ultraMap_germ (f : ℕ → A →+* B) (a : ℕ → A) :
    ultraMap f (germ a) = germ fun n => f n (a n) := rfl

theorem ultraMap_eq_iff {f : ℕ → A →+* B} {a : Ultrapower A} {b : Ultrapower B} :
    ultraMap f a = b ↔ ∀ᶠ n in hyperfilter ℕ, f n (term a n) = term b n := by
  rw [← germ_eq_iff, ← ultraMap_germ, germ_term, germ_term]

theorem eval_map_germ (P : (ℕ → A)[X]) (a : ℕ → A) :
    (P.map germ).eval (germ a) = germ fun n => (P.map (Pi.evalRingHom _ n)).eval (a n) := by
  rw [eval_map_apply]
  exact congrArg germ (funext fun n => (eval_map_apply (Pi.evalRingHom _ n) a).symm)

end ring

section field
variable {A : Type} [Field A]

theorem isAlgClosed_ultrapower (A : Type) [Field A] [IsAlgClosed A] : IsAlgClosed (Ultrapower A) := by
  refine .of_exists_root _ fun P hP hirr => ?_
  obtain ⟨Q, rfl, hdeg, hQ⟩ := lifts_and_degree_eq_and_monic
    (mem_lifts_of_surjective germ_surjective P) hP
  choose a ha using fun n => IsAlgClosed.exists_root (Q.map (Pi.evalRingHom _ n))
    (by rw [hQ.degree_map, hdeg]; exact (degree_pos_of_irreducible hirr).ne')
  exact ⟨germ a, (eval_map_germ Q a).trans (germ_eq_zero.2 (.of_forall ha))⟩

theorem exists_valuationSubring (V : ℕ → ValuationSubring A) :
    ∃ W : ValuationSubring (Ultrapower A), ∀ a, germ a ∈ W ↔ ∀ᶠ n in hyperfilter ℕ, a n ∈ V n := by
  let R : Subring (Ultrapower A) := (⨅ n, (V n).toSubring.comap (Pi.evalRingHom _ n)).map germ
  have h (a) : germ a ∈ R ↔ ∀ᶠ n in hyperfilter ℕ, a n ∈ V n := by
    classical
    refine ⟨fun ⟨b, hb, e⟩ => (germ_eq_iff.1 e).mono fun n hn => hn ▸ Subring.mem_iInf.1 hb n,
      fun h => ⟨fun n => if a n ∈ V n then a n else 0, Subring.mem_iInf.2 fun n => ?_,
        germ_eq_iff.2 (h.mono fun n hn => if_pos hn)⟩⟩
    by_cases hn : a n ∈ V n <;> simp [hn]
  refine ⟨⟨R, germ_surjective.forall.2 fun a => ?_⟩, h⟩
  exact (Ultrafilter.eventually_or.1 (.of_forall fun n => (V n).mem_or_inv_mem (a n))).imp
    (h a).2 (h a⁻¹).2

end field

def coordinate (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω] : Ω :=
  algebraMap (RatFunc κ) Ω .X

structure Extends {κ κ' Ω Ω' : Type} [Field κ] [Field κ'] [Field Ω] [Field Ω'] [Algebra κ Ω]
    [Algebra κ' Ω'] [Algebra (RatFunc κ) Ω] [Algebra (RatFunc κ') Ω'] (ι : Ω →+* Ultrapower Ω')
    (ψ : κ →+* Ultrapower κ') : Prop where
  map_const : ∀ c, ι (algebraMap κ Ω c) = ultraMap (fun _ => algebraMap κ' Ω') (ψ c)
  map_coordinate : ι (coordinate κ Ω) = germ fun _ => coordinate κ' Ω'

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
