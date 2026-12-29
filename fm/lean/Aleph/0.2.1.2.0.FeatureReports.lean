import Aleph.«0.2.1.0.0.Collision»

/-!
# Aleph.«0.2.1.2.0.FeatureReports» — reports as lists of added features

AuthorityEffect: None.

A report is the list of answers a list of Boolean features gives on an
occasion. Adding a feature never creates a collision, and a feature that
separates a colliding pair removes that collision. These two facts are the
"add structure" rule seen from the report.

Terms: features are host functions `H → Bool`; the needed answer `need : H → A`
is supplied, not produced here.

Source: §4 of `AnomalonCosmos/TheAleph/aleph.lean` (`aleph:sec_4`).
-/

namespace Aleph

set_option autoImplicit false

section Features

variable {H A : Type}

/-- The report produced by a list of features. -/
def readout : List (H → Bool) → H → List Bool
  | [], _ => []
  | f :: fs, h => f h :: readout fs h

/-- Reading out with one more feature prepends its answer. -/
theorem readout_cons (f : H → Bool) (fs : List (H → Bool)) (h : H) :
    readout (f :: fs) h = f h :: readout fs h := rfl

/-- The empty feature list gives every occasion the same report. -/
theorem readout_nil (x y : H) : readout ([] : List (H → Bool)) x = readout [] y := rfl

/-- The readout has one entry per feature. -/
theorem readout_length : ∀ (fs : List (H → Bool)) (h : H), (readout fs h).length = fs.length
  | [], _ => rfl
  | _ :: fs, h => congrArg (· + 1) (readout_length fs h)

/-- Adding a feature never creates a collision. -/
theorem refine_no_new_collision {f : H → Bool} {fs : List (H → Bool)}
    {need : H → A} {x y : H}
    (h : Collision (readout (f :: fs)) need x y) : Collision (readout fs) need x y := by
  obtain ⟨hr, hn⟩ := h
  rw [readout_cons, readout_cons] at hr
  exact ⟨(List.cons.inj hr).2, hn⟩

/-- A separating feature removes the collision it separates. -/
theorem separating_feature_removes {f : H → Bool} {fs : List (H → Bool)}
    {need : H → A} {a b : H} (hf : f a ≠ f b) :
    ¬ Collision (readout (f :: fs)) need a b := by
  intro ⟨hr, _⟩
  rw [readout_cons, readout_cons] at hr
  exact hf (List.cons.inj hr).1

/-- Features that all agree on a pair give equal reports on it. -/
theorem readout_eq_of_agree {a b : H} :
    ∀ {fs : List (H → Bool)}, (∀ f ∈ fs, f a = f b) → readout fs a = readout fs b
  | [], _ => rfl
  | f :: fs, h => by
    rw [readout_cons, readout_cons, h f (List.Mem.head fs),
      readout_eq_of_agree (fun g hg => h g (List.mem_cons_of_mem f hg))]

/-- Equal reports agree on every listed feature. -/
theorem readout_mem_eq {f : H → Bool} :
    ∀ {fs : List (H → Bool)} {x y : H}, f ∈ fs → readout fs x = readout fs y → f x = f y
  | [], _, _, hm, _ => nomatch hm
  | _ :: _, _, _, hm, hr => by
    rw [readout_cons, readout_cons] at hr
    cases hm with
    | head => exact (List.cons.inj hr).1
    | tail _ h' => exact readout_mem_eq h' (List.cons.inj hr).2

/-- With no features, any pair with different needs is a collision. -/
theorem nil_collision_of_need_ne {need : H → A} {a b : H} (h : need a ≠ need b) :
    Collision (readout ([] : List (H → Bool))) need a b :=
  ⟨rfl, h⟩

end Features

end Aleph

/-! ## Public theorem axiom census -/

#print axioms Aleph.nil_collision_of_need_ne
#print axioms Aleph.readout_cons
#print axioms Aleph.readout_eq_of_agree
#print axioms Aleph.readout_length
#print axioms Aleph.readout_mem_eq
#print axioms Aleph.readout_nil
#print axioms Aleph.refine_no_new_collision
#print axioms Aleph.separating_feature_removes
