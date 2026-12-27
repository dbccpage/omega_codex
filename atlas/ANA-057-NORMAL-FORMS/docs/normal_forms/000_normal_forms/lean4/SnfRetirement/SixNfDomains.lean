import SnfRetirement.SixNf

/-!
Domain terms for the finite-countermodel direction of OWE-7005.
This module does not prove that the Rust chase produces such a countermodel.
-/
namespace SnfRetirement.SixNfDomains

open SnfRetirement.SixNf
universe u

/-- Relations are sets; a list supplies finite support without ordering or multiplicity claims. -/
def body {n : Nat} {Value : Fin n → Type u}
    (rows : List (Row n Value)) : Relation n Value := fun t => t ∈ rows

structure FD (n : Nat) where
  left : Component n
  right : Component n

def modelsFD {n : Nat} {Value : Fin n → Type u}
    (r : Relation n Value) (fd : FD n) : Prop :=
  ∀ s t, r s → r t → (∀ a, fd.left a → s a = t a) →
    ∀ a, fd.right a → s a = t a

def modelsFDs {n : Nat} {Value : Fin n → Type u}
    (fds : List (FD n)) (r : Relation n Value) : Prop :=
  ∀ fd, fd ∈ fds → modelsFD r fd

def finiteBody {n : Nat} {Value : Fin n → Type u} (r : Relation n Value) : Prop :=
  ∃ rows : List (Row n Value), ∀ t, r t ↔ body rows t

/-- The declared model class: finite bodies over the fixed column domains satisfying all FDs. -/
def finiteFDModels {n : Nat} {Value : Fin n → Type u}
    (fds : List (FD n)) (r : Relation n Value) : Prop :=
  finiteBody r ∧ modelsFDs fds r

/-- The empty-FD finite model class is inhabited by every supplied finite body. -/
theorem body_models_empty_fds {n : Nat} {Value : Fin n → Type u}
    (rows : List (Row n Value)) : finiteFDModels ([] : List (FD n)) (body rows) := by
  constructor
  · exact ⟨rows, fun _ => Iff.rfl⟩
  · intro fd hfd
    simp at hfd
variable {n : Nat} {size : Fin n → Nat} {Value : Fin n → Type u}

/-- The per-column alphabet is finite. Its size is supplied with the countermodel. -/
abbrev SymbolRow (n : Nat) (size : Fin n → Nat) := Row n (fun a => Fin (size a))

def encodeRow (encode : ∀ a, Fin (size a) → Value a)
    (s : SymbolRow n size) : Row n Value := fun a => encode a (s a)

/-- Domain richness for this countermodel, not a blanket infinite-domain requirement. -/
def Faithful (encode : ∀ a, Fin (size a) → Value a) : Prop :=
  ∀ a x y, encode a x = encode a y → x = y

def imageBody (encode : ∀ a, Fin (size a) → Value a)
    (rows : List (SymbolRow n size)) : Relation n Value :=
  body (rows.map (encodeRow encode))

theorem encodeRow_injective {encode : ∀ a, Fin (size a) → Value a}
    (he : Faithful encode) {s t : SymbolRow n size}
    (h : encodeRow encode s = encodeRow encode t) : s = t := by
  funext a
  exact he a (s a) (t a) (congrArg (fun row => row a) h)

/-- Faithful column encoding preserves and reflects the FD equalities. -/
theorem modelsFD_image_iff {encode : ∀ a, Fin (size a) → Value a}
    (he : Faithful encode) (rows : List (SymbolRow n size)) (fd : FD n) :
    modelsFD (imageBody encode rows) fd ↔ modelsFD (body rows) fd := by
  constructor
  · intro h s t hs ht hleft a ha
    apply he a
    apply h (encodeRow encode s) (encodeRow encode t)
    · exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · exact List.mem_map.mpr ⟨t, ht, rfl⟩
    · intro b hb
      exact congrArg (encode b) (hleft b hb)
    · exact ha
  · intro h s t hs ht hleft a ha
    obtain ⟨x, hx, hxs⟩ := List.mem_map.mp hs
    obtain ⟨y, hy, hyt⟩ := List.mem_map.mp ht
    subst s
    subst t
    apply congrArg (encode a)
    apply h x y hx hy
    · intro b hb
      exact he b (x b) (y b) (hleft b hb)
    · exact ha

/-- Projection witnesses map forward without needing injectivity. -/
theorem reconstruct_image {k : Nat} (encode : ∀ a, Fin (size a) → Value a)
    (rows : List (SymbolRow n size)) (components : Fin k → Component n)
    {t : SymbolRow n size} (ht : Reconstruct (body rows) components t) :
    Reconstruct (imageBody encode rows) components (encodeRow encode t) := by
  intro i
  obtain ⟨s, hs, hagree⟩ := ht i
  refine ⟨encodeRow encode s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
  intro a ha
  exact congrArg (encode a) (hagree a ha)

/-- Injectivity prevents a missing symbolic row from collapsing onto a body row. -/
theorem not_mem_image {encode : ∀ a, Fin (size a) → Value a}
    (he : Faithful encode) {rows : List (SymbolRow n size)} {t : SymbolRow n size}
    (ht : ¬ body rows t) : ¬ imageBody encode rows (encodeRow encode t) := by
  intro himage
  obtain ⟨s, hs, hst⟩ := List.mem_map.mp himage
  have heq : s = t := encodeRow_injective he hst
  exact ht (heq ▸ hs)

theorem image_finite_models {encode : ∀ a, Fin (size a) → Value a}
    (he : Faithful encode) (rows : List (SymbolRow n size)) (fds : List (FD n))
    (hfds : modelsFDs fds (body rows)) : finiteFDModels fds (imageBody encode rows) := by
  constructor
  · exact ⟨rows.map (encodeRow encode), fun _ => Iff.rfl⟩
  · intro fd hfd
    exact (modelsFD_image_iff he rows fd).mpr (hfds fd hfd)

/-- The finite-countermodel interpretation step. Chase saturation and string/attribute
refinement must still supply its symbolic premises in a subsequent proof. -/
theorem sixNF_of_faithful_finite_countermodel
    (hn : 2 ≤ n) (encode : ∀ a, Fin (size a) → Value a) (he : Faithful encode)
    (rows : List (SymbolRow n size)) (fds : List (FD n))
    (hfds : modelsFDs fds (body rows)) (t : SymbolRow n size)
    (hjoin : Reconstruct (body rows) (maximalProper n) t)
    (hmissing : ¬ body rows t) : SixNF (finiteFDModels fds : Relation n Value → Prop) := by
  apply (sixNF_iff_not_maximal_holds (finiteFDModels fds) hn).mpr
  intro hholds
  exact not_mem_image he hmissing
    (hholds (imageBody encode rows) (image_finite_models he rows fds hfds)
      (encodeRow encode t) (reconstruct_image encode rows (maximalProper n) hjoin))

/-- Singleton column domains force a JD regardless of the supplied legal-body predicate. -/
theorem maximal_holds_of_subsingleton (hn : 0 < n)
    [∀ a, Subsingleton (Value a)] (legal : Relation n Value → Prop) :
    Holds legal (maximalProper n) := by
  intro r _ t ht
  obtain ⟨s, hs, _⟩ := ht ⟨0, hn⟩
  have heq : s = t := funext (fun a => Subsingleton.elim (s a) (t a))
  exact heq ▸ hs

theorem not_sixNF_of_subsingleton (hn : 2 ≤ n)
    [∀ a, Subsingleton (Value a)] (legal : Relation n Value → Prop) : ¬ SixNF legal := by
  intro h
  exact (sixNF_iff_not_maximal_holds legal hn).mp h
    (maximal_holds_of_subsingleton (by omega) legal)

/-- Exact singleton-domain boundary from the review, even without any FDs. -/
theorem unit_empty_theory_not_sixNF :
    ¬ SixNF (fun _ : Relation 2 (fun _ => Unit) => True) := by
  exact not_sixNF_of_subsingleton (by decide) _

theorem unit_finite_empty_fds_not_sixNF :
    ¬ SixNF (finiteFDModels ([] : List (FD 2)) : Relation 2 (fun _ => Unit) → Prop) := by
  exact not_sixNF_of_subsingleton (by decide) _

/-- A two-symbol countermodel cannot be encoded faithfully in Unit. -/
theorem no_faithful_binary_unit (encode : Fin 2 → Unit) :
    ¬ (∀ x y, encode x = encode y → x = y) := by
  intro h
  have heq : (0 : Fin 2) = 1 := h 0 1 (Subsingleton.elim _ _)
  have hval := congrArg Fin.val heq
  change (0 : Nat) = 1 at hval
  omega

#print axioms body_models_empty_fds
#print axioms encodeRow_injective
#print axioms modelsFD_image_iff
#print axioms reconstruct_image
#print axioms not_mem_image
#print axioms image_finite_models
#print axioms sixNF_of_faithful_finite_countermodel
#print axioms maximal_holds_of_subsingleton
#print axioms not_sixNF_of_subsingleton
#print axioms unit_empty_theory_not_sixNF
#print axioms unit_finite_empty_fds_not_sixNF
#print axioms no_faithful_binary_unit

end SnfRetirement.SixNfDomains
