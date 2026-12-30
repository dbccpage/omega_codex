import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.B

section A

variable {k T : Type} [Field k] [Field T] [Algebra k T]

theorem exists_finset_closure_eq_top (Z : IntermediateField k T) (h : (⊤ : IntermediateField k Z).FG) :
    ∃ S : Finset Z, Subfield.closure (Set.range (algebraMap k Z) ∪ (S : Set Z)) = ⊤ := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  have := congrArg IntermediateField.toSubfield hS
  rw [IntermediateField.adjoin_toSubfield] at this
  rw [this]; rfl

theorem map_mem_of_fixes_generators (Z : IntermediateField k T) (S : Set Z)
    (hS : Subfield.closure (Set.range (algebraMap k Z) ∪ S) = ⊤) (r : T ≃+* T) (ω : k → k)
    (hk : ∀ c : k, r (algebraMap k T c) = algebraMap k T (ω c)) (hs : ∀ x ∈ S, r (x : T) = x) :
    ∀ z : Z, r (z : T) ∈ Z := by
  let F : Subfield Z := (Z.toSubfield.comap r.toRingHom).comap Z.val.toRingHom
  have hle : Subfield.closure (Set.range (algebraMap k Z) ∪ S) ≤ F := by
    rw [Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · show r ((algebraMap k Z c : Z) : T) ∈ Z
      have e : ((algebraMap k Z c : Z) : T) = algebraMap k T c := rfl
      rw [e, hk]; exact Z.algebraMap_mem _
    · show r (x : T) ∈ Z
      rw [hs x hx]; exact x.2
  intro z
  have : z ∈ F := hle (hS ▸ Subfield.mem_top z)
  exact this

def RingEquivRestrictIntermediateField (Z : IntermediateField k T) (r : T ≃+* T) (h : ∀ z : Z, r (z : T) ∈ Z)
    (h' : ∀ z : Z, r.symm (z : T) ∈ Z) : Z ≃+* Z where
  toFun z := ⟨r z, h z⟩
  invFun z := ⟨r.symm z, h' z⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp

theorem exists_kAut_restricting_of_fixes_generators (Z : IntermediateField k T) (S : Set Z)
    (hS : Subfield.closure (Set.range (algebraMap k Z) ∪ S) = ⊤) (r : T ≃+* T) (ω : k ≃+* k)
    (hk : ∀ c : k, r (algebraMap k T c) = algebraMap k T (ω c)) (hs : ∀ x ∈ S, r (x : T) = x) :
    ∃ s : ConstantPreservingAut₃ k Z, (∀ z : Z, ((s.σ z : Z) : T) = r z) ∧
      ∀ c : k, s.σ (algebraMap k Z c) = algebraMap k Z (ω c) := by
  have hk' : ∀ c : k, r.symm (algebraMap k T c) = algebraMap k T (ω.symm c) := by
    intro c
    apply r.injective
    rw [RingEquiv.apply_symm_apply, hk, RingEquiv.apply_symm_apply]
  have hs' : ∀ x ∈ S, r.symm (x : T) = x := by
    intro x hx
    apply r.injective
    rw [RingEquiv.apply_symm_apply, hs x hx]
  have h := map_mem_of_fixes_generators Z S hS r ω hk hs
  have h' := map_mem_of_fixes_generators Z S hS r.symm ω.symm hk' hs'
  let e := RingEquivRestrictIntermediateField Z r h h'
  have he : ∀ c : k, e (algebraMap k Z c) = algebraMap k Z (ω c) := by
    intro c; apply Subtype.ext; exact hk c
  have he' : ∀ c : k, e.symm (algebraMap k Z c) = algebraMap k Z (ω.symm c) := by
    intro c; apply Subtype.ext; exact hk' c
  exact ⟨⟨e, fun c => ⟨ω c, he c⟩, fun c => ⟨ω.symm c, he' c⟩⟩, fun z => rfl, he⟩

theorem ringHom_eq_of_eq_on_generators (Z : IntermediateField k T) (S : Set Z)
    (hS : Subfield.closure (Set.range (algebraMap k Z) ∪ S) = ⊤) (f g : Z →+* T)
    (hk : ∀ c : k, f (algebraMap k Z c) = g (algebraMap k Z c)) (hs : ∀ x ∈ S, f x = g x) :
    ∀ z, f z = g z := by
  have := RingHom.eq_of_eqOn_of_field_closure_eq_top hS (f := f) (g := g) (by
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · exact hs x hx)
  intro z; rw [this]

end A

end PadicSections.G.Mv
