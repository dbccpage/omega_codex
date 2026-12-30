import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem frob_zero {D : Setting p} {F' : LimitField p} {Q : Set (Place p)} {γ : 𝔾 p → ℤ_[p]}
    (hγ : Anti D F'.toSubgroup Q γ) {u : Place p} {φ : 𝔾 p} (hφ : u.IsFrob ((F' ⊓ D.E.E : LimitField p) : Subgroup (𝔾 p)) φ)
    (hI : ∀ x ∈ u.I, x ∈ F' → x ∈ D.E.E → γ x = 0) (h0 : γ φ = 0) :
    ∀ x ∈ u.D, x ∈ F' → x ∈ D.E.E → γ x = 0 := by
  let S : Subgroup (𝔾 p) := F'.toSubgroup ⊓ D.E.E.toSubgroup
  have h1 : γ 1 = 0 := by
    have := hγ.add 1 (one_mem S) 1 (one_mem S)
    simp only [mul_one] at this
    simpa using this
  let H : Subgroup (𝔾 p) :=
    { carrier := {x | x ∈ S ∧ γ x = 0}
      one_mem' := ⟨one_mem S, h1⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hγ.add a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hγ.add a ha.1 a⁻¹ (inv_mem ha.1)
        rw [mul_inv_cancel, h1, ha.2, zero_add] at this
        exact this.symm⟩ }
  have hS : IsClosed (S : Set (𝔾 p)) :=
    Subgroup.isClosed_of_isOpen S (F' ⊓ D.E.E).isOpen
  have hH : IsClosed (H : Set (𝔾 p)) := hγ.cont.preimage_isClosed_of_isClosed hS isClosed_singleton
  have memK : ∀ x, x ∈ ((F' ⊓ D.E.E : LimitField p) : Subgroup (𝔾 p)) ↔ x ∈ F' ∧ x ∈ D.E.E := fun x => Iff.rfl
  have le := Place.IsFrob.D_le (K := F' ⊓ D.E.E) hφ (H := H) hH
    (fun x hx => ⟨(memK x).1 (Subgroup.mem_inf.1 hx).2,
      hI x (Subgroup.mem_inf.1 hx).1 ((memK x).1 (Subgroup.mem_inf.1 hx).2).1 ((memK x).1 (Subgroup.mem_inf.1 hx).2).2⟩)
    ⟨(memK φ).1 hφ.1, h0⟩
  exact fun x hx hF hE => (le (Subgroup.mem_inf.2 ⟨hx, (memK x).2 ⟨hF, hE⟩⟩)).2

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
