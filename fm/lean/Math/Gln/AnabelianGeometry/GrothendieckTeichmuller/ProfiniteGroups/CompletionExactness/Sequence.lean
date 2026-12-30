import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

def PermRepresentationProduct (K : Type) [Group K] (n : ℕ) :
    K →* ((K →* Equiv.Perm (Fin n)) → Equiv.Perm (Fin n)) :=
  MonoidHom.pi (fun ρ => ρ)

theorem mem_ker_permRepresentationProduct_iff (K : Type) [Group K] (n : ℕ) (x : K) :
    x ∈ (PermRepresentationProduct K n).ker ↔ ∀ ρ : K →* Equiv.Perm (Fin n), ρ x = 1 := by
  rw [MonoidHom.mem_ker, funext_iff]
  rfl

theorem finite_monoidHom_of_fg (K : Type) [Group K] (hK : Group.FG K) (P : Type) [Group P] [Finite P] :
    Finite (K →* P) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hK
  have : Finite S := hSf.to_subtype
  refine Finite.of_injective (fun f : K →* P => fun s : S => f s) ?_
  intro f g hfg
  apply MonoidHom.eq_of_eqOn_dense hS
  intro s hs
  exact congrFun hfg ⟨s, hs⟩

theorem p1_seq : CofinalInvariantSequence := by
  intro K _ hK
  refine ⟨fun n => (PermRepresentationProduct K n).ker, ?_, ?_, ?_⟩
  · intro n
    have : Finite (K →* Equiv.Perm (Fin n)) := finite_monoidHom_of_fg K hK _
    exact ⟨Subgroup.finiteIndex_ker _, inferInstance⟩
  · intro φ n
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (PermRepresentationProduct K n).ker at hx
    change φ x ∈ (PermRepresentationProduct K n).ker
    rw [mem_ker_permRepresentationProduct_iff] at hx ⊢
    intro ρ
    exact hx (ρ.comp φ)
  · intro H hH
    have : Finite (K ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    let e : K ⧸ H ≃ Fin (Nat.card (K ⧸ H)) := Finite.equivFin _
    refine ⟨Nat.card (K ⧸ H), ?_⟩
    intro x hx
    rw [mem_ker_permRepresentationProduct_iff] at hx
    have h1 := hx ((e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom K (K ⧸ H)))
    have h2 : MulAction.toPermHom K (K ⧸ H) x = 1 :=
      e.permCongrHom.injective (by rw [map_one]; exact h1)
    have h3 : x • ((1 : K) : K ⧸ H) = ((1 : K) : K ⧸ H) := by
      have := congrArg (fun σ : Equiv.Perm (K ⧸ H) => σ ((1 : K) : K ⧸ H)) h2
      simpa using this
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at h3
    simpa using h3

end P1
end PadicSections.GrothendieckTeichmullerTheory
