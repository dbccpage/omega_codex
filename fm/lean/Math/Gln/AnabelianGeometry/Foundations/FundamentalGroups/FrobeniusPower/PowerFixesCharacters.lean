import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ} {G : Type} [Group G] [TopologicalSpace G]

def characterPullback (e : G ≃* G) (he : Continuous e) (χ : CgChar l (⊤ : Subgroup G)) :
    CgChar l (⊤ : Subgroup G) :=
  ⟨χ.1.comp (MonoidHom.mk' (fun g : (⊤ : Subgroup G) => (⟨e g, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)))
      (fun a b => by ext; simp)), by
    have hc : Continuous (fun g : (⊤ : Subgroup G) => (⟨e g, Subgroup.mem_top _⟩ : (⊤ : Subgroup G))) :=
      (he.comp continuous_subtype_val).subtype_mk _
    have : (((χ.1.comp (MonoidHom.mk' (fun g : (⊤ : Subgroup G) =>
        (⟨e g, Subgroup.mem_top _⟩ : (⊤ : Subgroup G))) (fun a b => by ext; simp))).ker :
          Subgroup (⊤ : Subgroup G)) : Set (⊤ : Subgroup G)) =
        (fun g : (⊤ : Subgroup G) => (⟨e g, Subgroup.mem_top _⟩ : (⊤ : Subgroup G))) ⁻¹'
          ((χ.1.ker : Subgroup (⊤ : Subgroup G)) : Set (⊤ : Subgroup G)) := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]
    exact hc.isOpen_preimage _ χ.2⟩

theorem characterPullback_apply (e : G ≃* G) (he : Continuous e) (χ : CgChar l (⊤ : Subgroup G))
    (g : G) : (characterPullback e he χ).1 ⟨g, Subgroup.mem_top _⟩ = χ.1 ⟨e g, Subgroup.mem_top _⟩ :=
  rfl

theorem characterPullback_inj (e : G ≃* G) (he : Continuous e) :
    Function.Injective (characterPullback (l := l) e he) := by
  intro χ χ' h
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨g, hg⟩
  have := congrArg (fun ψ : CgChar l (⊤ : Subgroup G) => ψ.1 ⟨e.symm g, Subgroup.mem_top _⟩) h
  simp only [characterPullback_apply, MulEquiv.apply_symm_apply] at this
  exact this

theorem characterPullback_iter (e : G ≃* G) (he : Continuous e) (n : ℕ) (χ : CgChar l (⊤ : Subgroup G))
    (g : G) : ((characterPullback e he)^[n] χ).1 ⟨g, Subgroup.mem_top _⟩ =
      χ.1 ⟨(⇑e)^[n] g, Subgroup.mem_top _⟩ := by
  induction n generalizing χ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, characterPullback_apply, Function.iterate_succ_apply']

theorem exists_pow_fixes_all_chars (e : G ≃* G) (he : Continuous e) (hfin : Finite (CgChar l (⊤ : Subgroup G))) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ (t : ℕ) (χ : CgChar l (⊤ : Subgroup G)) (g : G),
      χ.1 ⟨(⇑e)^[d * t] g, Subgroup.mem_top _⟩ = χ.1 ⟨g, Subgroup.mem_top _⟩ := by
  set P := characterPullback (l := l) e he
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => P^[n])
    (t := Set.univ) (fun _ => Set.mem_univ _) Set.finite_univ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hfix : ∀ χ, P^[c + 1] χ = χ := by
    intro χ
    apply (characterPullback_inj e he).iterate a
    have := congrFun heq χ
    rw [add_assoc, Function.iterate_add_apply] at this
    exact this.symm
  refine ⟨c + 1, by omega, fun t χ g => ?_⟩
  rw [← characterPullback_iter e he, Function.iterate_mul, Function.iterate_fixed (hfix χ)]

end G
end PadicSections

end
