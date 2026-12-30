import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.DefsKey
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

theorem Kills.of_bijective {R Γ₁ Γ₂ I₁ I₂ A₁ A₂ : Type} [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂]
    [Module R A₂] {Φ : Sys R Γ₁ I₁ A₁} {Ψ : Sys R Γ₂ I₂ A₂} {f : Φ.Ch →ₗ[R] Ψ.Ch} (hf : IsHom 0 f) (b : Function.Bijective f)
    {c : R} (k : Kills Φ c) : Kills Ψ c := by
  intro z hz
  obtain ⟨x, rfl⟩ := b.2 z
  have hx : DifferentialGrading.d x = 0 := b.1 (by rw [← hf.comm, hz, map_zero])
  obtain ⟨x', hx'⟩ := k x hx
  exact ⟨f x', by rw [hf.comm, hx', map_smul]⟩

theorem kills_rel_of_no_family {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {p N : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [NumberField K] (X : Side p K) (𝒮 : Submodule R (GA K N → V)) {A₁ A : Set (Pos K)}
    (none : ∀ I ∈ A \ A₁, ¬ IsFamily N I) (c : R) : Kills (X.rel 𝒮 A₁ A) c := by
  have al : ∀ s : List (SubspaceFlagVertex K N), X.alive A s ⊆ X.alive A₁ s := fun s a ha F hF => by
    rcases ha F hF with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · by_cases b : F = ⊥
      · exact .inl b
      by_cases t : F = ⊤
      · exact .inr (.inl t)
      refine .inr (.inr (by_contra fun n => none _ ⟨h, n⟩ ⟨Module.finrank K F, ?_, ?_, fun v => ⟨?_, X.card_pos F a⟩⟩))
      · exact Nat.pos_of_ne_zero fun z => b (Submodule.finrank_eq_zero.1 z)
      · simpa using Submodule.finrank_lt t
      · intro i hi
        simp only [Side.pos, Finset.mem_map] at hi
        obtain ⟨j, -, rfl⟩ := hi
        simp
  have zero : ∀ x : (X.rel 𝒮 A₁ A).Ch, x = 0 := fun x => by
    induction x using Sys.Ch.ind with
    | of s f hf => exact Sys.of_null (show f ∈ vanish R V (X.alive A s) from mem_vanish.2 fun y hy => mem_vanish.1 hf.2 y (al s hy))
    | add x y a b => rw [a, b, add_zero]
  intro z _
  exact ⟨0, by rw [zero z, smul_zero, map_zero]⟩

end ArtinAllFieldsProofs.StrataBlockAnnihilation
