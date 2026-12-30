import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.DepthOne

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Clifford

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}

theorem ArtinSystem.exists_contains {X : Level p g 1 G} (Θ : ArtinSystem p X) {i : Θ.index}
    (hi : ¬ (Θ.type i).IsTrivialOn X.kernel) : ∃ χ : X.kernel →* PadicAlgCl p,
      IsOpen (χ.ker : Set X.kernel) ∧ χ ≠ 1 ∧ (Θ.type i).Contains χ := by
  obtain ⟨χ, ho, hχ⟩ := exists_kernelCharacter Θ i
  exact ⟨χ, ho, mt (eq_one_iff_isTrivialOn Θ hχ).1 hi, contains_of_eq Θ hχ⟩

namespace Forms

theorem inductionStep {X : Level p g k G} (h : Standing ρ X) : InductionStep X where
  finite Θ _ _ := Θ.finite_isTrivialOn
  character Θ R N _ hN := by
    obtain ⟨n, r, h1, hr⟩ := (isCharacter_inducedFamily Θ R hN).exists_rep
    let ι : X.group →ₜ* (⊤ : Subgroup X.group) :=
      ⟨.mk' (⟨·, trivial⟩) fun _ _ => rfl, continuous_id.subtype_mk _⟩
    exact ⟨n, r.comp ι, fun x => h1 ⟨x, trivial⟩, fun e => hr ⟨e, trivial⟩⟩
  invariants Θ R N' N _ _ hN' hle hN := funext fun e => by
    have := compactSpace_of_isOpenIn (hN'.mono hle hN)
    rw [(isClassFunction_inducedFamily Θ R hN').eigenspaceTrace_eq (hN'.of_le hle hN) fun _ _ => rfl]
    simp only [MonoidHom.one_apply, one_mul, mean_inducedFamily Θ R hN' hle hN]
  deck Θ R hR h1 _ _ hN _ hx := eq_deckCharacter_iff.1
    (inducedFamily_eq_deckCharacter Θ R hN (one_le_two.trans h.genus) hR h1 hx)
  irreducible Θ R U _ _ hχ hV _ := not_isReducible Θ R U.isOpenIn hχ hV

theorem decompositionStep {X : Level p g k G} (h : Standing ρ X) : DecompositionStep ρ X where
  exists_system hG := (exists_system (fun _ => True) fun _ _ hr =>
    (exists_extends_of_tate hG hr).imp fun _ => .intro trivial).nonempty
  exists_components Θ _ hV := exists_components hV (one_le_two.trans h.genus) Θ

theorem determinantStep {X : Level p g 1 G} (h : Standing ρ X) : DeterminantStep ρ X := fun _ hV =>
  ⟨exists_hasDeterminants (one_le_two.trans h.genus) hV,
    fun ⟨Θ, _, hΘ, _, hR, hV⟩ => isUnimodular_of_hasDeterminants Θ hΘ hR hV⟩

end Forms

end MainClauses.AnabelianReciprocity.Tower
