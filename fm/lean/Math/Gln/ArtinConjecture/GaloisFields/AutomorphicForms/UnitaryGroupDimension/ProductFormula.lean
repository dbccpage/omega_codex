import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.LocalData
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent

section cnt
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {S : Finset (AutomorphyLiftingStatement.Pl k)}
  {F : Frame (2 * n + 1) B (UnitaryLift.cA k) S} {κ : Type} [Fintype κ] [DecidableEq κ]
  {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → κ → ℂ)} (D : Dat F κ π)

theorem Dat.countV (H : FrameFacts F) (hR : SymplecticTransfer.Irred (RightTranslationRepresentation₃ π D.hinv).π) (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation (RightTranslationRepresentation₃ π D.hinv) ⊤)
    [FiniteDimensional ℂ (UnitaryBaseChange.fx (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q))] (ne : UnitaryBaseChange.fx (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) ≠ ⊥)
    (Eθ : Submodule ℂ (D.σ D.w₁).Y) (hE : Eθ ≤ UnitaryBaseChange.fx (D.σ D.w₁) D.Jv₁)
    (hfinI : ∀ p (hc : AutomorphyLiftingStatement.conjPlace k p = p), UnitaryBaseChange.fx (D.σI p) ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) p).comap (iI D.Z hc)) ≠ ⊥ →
      Module.finrank ℂ (UnitaryBaseChange.fx (D.σI p) ((F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) p).comap (iI D.Z hc))) = 1) :
    Module.finrank ℂ (UnitaryBaseChange.fx (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) ⊓ up (RightTranslationRepresentation₃ π D.hinv) (D.L1 H).i Eθ :
      Submodule ℂ (RightTranslationRepresentation₃ π D.hinv).Y) =
      Module.finrank ℂ Eθ * ∏ p ∈ S.filter (fun p => rep D.w₁ p = p), D.dS p := by
  set L := D.LocalComponentAt H
  set Sf := S.filter (fun p => rep D.w₁ p = p)
  have w1S : D.w₁ ∉ Sf.toList := fun h => D.h₁ (Finset.mem_filter.1 (Finset.mem_toList.1 h)).1
  have nd : (D.w₁ :: Sf.toList).Nodup := List.nodup_cons.2 ⟨w1S, Finset.nodup_toList _⟩
  have hL1 : ∀ p, p = D.w₁ → L p = D.L1 H := fun p h => h ▸ D.localComponentAt_firstPlace H
  let Df : ∀ p, Submodule ℂ (L p).σ.Y := fun p =>
    if h : p = D.w₁ then castSubspace (hL1 p h) (Eθ : Submodule ℂ (D.L1 H).σ.Y) else UnitaryBaseChange.fx (L p).σ (L p).Jv
  have Df1 : Df D.w₁ = castSubspace (hL1 D.w₁ rfl) (Eθ : Submodule ℂ (D.L1 H).σ.Y) := dif_pos rfl
  have Dfo : ∀ p, p ≠ D.w₁ → Df p = UnitaryBaseChange.fx (L p).σ (L p).Jv := fun p h => dif_neg h
  have c1 := cast_D (hL1 D.w₁ rfl) (Eθ : Submodule ℂ (D.L1 H).σ.Y)
  have key := count L ((D.auxiliaryObject₂ H).ec H) hR irr ((D.auxiliaryObject₂ H).dec H D.T₁ D.Q) ne (D.w₁ :: Sf.toList) nd Df
    (fun p hp => by
      by_cases h : p = D.w₁
      · subst h; rw [Df1]; exact c1.2.1 hE
      · rw [Dfo p h])
    (fun p hp => D.fr_other H (fun e => hp (e ▸ List.mem_cons_self)) (fun ⟨a, b⟩ => hp
      (List.mem_cons_of_mem _ (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨a, b⟩))))
      (hfinI p))
    (UnitaryBaseChange.fx (RightTranslationRepresentation₃ π D.hinv) (Jof F D.T₁ D.Q) ⊓ up (RightTranslationRepresentation₃ π D.hinv) (D.L1 H).i Eθ) (fun y => by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun p hp => ?_⟩
        by_cases h : p = D.w₁
        · subst h; rw [Df1, c1.2.2]; exact h2
        · rw [Dfo p h]
          obtain ⟨Λ, Lf⟩ := lift (M := RightTranslationRepresentation₃ π D.hinv) (i := (L p).i) (L p).sch
          exact Lf.mem_isotypic_fixed_of_fixed (L p).placeCondition₂ (by rw [(L p).top irr]; trivial) h1
      · rintro ⟨h1, h2⟩
        have := h2 D.w₁ List.mem_cons_self
        rw [Df1, c1.2.2] at this
        exact ⟨h1, this⟩)
  rw [key, List.map_cons, List.prod_cons, Df1, c1.1]
  congr 1
  rw [← Finset.prod_map_toList]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hpS := Finset.mem_filter.1 (Finset.mem_toList.1 hp)
  rw [Dfo p (fun e => w1S (e ▸ hp))]
  exact D.fr_S H hpS.1 hpS.2

end cnt
end ArtinGaloisProofs.UnitaryFormDimension
