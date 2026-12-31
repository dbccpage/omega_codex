import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.ParabolicInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteTypeStageLemmas.WildCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.FiniteTypeTowerStage
open CategoryTheory MonoidalCategory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.Op.BlockPoles _root_.ArtinAllFields.Cx
open IsLocalRing

variable {p N u : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] {y : Datum N (StageRingProduct (TruncatedStageRing Λ)) S} {V : Tower N D.K (TruncatedStageRing Λ)}

theorem isFP_stage (h : D.IsFin y u V) (ok : y.Ok) : ∃ b : ℕ, ∀ e : ℕ, IsFiniteTypeUpTo p ((u : ℕ) : TruncatedStageRing Λ e) b (V (e, 0)) := by
  obtain ⟨⟨b, hb⟩, hmod⟩ := h.isTower ok
  refine ⟨b, fun e => ?_⟩
  have : IsSt p (TruncatedStageRing Λ e) := ok.ring e
  have : IsNoetherianRing (TruncatedStageRing Λ e) := inferInstanceAs (IsNoetherianRing (Λ ⧸ _))
  have sm := ArtinAllFieldsProofs.WildCharacterLocallyConstant.isLocallyConstant_wild_characters₂ D ok (e, 0)
  refine ⟨hb (e, 0), hmod (e, 0), fun k => ?_⟩
  cases h with
  | ord =>
    rcases eq_or_ne k 0 with rfl | hk
    · refine ⟨_, thick_ps D.X sm, (HomologicalComplex.singleObjXSelf _ _ _).hom,
        (HomologicalComplex.singleObjXSelf _ _ _).inv, 0, 0, ?_⟩
      rw [Nat.cast_one, one_smul, Limits.zero_comp, Limits.comp_zero, add_zero, add_zero]
      exact (Iso.hom_inv_id _).symm
    · exact ⟨_, thick_ps D.X sm, 0, 0, 0, 0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_src _ _⟩
  | blk B π c le tw sl =>
    obtain ⟨J, co, hJ⟩ := sl k
    obtain ⟨n, hn⟩ := (ok.ring e).nil
    obtain ⟨r, hr⟩ := hJ n
    obtain ⟨W, W', κ, loc, ⟨s, t, e', hκ⟩, f, g, a, a', eq⟩ := hr (e, 0)
    obtain ⟨W'', κ', ι, hfac, hsm, hfin⟩ := ArtinAllFieldsProofs.WildCharacterLocallyConstant.factor κ (loc.mono fun _ h => h.2)
      (m := p ^ n) (by rw [Nat.cast_pow]; exact hn) s t e' hκ
    let P := par D.X (wild p D.K) (D.stageCharacter₂ y (e, 0)) B
    refine ⟨_, thick_par D.X sm le co W'' hsm, P.map (f ≫ (compactInductionFunctor _ B.V J).map κ'), P.map ((compactInductionFunctor _ B.V J).map ι ≫ g),
      P.map a, P.map a', ?_⟩
    have key : p ^ c • 𝟙 ((π (e, 0)).X k) = (f ≫ (compactInductionFunctor _ B.V J).map κ') ≫ ((compactInductionFunctor _ B.V J).map ι ≫ g) +
        a ≫ (π (e, 0)).d (k - 1) k + (π (e, 0)).d k (k + 1) ≫ a' := by
      rw [eq, ← hfac, (compactInductionFunctor _ B.V J).map_comp κ' ι]
      simp only [Category.assoc]
    have key2 := congrArg P.map key
    rw [Functor.map_nsmul, P.map_id, P.map_add, P.map_add, P.map_comp (f ≫ _) _, P.map_comp a _, P.map_comp _ a'] at key2
    rw [Nat.cast_smul_eq_nsmul]
    exact key2

end ArtinAllFieldsProofs.FiniteTypeTowerStage
