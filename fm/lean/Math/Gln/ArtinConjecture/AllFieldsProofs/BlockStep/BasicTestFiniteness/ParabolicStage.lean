import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.StagewiseFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.ComparisonMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BasicTestFiniteness
open CategoryTheory ArtinAllFields.EF.Sh ArtinAllFields.Cx

section isog
variable {A : Type} [CommRing A]

theorem rankAt_isog {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y'} {u : A} (i : Isog u f) {j : ℤ} {r : ℕ}
    (h : ArtinAllFields.OperatorCalculus.RankAt (.id A) (𝟙 Y) j r) : ArtinAllFields.OperatorCalculus.RankAt (.id A) (u • 𝟙 Y') j r := by
  obtain ⟨g, -, e⟩ := i
  have h1 : ArtinAllFields.OperatorCalculus.RankAt (.id A) (g ≫ f) j r := by
    simpa using (h.postcomp f).precomp g
  have h2 : ArtinAllFields.OperatorCalculus.RankAt (.id A) (u • 𝟙 Y' - g ≫ f) j 0 :=
    ArtinAllFields.OperatorCalculus.Htpy.null (.id A) (⟨e.some.symm⟩ : ArtinAllFields.OperatorCalculus.Htpy (u • 𝟙 Y') (g ≫ f)) j
  simpa using h2.add h1

theorem rankAt_smul_iso {A' : Type} [CommRing A'] (x : A →+* A') {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ≅ Y') (a : A) {j : ℤ} {r : ℕ}
    (h : ArtinAllFields.OperatorCalculus.RankAt x (a • 𝟙 Y') j r) : ArtinAllFields.OperatorCalculus.RankAt x (a • 𝟙 Y) j r := by
  have k : a • 𝟙 Y = e.hom ≫ (a • 𝟙 Y') ≫ e.inv := by simp
  rw [k]
  exact (h.postcomp e.inv).precomp e.hom
end isog

section tower
variable {p : ℕ} {K : Type} [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)] {M : ℕ}

variable (R) in
abbrev compactIndTrivialTower (T : Set (Pl K)) (J : Subgroup (GA K M)) : Tower M K R :=
  fun i => one.obj ((compactInductionFunctor (R i.1) T J).obj (.trivial (R i.1) J (R i.1)))

theorem isTower_compactIndTrivialTower {T : Set (Pl K)} {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) : IsTower T (compactIndTrivialTower R T J) := by
  refine ⟨⟨0, fun i => ChartFlagComparison.within_one _⟩, fun i k => ?_⟩
  have : Module.Free (R i.1) (Rep.trivial (R i.1) J (R i.1)) := Module.Free.self (R i.1)
  exact ChartFlagComparison.isMod_one (hJ.isMod (W := .trivial (R i.1) J (R i.1)) (fun v => Filter.Eventually.of_forall fun g => rfl)) k

theorem isSlope_compactIndTrivialTower {T : Set (Pl K)} {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) : IsSlope p T (p ^ 0) (compactIndTrivialTower R T J) := by
  intro k
  refine ⟨J, hJ, fun b => ⟨1, fun i => ⟨.trivial (R i.1) J (R i.1), .trivial (R i.1) J (R i.1), 𝟙 _,
    Filter.Eventually.of_forall fun g => ⟨rfl, rfl⟩, ⟨LinearMap.pi fun _ => LinearMap.id, LinearMap.proj 0, 0, ?_⟩, ?_⟩⟩⟩
  · ext
    simp
  · by_cases hk : k = 0
    · subst hk
      refine ⟨(HomologicalComplex.singleObjXSelf _ 0 _).hom, (HomologicalComplex.singleObjXSelf _ 0 _).inv, 0, 0, ?_⟩
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
      simp
    · refine ⟨0, 0, 0, 0, ?_⟩
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_src _ _
end tower

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S}

theorem par_stage (ok : y.Ok) (nb : y.Numbered) {M : ℕ} {B : Blk N M D.K} (le : B.V ⊆ wild p _) {J : Subgroup (GA D.K M)}
    (hJ : IsCompactOpenSubgroupAt B.V J) :
    ∃ (c : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ j, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1)) (y.disc i ^ c • 𝟙 ((chains D.X (D.lev S i.2)
      (parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) ∅).obj ((compactInductionFunctor (R i.1) B.V J).obj (.trivial (R i.1) J (R i.1))))) j (r j) := by
  have tw := isTower_compactIndTrivialTower (R := R) hJ
  have sl := isSlope_compactIndTrivialTower (p := p) (R := R) hJ
  obtain ⟨k, r, h1⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.betti_stage D (𝒜 := ⊥) (Num.IsFin.blk (y := y) B _ 0 le tw sl) ok (.inl rfl)
  obtain ⟨c, h2⟩ := ChartFlagComparison.stage D ok (𝒜 := ⊥) (.inl rfl) le nb
  refine ⟨c, r, (h1.and h2).mono fun i ⟨hi1, cf, hcf⟩ j => ?_⟩
  have is := hcf (compactIndTrivialTower R B.V J i) 0 (ChartFlagComparison.within_one _) (tw.mod i)
  have h0 := hi1 j
  simp only [pow_zero, Nat.cast_one, one_pow, one_smul] at h0
  have h := rankAt_isog is h0
  let V := (compactInductionFunctor (R i.1) B.V J).obj (.trivial (R i.1) J (R i.1))
  let Φ := chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (∅ : Set (Pos D.K))
  let P := par D.X (D.lev S i.2) (D.stageCharacter₂ y i) B
  obtain ⟨e3, -⟩ := ExactFreeChains.chains_ind (A := ∅) (𝔅 := parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) D.X (ExactFreeChains.off_par D.X (D.stageCharacter₂ y i) B) (.inl rfl)
  have e1 := (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).app V
  let e := (e3.app V).symm ≪≫ (totOne Φ).app (P.obj V) ≪≫ (tot Φ).mapIso e1.symm
  exact rankAt_smul_iso _ e _ h

end ArtinAllFieldsProofs.BasicTestFiniteness
