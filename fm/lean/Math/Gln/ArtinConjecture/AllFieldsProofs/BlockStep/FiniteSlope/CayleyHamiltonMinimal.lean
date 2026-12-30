import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.OperatorCalculus IsLocalRing Polynomial HomologicalComplex

def evAt {R : Type} [CommRing R] (Y : ArtinAllFields.OperatorCalculus.Cx R) (m : ℤ) : End Y →ₐ[R] Module.End R (Y.X m) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (f.f m).hom
      map_add' := fun f g => by
        change (((f : Y ⟶ Y) + g).f m).hom = (f.f m).hom + (g.f m).hom
        rw [HomologicalComplex.add_f_apply, ModuleCat.hom_add]
      map_smul' := fun c f => by
        change ((c • (f : Y ⟶ Y)).f m).hom = c • (f.f m).hom
        rw [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul] }
    (by simp [End.one_def]; rfl) (fun f g => by simp [End.mul_def, Module.End.mul_eq_comp])

theorem evAt_apply {R : Type} [CommRing R] (Y : ArtinAllFields.OperatorCalculus.Cx R) (m : ℤ) (f : End Y) : evAt Y m f = (f.f m).hom := rfl

theorem local_poly {R L : Type} [CommRing R] [IsLocalRing R] [Field L] (k : R →+* L)
    (hk : maximalIdeal R ≤ RingHom.ker k) {Y : ArtinAllFields.OperatorCalculus.Cx R} {u : R} {r : ℤ → ℕ} (be : ArtinAllFields.EF.Sh.Betti u Y r)
    (un : IsUnit u) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) (f : End Y)
    (z : ∀ j, homologyMap ((ArtinAllFields.OperatorCalculus.tens k).cx.map f) j = 0) (D : Finset ℤ) :
    ∃ (χ : R[X]) (n : ℕ), χ.map k = Polynomial.X ^ n ∧ ∀ m ∈ D, RankAt (RingHom.id R) (aeval f χ : End Y) m 0 := by
  obtain ⟨P, fr, min, ⟨e⟩⟩ := ArtinAllFields.EF.Sh.Betti.exists_minimal be un bd
  let t : End P := e.hom ≫ (f : Y ⟶ Y) ≫ e.inv
  let := k.toAlgebra
  have zt (j : ℤ) : homologyMap ((ArtinAllFields.OperatorCalculus.tens k).cx.map t) j = 0 := by
    simp only [t, Functor.map_comp, homologyMap_comp, z, Limits.zero_comp, Limits.comp_zero]
  have d0 (a b : ℤ) : ((ArtinAllFields.OperatorCalculus.tens k).cx.obj P).d a b = 0 :=
    ModuleCat.hom_ext (ArtinAllFields.OperatorCalculus.Mod.baseChange_zero hk (min a b))
  have bc (m : ℤ) : (t.f m).hom.baseChange L = 0 := by
    obtain ⟨q, -, ex, nq⟩ := ArtinAllFields.EF.Sh.OperatorProjectors.exists_cls m _ (d0 m _)
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, hx⟩ := (ex _).1 ((nq ((ArtinAllFields.OperatorCalculus.tens k).cx.map t) y).trans (by rw [zt]; rfl))
    rw [d0] at hx
    exact hx.symm
  have (m : ℤ) : Module.Free R (P.X m) := (fr m).1
  have (m : ℤ) : Module.Finite R (P.X m) := (fr m).2.1
  have cp (m : ℤ) : (t.f m).hom.charpoly.map k = Polynomial.X ^ Module.finrank L (TensorProduct R L (P.X m)) := by
    have := (fr m).1
    have := (fr m).2.1
    have := LinearMap.charpoly_baseChange (t.f m).hom L
    rw [bc, LinearMap.charpoly_zero] at this
    exact this.symm
  let χ : R[X] := ∏ m ∈ D, (t.f m).hom.charpoly
  refine ⟨χ, ∑ m ∈ D, Module.finrank L (TensorProduct R L (P.X m)), ?_, fun m hm => ?_⟩
  · simp only [χ, Polynomial.map_prod, cp, Finset.prod_pow_eq_pow_sum]
  have G0 : ((aeval t χ : End P).f m).hom = 0 := by
    have := (fr m).1
    have := (fr m).2.1
    rw [← evAt_apply, ← Polynomial.aeval_algHom_apply, evAt_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (Finset.dvd_prod_of_mem _ hm) (LinearMap.aeval_self_charpoly _)
  let iso := HomotopyCategory.isoOfHomotopyEquiv e
  let ρ : ArtinAllFields.OperatorCalculus.Mod.HomotopyEnd P →ₐ[R] ArtinAllFields.OperatorCalculus.Mod.HomotopyEnd Y := .ofLinearMap (Linear.homCongr R iso iso).toLinearMap
    (show (iso.inv ≫ 𝟙 _) ≫ iso.hom = 𝟙 _ by simp)
    fun (x y : (ArtinAllFields.OperatorCalculus.Mod.ho R).obj P ⟶ (ArtinAllFields.OperatorCalculus.Mod.ho R).obj P) =>
      show (iso.inv ≫ y ≫ x) ≫ iso.hom = ((iso.inv ≫ y) ≫ iso.hom) ≫ (iso.inv ≫ x) ≫ iso.hom by simp
  have h1 : (ArtinAllFields.OperatorCalculus.Mod.ho R).map e.inv ≫ (ArtinAllFields.OperatorCalculus.Mod.ho R).map e.hom = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]; exact HomotopyCategory.eq_of_homotopy _ _ e.homotopyInvHomId
  have hρ (g : End P) : ρ (ArtinAllFields.OperatorCalculus.Mod.cl (g : P ⟶ P)) = ArtinAllFields.OperatorCalculus.Mod.cl (e.inv ≫ (g : P ⟶ P) ≫ e.hom) := by
    change (iso.inv ≫ (ArtinAllFields.OperatorCalculus.Mod.ho R).map g) ≫ iso.hom = (ArtinAllFields.OperatorCalculus.Mod.ho R).map (e.inv ≫ (g : P ⟶ P) ≫ e.hom)
    simp only [Functor.map_comp, Category.assoc]; rfl
  have hft : ρ (ArtinAllFields.OperatorCalculus.Mod.cl (t : P ⟶ P)) = ArtinAllFields.OperatorCalculus.Mod.cl (f : Y ⟶ Y) := by
    rw [hρ]
    change (ArtinAllFields.OperatorCalculus.Mod.ho R).map (e.inv ≫ (e.hom ≫ (f : Y ⟶ Y) ≫ e.inv) ≫ e.hom) = (ArtinAllFields.OperatorCalculus.Mod.ho R).map f
    simp only [Functor.map_comp, Category.assoc, reassoc_of% h1, h1, Category.comp_id]
  have hcl : ArtinAllFields.OperatorCalculus.Mod.cl (aeval f χ : Y ⟶ Y) = ArtinAllFields.OperatorCalculus.Mod.cl (e.inv ≫ (aeval t χ : P ⟶ P) ≫ e.hom) := by
    have a1 : ArtinAllFields.OperatorCalculus.Mod.cl (aeval f χ : Y ⟶ Y) = aeval (ArtinAllFields.OperatorCalculus.Mod.cl (f : Y ⟶ Y)) χ :=
      (Polynomial.aeval_algHom_apply ArtinAllFields.OperatorCalculus.Mod.clHom f χ).symm
    have a2 : ArtinAllFields.OperatorCalculus.Mod.cl (aeval t χ : P ⟶ P) = aeval (ArtinAllFields.OperatorCalculus.Mod.cl (t : P ⟶ P)) χ :=
      (Polynomial.aeval_algHom_apply ArtinAllFields.OperatorCalculus.Mod.clHom t χ).symm
    rw [← hρ, a1, a2, ← Polynomial.aeval_algHom_apply ρ, hft]
  have g' : RankAt (RingHom.id R) (e.inv ≫ (aeval t χ : P ⟶ P) ≫ e.hom) m 0 := by
    have : RankAt (RingHom.id R) (aeval t χ : P ⟶ P) m 0 :=
      ArtinAllFields.EF.Sh.AutomorphicLocus.rank_zero.2 ⟨0, 0, fun y => by simp [G0]⟩
    exact (this.postcomp e.hom).precomp e.inv
  exact ArtinAllFields.OperatorCalculus.Mod.rk_cl.1 (hcl ▸ ArtinAllFields.OperatorCalculus.Mod.rk_cl.2 g')

end ArtinAllFieldsProofs.FiniteSlopeHomology
