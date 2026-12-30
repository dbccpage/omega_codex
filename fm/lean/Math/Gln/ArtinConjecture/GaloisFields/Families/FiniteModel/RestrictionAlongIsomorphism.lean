import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.SemilinearCochains
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.RestrictionOfScalars
set_option autoImplicit false
open CategoryTheory
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.MatchesRestrictScalars
open ArtinGalois.Fam
variable {S R : Type} [CommRing S] [CommRing R] (e : S ≃+* R)

abbrev RestrictScalarsModules : ModuleCat.{0} R ⥤ ModuleCat.{0} S := ModuleCat.restrictScalars (e : S →+* R)
abbrev RestrictScalarsComplexes : CochainComplex (ModuleCat.{0} R) ℕ ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
  (RestrictScalarsModules e).mapHomologicalComplex (ComplexShape.up ℕ)

instance : (RestrictScalarsModules e).IsEquivalence := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).isEquivalence_functor

variable {e}
variable {X X' : CochainComplex (ModuleCat.{0} R) ℕ}

def pre {M N : ModuleCat.{0} R} (g : (RestrictScalarsModules e).obj M ⟶ (RestrictScalarsModules e).obj N) : M ⟶ N := (RestrictScalarsModules e).preimage g

theorem map_pre {M N : ModuleCat.{0} R} (g : (RestrictScalarsModules e).obj M ⟶ (RestrictScalarsModules e).obj N) : (RestrictScalarsModules e).map (pre g) = g :=
  (RestrictScalarsModules e).map_preimage g

def homOfRestrictScalars (g : (RestrictScalarsComplexes e).obj X ⟶ (RestrictScalarsComplexes e).obj X') : X ⟶ X' where
  f i := pre (e := e) (g.f i)
  comm' i j hij := (RestrictScalarsModules e).map_injective (by
    simp only [Functor.map_comp]; erw [map_pre, map_pre]; exact g.comm i j)

theorem restrictScalars_map_unrs (g : (RestrictScalarsComplexes e).obj X ⟶ (RestrictScalarsComplexes e).obj X') : (RestrictScalarsComplexes e).map (homOfRestrictScalars g) = g := by
  ext i : 1
  exact map_pre (g.f i)

def homotopyUnrestrict {φ ψ : X ⟶ X'} (H : Homotopy ((RestrictScalarsComplexes e).map φ) ((RestrictScalarsComplexes e).map ψ)) : Homotopy φ ψ where
  hom i j := pre (e := e) (H.hom i j)
  zero i j hij := (RestrictScalarsModules e).map_injective (by erw [map_pre, Functor.map_zero]; exact H.zero i j hij)
  comm i := (RestrictScalarsModules e).map_injective (by
    have := H.comm i
    simp only [dNext, prevD, AddMonoidHom.mk'_apply, Functor.map_add, Functor.map_comp] at this ⊢
    erw [map_pre, map_pre]
    exact this)

variable (e) in
def mIso (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) :
    HomologicalComplex.homology ((RestrictScalarsComplexes e).obj X) i ≅ (RestrictScalarsModules e).obj (X.homology i) :=
  (X.sc i).mapHomologyIso (RestrictScalarsModules e)

theorem mIso_nat (u' : X ⟶ X') (i : ℕ) :
    homologyMap ((RestrictScalarsComplexes e).map u') i ≫ (mIso e X' i).hom = (mIso e X i).hom ≫ (RestrictScalarsModules e).map (homologyMap u' i) :=
  ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor _ _ i).map u') (RestrictScalarsModules e)

def hIso {Y : CochainComplex (ModuleCat.{0} S) ℕ} (a : Y ≅ (RestrictScalarsComplexes e).obj X) (i : ℕ) :
    Y.homology i ≅ (RestrictScalarsModules e).obj (X.homology i) :=
  HomologicalComplex.homologyMapIso a i ≪≫ mIso e X i

theorem hIso_nat {Y Y' : CochainComplex (ModuleCat.{0} S) ℕ} (a : Y ≅ (RestrictScalarsComplexes e).obj X) (a' : Y' ≅ (RestrictScalarsComplexes e).obj X')
    (u : Y ⟶ Y') (u' : X ⟶ X') (h : u ≫ a'.hom = a.hom ≫ (RestrictScalarsComplexes e).map u') (i : ℕ) :
    homologyMap u i ≫ (hIso a' i).hom = (hIso a i).hom ≫ (RestrictScalarsModules e).map (homologyMap u' i) := by
  simp only [hIso, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_comp, Category.assoc,
    Category.assoc, mIso_nat]

theorem mem_fittingParts_iff_of_intertwines {M : Type} [AddCommGroup M] [Module S M] {M' : Type} [AddCommGroup M'] [Module R M'] (u : M →ₗ[S] M)
    (u' : M' →ₗ[R] M') (Φ : M ≃+ M') (h : ∀ x, Φ (u x) = u' (Φ x)) (x : M) :
    (x ∈ fittingInvertiblePart u ↔ Φ x ∈ fittingInvertiblePart u') ∧ (x ∈ fittingNilpotentPart u ↔ Φ x ∈ fittingNilpotentPart u') := by
  have hk : ∀ (k : ℕ) (y : M), Φ ((u ^ k) y) = (u' ^ k) (Φ y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [pow_succ, pow_succ]; exact (ih (u y)).trans (congrArg _ (h y))
  have m1 : Monotone fun k : ℕ => LinearMap.ker (u ^ k) := fun a b hab y hy => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
    simp only [LinearMap.mem_ker] at hy ⊢
    rw [pow_add, Module.End.mul_apply, hy, map_zero]
  have m2 : Monotone fun k : ℕ => LinearMap.ker (u' ^ k) := fun a b hab y hy => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
    simp only [LinearMap.mem_ker] at hy ⊢
    rw [pow_add, Module.End.mul_apply, hy, map_zero]
  constructor
  · simp only [fittingInvertiblePart, Submodule.mem_iInf, LinearMap.mem_range]
    refine forall_congr' fun k => ⟨fun ⟨y, hy⟩ => ⟨Φ y, by rw [← hk, hy]⟩, fun ⟨y, hy⟩ => ⟨Φ.symm y, Φ.injective ?_⟩⟩
    rw [hk, Φ.apply_symm_apply, hy]
  · simp only [fittingNilpotentPart, Submodule.mem_iSup_of_directed _ m1.directed_le, Submodule.mem_iSup_of_directed _ m2.directed_le,
      LinearMap.mem_ker]
    refine exists_congr fun k => ?_
    rw [← hk, map_eq_zero_iff _ Φ.injective]

def hEq {Y : CochainComplex (ModuleCat.{0} S) ℕ} (a : Y ≅ (RestrictScalarsComplexes e).obj X) (i : ℕ) : Y.homology i ≃+ X.homology i :=
  (hIso a i).toLinearEquiv.toAddEquiv

theorem hEq_nat {Y Y' : CochainComplex (ModuleCat.{0} S) ℕ} (a : Y ≅ (RestrictScalarsComplexes e).obj X) (a' : Y' ≅ (RestrictScalarsComplexes e).obj X')
    (u : Y ⟶ Y') (u' : X ⟶ X') (h : u ≫ a'.hom = a.hom ≫ (RestrictScalarsComplexes e).map u') (i : ℕ) (x : Y.homology i) :
    hEq a' i ((homologyMap u i).hom x) = (homologyMap u' i).hom (hEq a i x) :=
  congrArg (fun w => w.hom x) (hIso_nat a a' u u' h i)

theorem matches_restrictScalars {P X : CochainComplex (ModuleCat.{0} S) ℕ} {P' Y : CochainComplex (ModuleCat.{0} R) ℕ}
    (aP : P ≅ (RestrictScalarsComplexes e).obj P') (aX : X ≅ (RestrictScalarsComplexes e).obj Y) {ι κ τ : Type} {U : ι → (X ⟶ X)} {N : κ → (X ⟶ X)}
    {U' : ι → (Y ⟶ Y)} {N' : κ → (Y ⟶ Y)} {opP : τ → (P ⟶ P)} {opX : τ → (X ⟶ X)} {opP' : τ → (P' ⟶ P')}
    {opX' : τ → (Y ⟶ Y)} (hU : ∀ j, U j ≫ aX.hom = aX.hom ≫ (RestrictScalarsComplexes e).map (U' j))
    (hN : ∀ j, N j ≫ aX.hom = aX.hom ≫ (RestrictScalarsComplexes e).map (N' j))
    (hP : ∀ t, opP t ≫ aP.hom = aP.hom ≫ (RestrictScalarsComplexes e).map (opP' t))
    (hX : ∀ t, opX t ≫ aX.hom = aX.hom ≫ (RestrictScalarsComplexes e).map (opX' t))
    (hM : Matches P X ι κ U N τ opP opX) : Matches P' Y ι κ U' N' τ opP' opX' := by
  obtain ⟨f, hf, hh⟩ := hM
  set f' : P' ⟶ Y := homOfRestrictScalars (aP.inv ≫ f ≫ aX.hom) with hf'
  have hF : f ≫ aX.hom = aP.hom ≫ (RestrictScalarsComplexes e).map f' := by rw [hf', restrictScalars_map_unrs, Iso.hom_inv_id_assoc]
  refine ⟨f', fun i => ?_, fun t => ?_⟩
  · have hn := hEq_nat aP aX f f' hF i
    refine ⟨fun x y hxy => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (hEq aP i).surjective x
      obtain ⟨y, rfl⟩ := (hEq aP i).surjective y
      rw [← hn, ← hn] at hxy
      exact congrArg _ ((hf i).1 ((hEq aX i).injective hxy))
    · have hp : ∀ x, x ∈ InvertibleNilpotentSummand X ι κ U N i ↔ hEq aX i x ∈ InvertibleNilpotentSummand Y ι κ U' N' i := fun x => by
        simp only [InvertibleNilpotentSummand, Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr (forall_congr' fun j => (mem_fittingParts_iff_of_intertwines _ _ (hEq aX i) (hEq_nat aX aX _ _ (hU j) i) x).1)
          (forall_congr' fun j => (mem_fittingParts_iff_of_intertwines _ _ (hEq aX i) (hEq_nat aX aX _ _ (hN j) i) x).2)
      ext y
      obtain ⟨x, rfl⟩ := (hEq aX i).surjective y
      rw [← hp, ← (hf i).2]
      simp only [LinearMap.mem_range]
      refine ⟨fun ⟨z, hz⟩ => ⟨(hEq aP i).symm z, (hEq aX i).injective ?_⟩, fun ⟨z, hz⟩ => ⟨hEq aP i z, ?_⟩⟩
      · rw [hn, AddEquiv.apply_symm_apply, hz]
      · rw [← hn, hz]
  · obtain ⟨H⟩ := hh t
    have e1 : aP.inv ≫ (opP t ≫ f) ≫ aX.hom = (RestrictScalarsComplexes e).map (opP' t ≫ f') := by
      rw [Category.assoc, hF, reassoc_of% (hP t), Iso.inv_hom_id_assoc, Functor.map_comp]
    have e2 : aP.inv ≫ (f ≫ opX t) ≫ aX.hom = (RestrictScalarsComplexes e).map (f' ≫ opX' t) := by
      rw [Category.assoc, hX t, reassoc_of% hF, Iso.inv_hom_id_assoc, Functor.map_comp]
    exact ⟨homotopyUnrestrict ((Homotopy.ofEq e1.symm).trans (((H.compRight aX.hom).compLeft aP.inv).trans (Homotopy.ofEq e2)))⟩

def chIso {G : Type} [Group G] {A : Rep R G} {B : Rep S G} (L : ArtinGaloisProofs.ResCorCochainOperators.SemilinearDown (e : S →+* R) B A)
    (hL : Function.Bijective L.f) :
    groupCohomology.inhomogeneousCochains B ≅ (RestrictScalarsComplexes e).obj (groupCohomology.inhomogeneousCochains A) :=
  have : ∀ i, IsIso ((ArtinGaloisProofs.ResCorCochainOperators.chD L).f i) := fun i => by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨fun x y h => funext fun g => hL.1 (congrFun h g),
      fun y => ⟨fun g => (Function.surjInv hL.2 ((show (Fin i → G) → A from y) g)),
        funext fun g => Function.surjInv_eq hL.2 _⟩⟩
  have := HomologicalComplex.Hom.isIso_of_components (ArtinGaloisProofs.ResCorCochainOperators.chD L)
  asIso (ArtinGaloisProofs.ResCorCochainOperators.chD L)

theorem chIso_hom {G : Type} [Group G] {A : Rep R G} {B : Rep S G} (L : ArtinGaloisProofs.ResCorCochainOperators.SemilinearDown (e : S →+* R) B A)
    (hL : Function.Bijective L.f) : (chIso L hL).hom = ArtinGaloisProofs.ResCorCochainOperators.chD L := rfl

end ArtinGaloisProofs.MatchesRestrictScalars
