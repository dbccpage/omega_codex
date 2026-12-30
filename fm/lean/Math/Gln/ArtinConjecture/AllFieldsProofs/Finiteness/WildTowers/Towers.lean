import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.WildTowerComplexes
open CategoryTheory _root_.ArtinAllFields _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open CategoryTheory.Limits

theorem isSmooth_of_iso {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] {A B : Rep.{0} R G}
    (e : A ≅ B) (h : IsSmoothRep B) : IsSmoothRep A := fun v => (h (e.hom.hom v)).mono fun g hg => by
  rw [← Rep.inv_hom_apply A B e (A.ρ g v), Rep.hom_comm_apply, hg, Rep.inv_hom_apply]

theorem isMod_of_iso {N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {T : Set (Pl K)}
    {A B : Rep.{0} R (GA K N)} (e : A ≅ B) (h : IsMod T B) : IsMod T A where
  smooth := isSmooth_of_iso e h.smooth
  free := by
    have := h.free
    exact Module.Free.of_equiv (R := R) (M := B) (LinearEquiv.ofLinearMap e.inv.hom.toLinearMap e.hom.hom.toLinearMap
      (LinearMap.ext fun v => Rep.inv_hom_apply A B e v) (LinearMap.ext fun v => Rep.inv_hom_apply B A e.symm v))
  at_ g := LinearMap.ext fun v => by
    rw [← Rep.inv_hom_apply A B e (A.ρ (part T g) v), Rep.hom_comm_apply, h.at_, ← Rep.hom_comm_apply,
      Rep.inv_hom_apply]

theorem isMod_of_isZero {N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {T : Set (Pl K)}
    {A : Rep.{0} R (GA K N)} (hA : Subsingleton A) : IsMod T A where
  smooth _ := Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _
  free := inferInstance
  at_ _ := LinearMap.ext fun _ => Subsingleton.elim _ _

theorem subsingleton_of_isZero {R G : Type} [CommRing R] [Group G] {A : Rep.{0} R G} (h : IsZero A) :
    Subsingleton A := subsingleton_of_forall_eq 0 fun v => by
  have := congrArg (fun f : A ⟶ A => f.hom v) (h.eq_of_src (𝟙 A) 0)
  simpa using this

variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

omit [∀ j, Algebra ℤ_[p] (R j)] in
theorem isTower_of_isTest {T : Set (Pl D.K)} {π : Tower M D.K R} (h : IsTest p T π) : IsTower T π where
  within := h.within
  mod i k := by
    obtain ⟨J, J₀, hJ, -, hW⟩ := h.induced
    obtain ⟨W, sm, fr, -, ⟨e⟩⟩ := hW i k
    have := fr
    exact isMod_of_iso e (hJ.isMod sm)

omit [∀ j, Algebra ℤ_[p] (R j)] in
theorem smooth_wild {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (i : StageIndex₂) (k : Fin N) :
    IsLocallyConstant (D.stageCharacter₂ y i k ∘ part (wild p D.K)) := by
  obtain ⟨n, hn⟩ := FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i k
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact FixedFieldPlaces.smooth_part (Lc.finite_wild p D.K) hn

omit [∀ j, Algebra ℤ_[p] (R j)] in
theorem nil (ok : ∀ j, IsSt p (R j)) (j : ℕ) : IsNilpotent ((p : ℕ) : R j) := (ok j).nil

theorem isTower_ord {y : Datum N (StageRingProduct R) S} (ok : y.Ok) : IsTower (wild p _) (D.ordWild y) where
  within := ⟨0, fun i k hk => HomologicalComplex.isZero_single_obj_X _ 0 _ k (by omega)⟩
  mod i k := by
    have hm := isMod_ps (T := wild p D.K) D.X (Lc.finite_wild p D.K) (nil ok.ring i.1) (smooth_wild D ok i)
    by_cases hk : k = 0
    · subst hk
      exact isMod_of_iso (HomologicalComplex.singleObjXSelf _ 0 _) hm
    · exact isMod_of_isZero (subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ 0 _ k hk))

theorem isTower_blk {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (B : Blk N M D.K) (π : Tower M D.K R)
    (le : B.V ⊆ wild p _) (h : IsTower B.V π) : IsTower (wild p _) ((D.blkWild y B).obj π) where
  within := h.within.imp fun b hb i k hk => Functor.map_isZero (par D.X (wild p _) (D.stageCharacter₂ y i) B) (hb i k hk)
  mod i k := isMod_par (T := wild p D.K) D.X (Lc.finite_wild p D.K) (nil ok.ring i.1) (smooth_wild D ok i) le (h.mod i k)

end ArtinAllFieldsProofs.WildTowerComplexes
