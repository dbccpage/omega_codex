import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.DiscFibre
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TwistRings
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.FreeComplex

noncomputable section

namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory _root_.ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
open ArtinSoluble (Iwasawa)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem exists_augHom (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) : ∃ φ : w.rings.Hom 𝔯, (∀ i, (φ.φ i).toRingHom = stageAugmentation C 𝔯 i) ∧ φ.f = (Iwasawa.aug 𝔯.Λ (ClassGroupModTorsion C.S) : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S) →+* 𝔯.Λ) := by
  refine ⟨⟨fun i => { stageAugmentation C 𝔯 i with commutes' := fun a => ?_ }, (Iwasawa.aug 𝔯.Λ (ClassGroupModTorsion C.S) : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S) →+* 𝔯.Λ), fun a => ?_⟩, fun i => rfl, rfl⟩
  · show stageAugmentation C 𝔯 i (algebraMap W (𝔯.Grp (ClassGroupModTorsion C.S) i.1) a) = algebraMap W (𝔯.R i.1) a
    rw [IsScalarTower.algebraMap_apply W (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1), stageAugmentation_algebraMap]
  · obtain ⟨s, g, top⟩ := exists_generators_forall_quotient (p := p) (ClassGroupModTorsion C.S)
    let al : StageRingProduct 𝔯.R := fun i => stageAugmentation C 𝔯 i (a i)
    let c (k : Fin s) : StageRingProduct (𝔯.Grp (ClassGroupModTorsion C.S)) := 𝔯.of (ClassGroupModTorsion C.S) (g k) - 1
    have ex : ∀ i : StageIndex₂, ∃ b : Fin s → 𝔯.Grp (ClassGroupModTorsion C.S) i.1, a i - algebraMap (𝔯.R i.1) _ (al i) = ∑ k, b k * c k i := fun i => by
      have m := aug_ker (R := 𝔯.R i.1) (top i.1) (x := a i - algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) (al i))
        (show stageAugmentation C 𝔯 i _ = 0 by rw [map_sub, stageAugmentation_algebraMap, sub_self])
      rw [← Set.range_comp] at m
      obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
      exact ⟨b, hb.symm⟩
    choose b hb using ex
    have e : a = (fun i => algebraMap (𝔯.R i.1) _ (al i)) + ∑ k, (fun i => b i k) * c k := funext fun i => by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, ← hb i]; abel
    have z (k) : Iwasawa.aug 𝔯.Λ (ClassGroupModTorsion C.S) (w.x (c k)) = 0 := by
      simp only [c, map_sub, map_one, w.of, Iwasawa.aug_of, sub_self]
    show Iwasawa.aug 𝔯.Λ (ClassGroupModTorsion C.S) (w.x a) = 𝔯.x al
    conv_lhs => rw [e]
    simp only [map_add, map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, add_zero, ← w.const, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

variable (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (𝒜 : ℕ → Set (Pos C.D.K))

theorem discComplex_flat (k : ℤ) : Module.Flat (DiscRing₂ 𝔒) ((discComplex P 𝔡 𝒜).X k) := by
  refine Rings.flat 𝔡.w.rings 𝔡.g _ fun i => ?_
  obtain ⟨lev, nil, sm⟩ := C.D.isChar (𝔡.w.datum_condition_and_last_delta P.ok).1 i
  have tw := P.test.isTower
  have le : (up P.B).V ⊆ C.D.lev C.S i.2 := P.wild.trans (C.D.isLev C.S i.2).wild
  obtain ⟨l, a, -⟩ := (𝔡.w.st i.1)
  have fr : ∀ a b, Module.Free (𝔯.Grp (ClassGroupModTorsion C.S) i.1)
      (((chains C.D.X (C.D.lev C.S i.2) (parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ (𝔡.w.datum P.y) i) (up P.B)) (𝒜 i.2)).obj ((𝔡.test P.π i).X a)).X b) := fun a b => by
    obtain ⟨w, hw, bc⟩ := semi_bcRep (R' := 𝔯.Grp (ClassGroupModTorsion C.S) i.1) (φ := stageAugmentation C 𝔯 i) (stageAugmentation_algebraMap i) ((P.π i).X a)
    obtain ⟨w', bc', -⟩ := ArtinAllFields.EF.Sh.parabolicInduction_baseChange (δ := C.D.stageCharacter₂ (𝔡.w.datum P.y) i) C.D.X lev.finite nil sm (stageAugmentation C 𝔯 i)
      (δ' := fun k => (Units.map (stageAugmentation C 𝔯 i).toMonoidHom).comp (C.D.stageCharacter₂ (𝔡.w.datum P.y) i k)) (fun k a => rfl) le (isSmooth_baseChangeRep (tw.mod i a).smooth) w
    obtain ⟨_, bs, _⟩ := bc' (bc (tw.mod i a).free)
    refine ExactFreeChains.free_chains (st := 𝔡.w.st i.1) (p := p) C.D.X (ExactFreeChains.off_par _ _ _) ?_ (Module.Free.of_basis bs) b
    rintro b ⟨t, tri, e⟩
    rw [e]; exact Units.isUnit _
  have pr := PatchedBaseChange.projective_tot (V := 𝔡.test P.π i) fr k
  exact @Top.HomotopyCayleyHamilton.free_of_flat _ _ _ _ _ a l (@Module.Flat.of_projective _ _ _ _ _ pr)

theorem discComplex_exists_subsingleton_above : ∃ b, ∀ i > b, Subsingleton ((discComplex P 𝔡 𝒜).X i) := by
  obtain ⟨b, h⟩ := P.test.isTower.within
  refine ⟨b, patch_above _ _ _ _ _ fun i k hk => ?_⟩
  exact (baseChangeRep (𝔯.Grp (ClassGroupModTorsion C.S) i.1)).map_isZero (h i k (by omega))

abbrev OpAlg (𝔡 : Disc C 𝔯 𝔒) (n : ℕ) : Type 1 := FreeAlgebra (DiscRing₂ 𝔒) (C.D.Ops (n + 1) C.S 𝔡.w.rings.R)

def discFreeAlgebraAction : OpAlg 𝔡 n →ₐ[DiscRing₂ 𝔒] End (discComplex P 𝔡 𝒜) := FreeAlgebra.lift (DiscRing₂ 𝔒) (discOperator P 𝔡 𝒜)

theorem discFreeAlgebraAction_ι (T) : discFreeAlgebraAction P 𝔡 𝒜 (FreeAlgebra.ι _ T) = discOperator P 𝔡 𝒜 T := FreeAlgebra.lift_ι_apply _ _

theorem carries_free {ι : Type 1} {R : Type} [CommRing R] {Y Z : ArtinAllFields.OperatorCalculus.Cx R} {a : FreeAlgebra R ι →ₐ[R] End Y} {b : FreeAlgebra R ι →ₐ[R] End Z} {f : Y ⟶ Z}
    (h : ∀ T, a (FreeAlgebra.ι R T) ≫ f = f ≫ b (FreeAlgebra.ι R T)) : ∀ x, a x ≫ f = f ≫ b x := fun x => by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    show (r • 𝟙 Y) ≫ f = f ≫ (r • 𝟙 Z)
    simp
  | grade1 T => exact h T
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    show (a y ≫ a x) ≫ f = f ≫ b y ≫ b x
    rw [Category.assoc, hx, ← Category.assoc, hy, Category.assoc]
  | add x y hx hy =>
    rw [map_add, map_add]
    show (a x + a y : Y ⟶ Y) ≫ f = f ≫ (b x + b y : Z ⟶ Z)
    rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy]

theorem exists_kerAlg {ι : Type 1} {R : Type} [CommRing R] {Y X Q : ArtinAllFields.OperatorCalculus.Cx R} {i : Y ⟶ X} {q : X ⟶ Q} (sp : CyclicPatchedModules.IsSplit i q)
    {a : FreeAlgebra R ι →ₐ[R] End X} {b : FreeAlgebra R ι →ₐ[R] End Q} (h : ∀ x, a x ≫ q = q ≫ b x) :
    ∃ o : FreeAlgebra R ι →ₐ[R] End Y, ∀ x, o x ≫ i = i ≫ a x := by
  choose s hs using fun T => exists_res_ker sp (h (FreeAlgebra.ι R T))
  exact ⟨FreeAlgebra.lift R (fun T => (s T : End Y)), carries_free fun T => by rw [FreeAlgebra.lift_ι_apply]; exact hs T⟩

theorem discFreeAlgebraAction_comp_restriction {𝒜 𝒜' : ℕ → Set (Pos C.D.K)} (le : 𝒜' ≤ 𝒜) (h : ∀ m, C.D.X.IsSupp (C.D.lev C.S m) (𝒜 m) ∧ C.D.X.IsSupp (C.D.lev C.S m) (𝒜' m))
    (x : OpAlg 𝔡 n) : discFreeAlgebraAction P 𝔡 𝒜 x ≫ discFibreRestriction P 𝔡 le = discFibreRestriction P 𝔡 le ≫ discFreeAlgebraAction P 𝔡 𝒜' x :=
  carries_free (fun T => by
    rw [discFreeAlgebraAction_ι, discFreeAlgebraAction_ι]
    exact congr($(patchRes_op C.D.X (C.D.lev C.S) (𝔡.g.comp 𝔡.w.rings.x) (fun i => parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ (𝔡.w.datum P.y) i) (up P.B)) (𝒜 := 𝒜) le h T).app (𝔡.test P.π))) x

end ArtinAllFieldsProofs.DiscComplexOperators
