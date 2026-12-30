import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedReduction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.PatchedLaws
open CategoryTheory _root_.ArtinAllFields.Cx Sh ArtinAllFields.Zeta
variable {p n M : ℕ} [Fact p.Prime] {K R k : Type} [Field K] [NumberField K] [CommRing R] [CommRing k]

theorem exactAt_of_red {U : Type} [AddCommGroup U] [Module k U] [Ch.DifferentialGrading U] {φ : R →+* k} (su : Function.Surjective φ) {Y : CyclicPatchedModules.Cx R} (a : FrameConstruction.Red U (RingHom.ker φ) φ Y) {j : ℤ}
    (h : Ch.ExactAt U (-j)) : ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).ExactAt j := by
  let := φ.toAlgebra
  let := Module.compHom U φ
  have : IsScalarTower R k U := .of_algebraMap_smul fun _ _ => rfl
  have ker (i) (x : Y.X i) : (1 : k) ⊗ₜ[R] x = 0 ↔ a.ρ i x = 0 := by
    refine ⟨fun e => ?_, fun e => Submodule.smul_induction_on (a.ker i x e) (fun r (m : φ r = 0) x _ => ?_) fun x y a b => by rw [TensorProduct.tmul_add, a, b, add_zero]⟩
    · simpa using congrArg (LinearMap.liftBaseChange k (⟨(a.ρ i).toAddHom, (a.ρ i).map_smul'⟩ : Y.X i →ₗ[R] U)) e
    · rw [← TensorProduct.smul_tmul, show r • (1 : k) = 0 from (mul_one _).trans m, TensorProduct.zero_tmul]
  rw [HomologicalComplex.exactAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  refine (TensorProduct.mk_surjective R (Y.X j) k su).forall.2 fun x e => ?_
  have sq (i : ℤ) (x : U) : (i.negOnePow : ℤ) • (i.negOnePow : ℤ) • x = x := by rw [smul_smul, Int.units_coe_mul_self, one_smul]
  obtain ⟨y, ey⟩ := h _ (a.mem j x) (by rw [← sq j (Ch.d _), ← a.dif j _ rfl, (ker _ (CyclicPatchedModules.dif Y j (j + 1) x)).1 e, smul_zero])
  have dg : Ch.Deg (-1) (Ch.d : U →+ U) := fun _ _ => a.dg.d_mem
  obtain ⟨z, ez⟩ := a.surj (j - 1) _ (zsmul_mem (a.dg.part_mem _ y) (j - 1).negOnePow)
  refine ⟨(1 : k) ⊗ₜ[R] z, sub_eq_zero.1 ((TensorProduct.tmul_sub _ (CyclicPatchedModules.dif Y _ _ z) x).symm.trans ((ker _ _).2 ?_))⟩
  rw [map_sub, a.dif _ _ (sub_add_cancel ..), ez, map_zsmul, sq, dg.map_part a.dg a.dg, ey, show -(j - 1) + -1 = -j by ring, a.dg.part_self (a.mem j x), sub_self]

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)}

theorem isBasic_one : Nonempty (𝔫.basic R S R ≅ 𝔫.basic R S (Unit →₀ R)) :=
  let e := Finsupp.uniqueLinearEquiv R R ()
  ⟨(Sh.ind _).mapIso ⟨Rep.ofHom ⟨e.symm.toLinearMap, fun _ => rfl⟩, Rep.ofHom ⟨e.toLinearMap, fun _ => rfl⟩,
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext e.apply_symm_apply)), Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext e.symm_apply_apply))⟩⟩

theorem red_of_same [Algebra ℤ_[p] R] {δ : Fin n → (Af K)ˣ →* Rˣ} {V : Rep.{0} R (GroupTimesTorus n M K)} {F : Type} [AddCommGroup F] [Module R F] {w : V →ₗ[R] F} {π π' : Submodule R (GA K n → F)}
    (h : ExactFreeChains.Same X S S ∅ (indSub (torRel X S δ B id) V) π w) {A} (a : A = ∅) (e : π' = π) (pr : Module.Projective R (X.sys (coef S (cong p K n) π') A).Ch) :
    Nonempty (FrameConstruction.Red (X.sys (coef S (cong p K n) π') A).Ch ⊥ (.id R) ((lowChainFunctor X S B δ).obj V)) := by
  subst a e
  have bij := ExactFreeChains.bijective_map h.isMap X.valid_sys X.valid_sys h.inj fun _ => h.surj
  have := Module.Projective.of_equiv (LinearEquiv.ofBijective _ bij).symm
  have dg : Ch.IsDifferentialGraded R (X.sys (coef S (cong p K n) (indSub (torRel X S δ B id) V)) ∅).Ch := X.valid_sys.isDifferentialGraded₂
  obtain ⟨a, -⟩ := FrameConstruction.exists_self dg
  exact (a.exists_over (𝔟 := ⊥) (h.isMap.isHom X.valid_sys X.valid_sys) ⟨bij.2, fun x e => by rw [bij.1 (e.trans (map_zero _).symm)]; exact zero_mem _⟩ X.valid_sys.isDifferentialGraded₂ Submodule.fg_bot).nonempty

end ArtinAllFields.EF.BlockStep₂.PatchedLaws
