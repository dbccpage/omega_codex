import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.InducedInvariants
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part02
import Gln.Functoriality.Statements.Assembly.LocalGlobal.WeilDeligneOperations
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part04
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity
open Matrix

section ext
variable {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y)

theorem im_unique (w' : y.W) : ∃! w, e.Im w' w := LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e w'

def iota : y.W →* x.W where
  toFun w' := (im_unique e w').choose
  map_one' := by
    refine ((im_unique e 1).unique (im_unique e 1).choose_spec.1 ?_)
    intro z; simp
  map_mul' a b := by
    refine ((im_unique e (a * b)).unique (im_unique e (a * b)).choose_spec.1 ?_)
    intro z
    have ha := (im_unique e a).choose_spec.1
    have hb := (im_unique e b).choose_spec.1
    simp only [Subgroup.coe_mul, Prod.fst_mul, AlgEquiv.mul_apply]
    rw [ha, hb]

theorem iota_im (w' : y.W) : e.Im w' (iota e w') := (im_unique e w').choose_spec.1

theorem iota_eq {w' : y.W} {w : x.W} (h : e.Im w' w) : w = iota e w' :=
  (im_unique e w').unique h (iota_im e w')

theorem iota_inj : Function.Injective (iota e) := by
  intro a b hab
  obtain ⟨M, M', -, -, -, -, hI⟩ := LocalCorrespondence.exAll' x y e
  have h1 := (hI a (iota e a)).1 (iota_im e a)
  have h2 := (hI b (iota e b)).1 (iota_im e b)
  rw [hab] at h1
  exact M'.θ.injective (Subtype.ext (h1.symm.trans h2))

variable {e} {M : LocalCorrespondence.LocalFieldModel x} {M' : LocalCorrespondence.LocalFieldModel y} (h : LocalCorrespondence.ModelLiesOver e M M' 1)
include h

theorem image_iff_model_eq (w' : y.W) (w : x.W) : e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = M.θ w := by
  rw [(WeilDeligneDictionary.Fin1.ovFact x y e M M' 1 h).2.2]
  simp

theorem theta_iota (w' : y.W) : (M.θ (iota e w') : CharactersWithLocalConditions.G) = M'.θ w' :=
  ((image_iff_model_eq h w' _).1 (iota_im e w')).symm

theorem hP : M'.pt.P = M.pt.P := by rw [(WeilDeligneDictionary.ExtensionDegreeIndex.point_over_of_model_over h).eq, one_smul]

theorem mem_range_iff (w : x.W) : w ∈ (iota e).range ↔ (M.θ w : CharactersWithLocalConditions.G) ∈ M'.pt.W := by
  constructor
  · rintro ⟨w', rfl⟩
    rw [theta_iota h]
    exact (M'.θ w').2
  · intro hw
    refine ⟨M'.θ.symm ⟨_, hw⟩, (iota_eq e ((image_iff_model_eq h _ _).2 ?_)).symm⟩
    rw [MulEquiv.apply_symm_apply]

theorem index_eq : (iota e).range.index = e.deg := by
  have r : (iota e).range = (M'.pt.W.subgroupOf M.pt.W).comap M.θ.toMonoidHom := by
    ext w
    rw [mem_range_iff h, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    rfl
  rw [r, Subgroup.index_comap_of_surjective _ M.θ.surjective]
  have d := (WeilDeligneDictionary.Fin1.ovFact x y e M M' 1 h).2.1
  rw [hP h] at d
  exact d.symm

theorem deg_ne : e.deg ≠ 0 := by
  have h0 := WeilDeligneDictionary.ExtensionDegreeIndex.point_over_of_model_over h
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext h0.mid M'.pt h0.mid_le
  have fd := SolubleTowers.SystemCompactness.finiteDimensional_of_isExt h0.mid_le hf
  have l := (WeilDeligneTheory.locDeg h0.mid_le hf).trans (WeilDeligneDictionary.ExtensionDegreeIndex.relIndex_decomposition_eq_relIndex_weil h0.mid_le)
  have d := (WeilDeligneDictionary.Fin1.ovFact x y e M M' 1 h).2.1
  rw [d]
  change M'.pt.W.relIndex h0.mid.W ≠ 0
  rw [← l]
  letI := f.toAlgebra
  exact (Module.finrank_pos).ne'

theorem deg_iota : ∃ f : ℕ, 0 < f ∧ ∀ w', LocalCorrespondence.LF.deg (iota e w') = f * LocalCorrespondence.LF.deg w' := by
  obtain ⟨f, f0, -, h2, -⟩ := WeilDeligneTheory.Ov.exf WeilDeligneTheory.weil (WeilDeligneDictionary.ExtensionDegreeIndex.point_over_of_model_over h)
  refine ⟨f, f0, fun w' => ?_⟩
  rw [← M.deg, theta_iota h, ← hP h, h2 _ (M'.θ w').2, M'.deg]
end ext

def weilGroupDegree₂ (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem mem_ker_weilGroupDegree {x : LocalCorrespondence.LF} (w : x.W) : w ∈ (weilGroupDegree₂ x).ker ↔ LocalCorrespondence.LF.deg w = 0 := by
  simp [MonoidHom.mem_ker, weilGroupDegree₂, LocalCorrespondence.LF.deg]

theorem mem_inv' {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (v : Fin n → ℂ) :
    v ∈ V.inv ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ v = v := by
  simp [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem inv_bot_iff {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) :
    V.inv = ⊥ ↔ ¬ ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ g ∈ (weilGroupDegree₂ x).ker, V.ρ g *ᵥ v = v := by
  rw [Submodule.eq_bot_iff]
  constructor
  · rintro hb ⟨v, hv0, hv⟩
    exact hv0 (hb v ((mem_inv' V v).2 fun w hw => hv w ((mem_ker_weilGroupDegree w).2 hw)))
  · intro hb v hv
    by_contra hv0
    exact hb ⟨v, hv0, fun g hg => (mem_inv' V v).1 hv g ((mem_ker_weilGroupDegree g).1 hg)⟩

section conj
variable {A : Type} [Monoid A]

theorem conj_inv {b : ℕ} (t t' : A →* Matrix (Fin b) (Fin b) ℂ) (X : GL (Fin b) ℂ)
    (h : ∀ w, t w * X.val = X.val * t' w) (w : A) : t' w * (X⁻¹).val = (X⁻¹).val * t w := by
  calc t' w * (X⁻¹).val = ((X⁻¹).val * X.val) * t' w * (X⁻¹).val := by rw [Units.inv_mul, Matrix.one_mul]
    _ = (X⁻¹).val * (t w * X.val) * (X⁻¹).val := by rw [h w]; simp only [Matrix.mul_assoc]
    _ = (X⁻¹).val * t w := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem finrank_matrixIntertwiners_congr_right {a b : ℕ} (s : A →* Matrix (Fin a) (Fin a) ℂ) (t t' : A →* Matrix (Fin b) (Fin b) ℂ)
    (X : GL (Fin b) ℂ) (h : ∀ w, t w * X.val = X.val * t' w) :
    Module.finrank ℂ (MatrixIntertwiners s t) = Module.finrank ℂ (MatrixIntertwiners s t') := by
  let E : MatrixIntertwiners s t ≃ₗ[ℂ] MatrixIntertwiners s t' :=
    { toFun := fun N => ⟨N.1 * X.val, fun w => by
        rw [← Matrix.mul_assoc, N.2 w, Matrix.mul_assoc, h w, ← Matrix.mul_assoc]⟩
      invFun := fun N => ⟨N.1 * (X⁻¹).val, fun w => by
        rw [← Matrix.mul_assoc, N.2 w, Matrix.mul_assoc, conj_inv t t' X h w, ← Matrix.mul_assoc]⟩
      map_add' := fun a b => Subtype.ext (Matrix.add_mul _ _ _)
      map_smul' := fun c a => Subtype.ext (Matrix.smul_mul _ _ _)
      left_inv := fun N => Subtype.ext (by
        show N.1 * X.val * (X⁻¹).val = N.1
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])
      right_inv := fun N => Subtype.ext (by
        show N.1 * (X⁻¹).val * X.val = N.1
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]) }
  exact E.finrank_eq

theorem finrank_matrixIntertwiners_eq_of_conj_left {a b : ℕ} (t t' : A →* Matrix (Fin a) (Fin a) ℂ) (s : A →* Matrix (Fin b) (Fin b) ℂ)
    (X : GL (Fin a) ℂ) (h : ∀ w, t w * X.val = X.val * t' w) :
    Module.finrank ℂ (MatrixIntertwiners t' s) = Module.finrank ℂ (MatrixIntertwiners t s) := by
  let E : MatrixIntertwiners t' s ≃ₗ[ℂ] MatrixIntertwiners t s :=
    { toFun := fun N => ⟨X.val * N.1, fun w => by
        rw [← Matrix.mul_assoc, h w, Matrix.mul_assoc, N.2 w, ← Matrix.mul_assoc]⟩
      invFun := fun N => ⟨(X⁻¹).val * N.1, fun w => by
        rw [← Matrix.mul_assoc, conj_inv t t' X h w, Matrix.mul_assoc, N.2 w, ← Matrix.mul_assoc]⟩
      map_add' := fun a b => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (Matrix.mul_smul _ _ _)
      left_inv := fun N => Subtype.ext (by
        show (X⁻¹).val * (X.val * N.1) = N.1
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul])
      right_inv := fun N => Subtype.ext (by
        show X.val * ((X⁻¹).val * N.1) = N.1
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]) }
  exact E.finrank_eq
end conj

end ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity
