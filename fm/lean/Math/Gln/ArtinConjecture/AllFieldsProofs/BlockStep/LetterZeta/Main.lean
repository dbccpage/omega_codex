import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.StandardKernels
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LetterZeta.KatzApproximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace ArtinAllFieldsProofs.StageZetaIntegrals

open CategoryTheory _root_.ArtinAllFields.Cx IsLocalRing
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯 𝔯' : Rings p W} {T : F.Lev} {l : ClassGroupModTorsion T → 𝔯.Λ} {la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1} {χ : F.G →* 𝔯.Λˣ}

theorem zeta_spec : ∃ o : Pat.OO W →+* 𝔯.Λ, (∀ w, o (Pat.ultraLimitHom W w) = 𝔯.x fun i => algebraMap W _ (w i)) ∧
    C.zeta 𝔯 T = Iwasawa.mapCoeff _ o (Iwasawa.push _ (ClassGroupModTorsion.mk T) ((Pat.real C.th.κ).katz T)) := by
  obtain ⟨o, ho⟩ := exists_hom (W := W) 𝔯.lim
  exact Classical.epsilon_spec (p := fun ζ : Iwasawa 𝔯.Λ (ClassGroupModTorsion T) => ∃ o : Pat.OO W →+* 𝔯.Λ,
    (∀ w, o (Pat.ultraLimitHom W w) = 𝔯.x fun i => algebraMap W _ (w i)) ∧
    ζ = Iwasawa.mapCoeff _ o (Iwasawa.push _ (ClassGroupModTorsion.mk T) ((Pat.real C.th.κ).katz T))) ⟨_, o, ho, rfl⟩

theorem zeta_eq {o : Pat.OO W →+* 𝔯.Λ} (ho : ∀ w, o (Pat.ultraLimitHom W w) = 𝔯.x fun i => algebraMap W _ (w i)) :
    C.zeta 𝔯 T = Iwasawa.mapCoeff _ o (Iwasawa.push _ (ClassGroupModTorsion.mk T) ((Pat.real C.th.κ).katz T)) := by
  obtain ⟨o', ho', e⟩ := zeta_spec C (𝔯 := 𝔯) (T := T)
  rw [e, hom_unique (o := o') (o' := o) fun w => (ho' w).trans (ho w).symm]

theorem zeta_map (φ : 𝔯.Hom 𝔯') : Iwasawa.mapCoeff _ φ.f (C.zeta 𝔯 T) = C.zeta 𝔯' T := by
  obtain ⟨o, ho, e⟩ := zeta_spec C (𝔯 := 𝔯) (T := T)
  rw [zeta_eq C (o := φ.f.comp o) fun w => ?_, e, Iwasawa.mapCoeff_mapCoeff]
  rw [RingHom.comp_apply, ho, φ.comm]
  exact congrArg 𝔯'.x (funext fun i => (φ.φ i).commutes _)

theorem zeta_assoc (m : IsDeepModulus C.S T) :
    Associated (C.zeta 𝔯 T) (Iwasawa.mapCoeff _ (padicIntHom p _) (Iwasawa.push _ (ClassGroupModTorsion.mk T) T.zeta)) := by
  obtain ⟨o, -, e⟩ := zeta_spec C (𝔯 := 𝔯) (T := T)
  have h := ((Pat.real_katz_zeta C.th.κ C.th.std (BaseChange₃.UnitsAndCharacters.full_mono C.large.toFull m.toDeepLE).ample).map
    (Iwasawa.push _ (ClassGroupModTorsion.mk T))).map (Iwasawa.mapCoeff _ o)
  rw [e]
  convert h using 1
  rw [Iwasawa.push_mapCoeff, Iwasawa.mapCoeff_mapCoeff]
  exact congrArg (fun f => Iwasawa.mapCoeff _ f _) (RingHom.ext fun a => (map_padicIntHom₂ o a).symm)

section Char

variable (small : ∀ g, ¬ IsUnit ((χ g : 𝔯.Λ) - 1)) (level : ∀ g, toG T g = 1 → χ g = 1)

include level in
theorem out_mul (a b : ClassGroupModTorsion T) : χ (a * b).out = χ a.out * χ b.out := by
  rw [← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  refine level _ ?_
  rw [map_mul, map_inv, map_mul]
  simp [ClassGroupModTorsion.out, Function.surjInv_eq]

include level in
theorem out_one : χ (1 : ClassGroupModTorsion T).out = 1 := mul_left_cancel ((out_mul level 1 1).symm.trans (by rw [mul_one, mul_one]))

def charHom : ClassGroupModTorsion T →* 𝔯.Λ where
  toFun g := χ g.out
  map_one' := by rw [out_one level, Units.val_one]
  map_mul' a b := by rw [out_mul level, Units.val_mul]

theorem charHom_apply (g : ClassGroupModTorsion T) : charHom level g = (χ g.out : 𝔯.Λ) := rfl

include small level in
theorem isLetter_out : CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion T => (χ g.out : 𝔯.Λ) :=
  isLetter_char (p := p) (ArtinSoluble.PComplete.mem_maximalIdeal p _) (charHom level) fun g => (mem_maximalIdeal _).2 (small g.out)

include small level in
theorem isLetter_bd (h : CyclicPatchedModules.IsLetter l) : CyclicPatchedModules.IsLetter (C.bd 𝔯 χ l) := fun n => by
  obtain ⟨U, H⟩ := h n
  have hc := isLetter_out small level
  refine ⟨U, fun g u hu => ?_⟩
  exact ((CyclicPatchedModules.LetterLinearForms.left h _).mul hc).integ_congr_mod _ ((CyclicPatchedModules.LetterLinearForms.left h _).mul hc) fun a => by
    simpa only [Pi.mul_apply, ← sub_mul, mul_right_comm g a] using Ideal.mul_mem_right _ _ (H (g * a) u hu)

include small level in
theorem exists_lift (m : IsDeepModulus C.S T) (h : CyclicPatchedModules.IsLetter l) : ∃ ν, C.Lifts χ ν l := by
  obtain ⟨r, -, c, -⟩ := exists_coords T
  have : IsMulTorsionFree (ClassGroupModTorsion T) := c.injective.isMulTorsionFree c.toMulEquiv.toMonoidHom
  have reg : Iwasawa.mapCoeff _ (residue 𝔯.Λ) (C.zeta 𝔯 T) ∈ nonZeroDivisors _ := by
    obtain ⟨u, hu⟩ := (zeta_assoc C (𝔯 := 𝔯) m).symm
    rw [← hu, map_mul]
    exact mul_mem_nonZeroDivisors.2 ⟨residue_padicIntHom_mem_nonZeroDivisors (m.zeta C.large), (u.isUnit.map _).mem_nonZeroDivisors⟩
  obtain ⟨k, hk, e⟩ := (h.mul (isLetter_out small level)).exists_conv (C.zeta 𝔯 T) reg
  have hi : CyclicPatchedModules.IsLetter ((charHom level).comp (MonoidHom.id (ClassGroupModTorsion T))⁻¹ : ClassGroupModTorsion T → 𝔯.Λ) :=
    isLetter_char (p := p) (ArtinSoluble.PComplete.mem_maximalIdeal p _) _ fun g => (mem_maximalIdeal _).2 (small _)
  refine ⟨⟨T, m, _, hk.mul hi⟩, m, _, hk.mul hi, rfl, funext fun g => ?_⟩
  show CyclicPatchedModules.integ _ _ = _
  have eg := congrFun e g
  rw [show (fun x : ClassGroupModTorsion T => (k * fun a => ((charHom level).comp (MonoidHom.id (ClassGroupModTorsion T))⁻¹) a) (g * x) * (χ x.out : 𝔯.Λ)) =
    charHom level g⁻¹ • fun x => k (g * x) from funext fun x => ?_]
  · rw [(CyclicPatchedModules.LetterLinearForms.left hk g).integ_smul, show CyclicPatchedModules.integ (C.zeta 𝔯 T) (fun x => k (g * x)) = CyclicPatchedModules.conv (C.zeta 𝔯 T) k g from rfl, eg]
    show charHom level g⁻¹ * (l g * charHom level g) = l g
    rw [mul_left_comm, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · show k (g * x) * charHom level (g * x)⁻¹ * charHom level x = charHom level g⁻¹ * k (g * x)
    rw [mul_assoc, ← map_mul, mul_comm, mul_inv_rev, mul_comm x⁻¹ g⁻¹, inv_mul_cancel_right]

end Char

theorem approx_bd (le : C.S ≤ T) (h : CyclicPatchedModules.IsLetter l) (a : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la)
    (hχ : CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion T => (χ g.out : 𝔯.Λ)) {c}
    (b : C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) c) (κ : ∀ i : StageIndex₂, C.D.X.KroneckerData (𝔯.R i.1))
    (hκ : ∀ i : StageIndex₂, Zeta.kernel (κ i) 1 1 = fun s U => algebraMap W _ (Zeta.kernel (C.D.kr C.th i.2) 1 1 s U)) :
    C.D.Approx 𝔯.x (C.bd 𝔯 χ l ∘ ClassGroupModTorsion.mk T) fun i z => Zeta.zetaOne (κ i) (C.D.lev T i.2) fun t => la i (z * t) * c i t := by
  refine ⟨fun i => ?_, fun z => ?_⟩
  · simpa only [mul_comm] using
      Zeta.RankOneMeasure.classFn_translates C.D.X (C.D.isLev T i.2).finite (a.cls i) fun f =>
        Zeta.zetaOne (κ i) (C.D.lev T i.2) fun t => f t * c i t
  obtain ⟨o, ho, e⟩ := zeta_spec C (𝔯 := 𝔯) (T := T)
  have lim (v : StageIndex₂ → (Af C.D.K)ˣ) : (Filter.limUnder ArtinSoluble.NatHyperfilter fun j => C.D.limCl T fun m => v (j, m)) =
      Pat.limCl T fun i => FixedFieldPlaces.up F C.D.fld i.2 (v i) := by simp only [Num.limCl_eq, Pat.limCl]
  set g₀ := Pat.limCl T fun i => FixedFieldPlaces.up F C.D.fld i.2 (z i)
  have L : CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion T => l (ClassGroupModTorsion.mk T g₀ * g) * (χ g.out : 𝔯.Λ) := (CyclicPatchedModules.LetterLinearForms.left h _).mul hχ
  rw [lim]
  show _ = CyclicPatchedModules.integ (C.zeta 𝔯 T) fun g : ClassGroupModTorsion T => l (ClassGroupModTorsion.mk T g₀ * g) * (χ g.out : 𝔯.Λ)
  rw [e, ← Iwasawa.push_mapCoeff, L.integ_push]
  refine integ_katz C.D C.th.κ (C.D.exists_isEventuallySameKernel C.th.κ).choose_spec 𝔯.lim 𝔯.st ho (L.comp _) ⟨fun i => ?_, fun v => ?_⟩ κ
    fun i s U => congrFun (congrFun (hκ i) s) U
  · exact Pat.cls_comp₂
      (Zeta.RankOneMeasure.classFn_translates C.D.X (C.D.isLev T i.2).finite (a.cls i) fun f => f (z i)) (b.cls i) (· * ·)
  · rw [show (fun i => la i (z i * v i) * c i (v i)) = (fun i => la i (z i * v i)) * fun i => c i (v i) from rfl,
      map_mul, b.lim v, a.lim fun i => z i * v i, lim v, lim fun i => z i * v i]
    simp only [Function.comp_apply, map_mul, Pat.limCl_mul]
    rfl

theorem lastCharacter_not_isUnit_sub_one_and_trivial {C : Ctx F W} {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok)
    (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (le : C.S ≤ T) :
    (∀ g, ¬ IsUnit ((lastChr (y.map 𝔯.x) g : 𝔯.Λ) - 1)) ∧ ∀ g, toG T g = 1 → lastChr (y.map 𝔯.x) g = 1 := by
  refine ⟨fun g => ?_, fun g hg => ?_⟩
  · refine (mem_maximalIdeal _).1 ((FixedFieldPlaces.mem_max 𝔯.lim 𝔯.st _).2 ?_)
    refine ⟨(y.δ (.last n) (C.S.sec (C.S.toCl g)) : StageRingProduct 𝔯.R) - 1, fun i => ?_, ?_⟩
    · exact (FixedFieldPlaces.nil_iff (ok.ring i.1) _).2 ((ok.small i).δ (.last n) (C.S.sec (C.S.toCl g)))
    · rw [map_sub, map_one]; rfl
  · have h1 : IsOfFinOrder (T.toCl g) := toG_eq_one_iff.1 hg
    have h2 : IsOfFinOrder (C.S.toCl g) := by
      rw [← Fld.Lev.Sd.lower_toCl le g]; exact (Fld.Lev.lower le).toMonoidHom.isOfFinOrder h1
    have h3 : y.δ (.last n) (C.S.sec (C.S.toCl g)) = 1 := tors _ (C.S.sec.toMonoidHom.isOfFinOrder h2)
    exact Units.ext (by
      show 𝔯.x (y.δ (.last n) (C.S.sec (C.S.toCl g)) : StageRingProduct 𝔯.R) = 1
      rw [h3, Units.val_one, map_one])

end ArtinAllFieldsProofs.StageZetaIntegrals
