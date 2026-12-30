import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.DenseFunctorLimits
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Gln.GaussianModel.Ramanujan.Module.Large.SerreQuotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits RamanujanBound ObjectProperty
open scoped ENNReal

variable (R : Type) [Ring R] [BigLength R]

abbrev toQuot := Serre.q (BigLength.null R)

variable {R} {M N : ModuleCat.{0} R} {X Y : Serre.Quot (BigLength.null R)}

def serreQuotientLength (X : Serre.Quot (BigLength.null R)) : ℝ≥0∞ := elen ((Localization.Construction.objEquiv _).symm X)

@[simp] theorem serreQuotientLength_obj : serreQuotientLength ((toQuot R).obj M) = elen M := rfl
theorem toQuot_surjective : Function.Surjective (toQuot R).obj := (Localization.Construction.objEquiv _).surjective

theorem elength_eq_of_isIso (f : M ⟶ N) [h : IsIso ((toQuot R).map f)] : elen M = elen N := by
  obtain ⟨a, b⟩ : elen (kernel f) = 0 ∧ elen (cokernel f) = 0 := (Serre.isIso_q _ f).1 h
  rw [← elen_kernel_add_imageLength f, ← imageLength_add_cokernel f, a, b, add_comm]

theorem exists_fraction (φ : (toQuot R).obj M ⟶ (toQuot R).obj N) :
    ∃ (Z : _) (f : M ⟶ Z) (s : N ⟶ Z), IsIso ((toQuot R).map s) ∧ φ ≫ (toQuot R).map s = (toQuot R).map f := by
  obtain ⟨f, rfl⟩ := Localization.exists_leftFraction (toQuot R) (BigLength.null R).isoModSerre φ
  exact ⟨_, f.f, f.s, (Serre.isIso_q ..).2 f.hs, f.map_comp_map_s ..⟩

theorem serreQuotientLength_congr (e : X ≅ Y) : serreQuotientLength X = serreQuotientLength Y := by
  obtain ⟨M, rfl⟩ := toQuot_surjective X
  obtain ⟨N, rfl⟩ := toQuot_surjective Y
  obtain ⟨Z, f, s, _, w⟩ := exists_fraction e.hom
  have : IsIso ((toQuot R).map f) := w ▸ inferInstance
  exact (elength_eq_of_isIso f).trans (elength_eq_of_isIso s).symm

theorem serreQuotientLength_add {S : ShortComplex (Serre.Quot (BigLength.null R))} (h : S.ShortExact) : serreQuotientLength S.X₂ = serreQuotientLength S.X₁ + serreQuotientLength S.X₃ := by
  obtain ⟨X, Y, f, _, ⟨e⟩⟩ := (SerreClassLocalization.mono_iff (toQuot R) (BigLength.null R) S.f).1 h.mono_f
  exact (serreQuotientLength_congr (Arrow.rightFunc.mapIso e)).symm.trans <| (elength_add _ (shortExact_cokernel f)).trans <| congrArg₂ _ (serreQuotientLength_congr (Arrow.leftFunc.mapIso e)) <|
    serreQuotientLength_congr (PreservesCokernel.iso (toQuot R) f ≪≫ cokernel.mapIso _ S.f (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w.symm ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso h.gIsCokernel)

variable (R) in
def isFinite : ObjectProperty (Serre.Quot (BigLength.null R)) := fun X => serreQuotientLength X ≠ ∞

instance : (isFinite R).IsSerreClass where
  exists_zero := ⟨_, (toQuot R).map_isZero (isZero_zero _), (elength_zero (isZero_zero _)).trans_ne ENNReal.zero_ne_top⟩
  prop_of_mono f _ h := (ENNReal.add_ne_top.1 ((serreQuotientLength_add (shortExact_cokernel f)).symm.trans_ne h)).1
  prop_of_epi f _ h := (ENNReal.add_ne_top.1 ((serreQuotientLength_add (shortExact_kernel f)).symm.trans_ne h)).2
  prop_X₂_of_shortExact h a b := (serreQuotientLength_add h).trans_ne (ENNReal.add_ne_top.2 ⟨a, b⟩)

variable (R) in
abbrev Spaces := (isFinite R).FullSubcategory

instance : Length (Spaces R) where
  len X := (serreQuotientLength X.obj).toReal
  len_nonneg _ := ENNReal.toReal_nonneg
  len_add S h := (congrArg _ (serreQuotientLength_add (h.map_of_exact (isFinite R).ι))).trans (ENNReal.toReal_add S.X₁.2 S.X₃.2)
  isZero_of_len := by
    rintro ⟨X, fin⟩ z
    obtain ⟨M, rfl⟩ := toQuot_surjective X
    exact .of_full_of_faithful_of_isZero (isFinite R).ι _ ((Serre.isZero_q _).2 (((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right fin))

theorem exists_rep {h : isFinite R ((toQuot R).obj M)} {X : Spaces R} (φ : ⟨_, h⟩ ⟶ X) :
    ∃ (N : _) (f : M ⟶ N), len (kernel φ) = (elen (kernel f)).toReal ∧ ∀ {L} (k : L ⟶ M), k ≫ f = 0 → (toQuot R).map k ≫ φ.hom = 0 := by
  obtain ⟨X, _⟩ := X
  obtain ⟨N, rfl⟩ := toQuot_surjective X
  obtain ⟨Z, f, s, _, w⟩ := exists_fraction φ.hom
  exact ⟨Z, f, congrArg ENNReal.toReal (serreQuotientLength_congr (PreservesKernel.iso (isFinite R).ι φ ≪≫ (kernelCompMono φ.hom ((toQuot R).map s)).symm ≪≫
    kernelIsoOfEq w ≪≫ (PreservesKernel.iso (toQuot R) f).symm)), fun k z => by simp [← cancel_mono ((toQuot R).map s), w, ← Functor.map_comp, z]⟩

theorem isoError_toQuot (f : M ⟶ N) (h k) : isoError (homMk ((toQuot R).map f) : (⟨_, h⟩ : Spaces R) ⟶ ⟨_, k⟩) =
    (elen (kernel f)).toReal + (elen (cokernel f)).toReal :=
  let φ : (⟨_, h⟩ : Spaces R) ⟶ ⟨_, k⟩ := homMk ((toQuot R).map f)
  congrArg₂ (ENNReal.toReal · + ENNReal.toReal ·) (serreQuotientLength_congr (PreservesKernel.iso (isFinite R).ι φ ≪≫ (PreservesKernel.iso (toQuot R) f).symm))
    (serreQuotientLength_congr (PreservesCokernel.iso (isFinite R).ι φ ≪≫ (PreservesCokernel.iso (toQuot R) f).symm))

end FormsAsCovers.GenericFibreTheory.Rational
