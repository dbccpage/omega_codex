import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields _root_.ArtinAllFields.Cx

variable {K : Type} [Field K] [NumberField K] {S : Set (Pl K)}

theorem classFn_comp {Y Y' : Type} {la : (Af K)ˣ → Y} (h : IsClassFn S la) (g : Y → Y') : IsClassFn S (g ∘ la) :=
  ⟨h.smooth.comp g, fun x u => by simp [h.princ], fun x u m => by simp [h.unram x u m]⟩

theorem classFn_pair {Y Y' : Type} {f : (Af K)ˣ → Y} {g : (Af K)ˣ → Y'} (hf : IsClassFn S f) (hg : IsClassFn S g) :
    IsClassFn S fun z => (f z, g z) :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (((IsLocallyConstant.iff_eventually_eq _).1 hf.smooth x).and ((IsLocallyConstant.iff_eventually_eq _).1 hg.smooth x)).mono
        fun y h => Prod.ext h.1 h.2,
    fun x u => by simp [hf.princ, hg.princ], fun x u m => by simp [hf.unram x u m, hg.unram x u m]⟩

theorem classFn_pi {ι : Type} [Finite ι] {Y : Type} {f : ι → (Af K)ˣ → Y} (hf : ∀ a, IsClassFn S (f a)) :
    IsClassFn S fun z a => f a z :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (Filter.eventually_all.2 fun a => (IsLocallyConstant.iff_eventually_eq _).1 (hf a).smooth x).mono fun _ h => funext h,
    fun x u => funext fun a => (hf a).princ x u, fun x u m => funext fun a => (hf a).unram x u m⟩

theorem classFn_of_factor {Y Y' : Type} {Ψ : (Af K)ˣ → Y} (hΨ : IsClassFn S Ψ) {la : (Af K)ˣ → Y'} (h : ∀ z z', Ψ z = Ψ z' → la z = la z') :
    IsClassFn S la :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ((IsLocallyConstant.iff_eventually_eq _).1 hΨ.smooth x).mono fun y e => h y x e,
    fun x u => h _ _ (hΨ.princ x u), fun x u m => h _ _ (hΨ.unram x u m)⟩

end ArtinAllFieldsProofs.ClassFunctionLimit
