import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.EulerCharacteristic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.ElementwiseHomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.LefschetzTraceInvariance
open CategoryTheory Opposite ArtinAllFields.Tr

section iso
variable {W : Type} [CommRing W] {C D : ChainComplex (ModuleCat.{0} W) ℕ}

theorem finiteCoh_iff_of_iso {u : C ⟶ D} (hu : ∀ i, IsIso ((coh W i).map u.op)) : FiniteCoh C ↔ FiniteCoh D := by
  let e : ∀ i, (coh W i).obj (op D) ≃ₗ[W] (coh W i).obj (op C) := fun i =>
    haveI := hu i
    (asIso ((coh W i).map u.op)).toLinearEquiv
  constructor
  · rintro ⟨hf, d, hd⟩
    exact ⟨fun i => haveI := hf i; Module.Finite.equiv (e i).symm,
      d, fun i hi => haveI := hd i hi; (e i).toEquiv.subsingleton⟩
  · rintro ⟨hf, d, hd⟩
    exact ⟨fun i => haveI := hf i; Module.Finite.equiv (e i),
      d, fun i hi => haveI := hd i hi; (e i).symm.toEquiv.subsingleton⟩

theorem coh_map_eq_of_homotopy {f g : C ⟶ D} (h : Homotopy f g) (i : ℕ) :
    (coh W i).map f.op = (coh W i).map g.op :=
  (Functor.mapHomotopy ((linearYoneda W (ModuleCat.{0} W)).obj (ModuleCat.of W W)) h.op).homologyMap_eq i

theorem tr_conj {M N : Type} [AddCommGroup M] [Module W M] [AddCommGroup N] [Module W N]
    (e : M ≃ₗ[W] N) (g : M →ₗ[W] M) : tr (e.conj g) = tr g := by
  have : (e.conj g).dualMap = e.symm.dualMap.conj g.dualMap := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    simp [LinearEquiv.conj_apply, LinearMap.dualMap_apply, LinearEquiv.dualMap_apply]
  rw [tr, this, LinearMap.trace_conj']
  rfl

theorem lefschetz_eq_of_isIso_coh {u : C ⟶ D} (hu : ∀ i, IsIso ((coh W i).map u.op)) {f : C ⟶ C} {g : D ⟶ D}
    (h : Homotopy (f ≫ u) (u ≫ g)) : lefschetzNumber f = lefschetzNumber g := by
  refine finsum_congr fun i => congrArg ((-1 : W) ^ i * ·) ?_
  haveI := hu i
  let e := (asIso ((coh W i).map u.op)).toLinearEquiv
  have hc := coh_map_eq_of_homotopy h i
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at hc
  have : ((coh W i).map f.op).hom = e.conj ((coh W i).map g.op).hom := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact ConcreteCategory.congr_hom hc y
  rw [this, tr_conj]

end iso

section free
variable {W : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] {P : ChainComplex (ModuleCat.{0} W) ℕ}

theorem finite_cochains (hP : ∀ i, Module.Free W (P.X i)) (hP' : ∀ i, Module.Finite W (P.X i)) (i : ℕ) :
    Module.Finite W (((cochains W).obj (op P)).X i) :=
  haveI := hP i
  haveI := hP' i
  Module.Finite.equiv (ModuleCat.homLinearEquiv (S := W) (M := P.X i) (N := ModuleCat.of W W)).symm

theorem subsingleton_cochains (i : ℕ) (h : Subsingleton (P.X i)) : Subsingleton (((cochains W).obj (op P)).X i) :=
  ⟨fun a b => ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain rfl : x = 0 := @Subsingleton.elim _ h x 0
    exact (map_zero _).trans (map_zero _).symm)⟩

theorem finite_homology {K : CochainComplex (ModuleCat.{0} W) ℕ} (i : ℕ) [Module.Finite W (K.X i)] :
    Module.Finite W (K.homology i) :=
  haveI : Module.Finite W (K.cycles i) :=
    Module.Finite.of_injective (K.iCycles i).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  Module.Finite.of_surjective (K.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)

theorem subsingleton_homology {K : CochainComplex (ModuleCat.{0} W) ℕ} (i : ℕ) (h : Subsingleton (K.X i)) :
    Subsingleton (K.homology i) :=
  (subsingleton_homology_iff rfl rfl).2 fun x _ => ⟨0, Subsingleton.elim _ _⟩

theorem finiteCoh_of_free (hP : ∀ i, Module.Free W (P.X i)) (hP' : ∀ i, Module.Finite W (P.X i))
    (hd : ∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)) : FiniteCoh P := by
  obtain ⟨d, hd⟩ := hd
  exact ⟨fun i => haveI := finite_cochains hP hP' i; finite_homology (K := (cochains W).obj (op P)) i,
    d, fun i hi => subsingleton_homology (K := (cochains W).obj (op P)) i (subsingleton_cochains i (hd i hi))⟩

theorem lefschetz_eq_finsum_trace (hP : ∀ i, Module.Free W (P.X i)) (hP' : ∀ i, Module.Finite W (P.X i))
    (hd : ∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)) (f : P ⟶ P) :
    lefschetzNumber f = ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (f.f i).hom := by
  obtain ⟨d, hd⟩ := hd
  have e1 : lefschetzNumber f = ∑ i ∈ Finset.range d, (-1) ^ i * tr ((coh W i).map f.op).hom := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    push_neg at hle
    haveI : Subsingleton ((coh W i).obj (op P)) :=
      subsingleton_homology (K := (cochains W).obj (op P)) i (subsingleton_cochains i (hd i hle))
    refine hi ?_
    have : ((coh W i).map f.op).hom.dualMap = 0 := LinearMap.ext fun φ => LinearMap.ext fun x => by
      rw [LinearMap.dualMap_apply, Subsingleton.elim (((coh W i).map f.op).hom x) 0, map_zero]
      rfl
    show _ * tr _ = (0 : W)
    rw [tr, this, map_zero, mul_zero]
  have e2 : ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (f.f i).hom =
      ∑ i ∈ Finset.range d, (-1) ^ i * LinearMap.trace W _ (f.f i).hom := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    push_neg at hle
    haveI := hd i hle
    refine hi ?_
    show _ * _ = (0 : W)
    rw [Subsingleton.elim (f.f i).hom 0, map_zero, mul_zero]
  rw [e1, e2]
  apply IsFractionRing.injective W (FractionRing W)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  have hfin := finite_cochains hP hP'
  have hE := euler ((cochains W).obj (op P)) hfin d (fun i hi => subsingleton_cochains i (hd i hi))
    ((cochains W).map f.op)
  calc _ = ∑ i ∈ Finset.range d, (-1) ^ i * fractionFieldTrace ((coh W i).map f.op).hom := by
        refine Finset.sum_congr rfl fun i _ => ?_
        haveI : Module.Finite W ((coh W i).obj (op P)) :=
          haveI := hfin i
          finite_homology (K := (cochains W).obj (op P)) i
        rw [algebraMap_tr]
    _ = _ := hE.symm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : FractionRing W) ^ i * ·) ?_
        haveI := hP i
        haveI := hP' i
        let e : Module.Dual W (P.X i) ≃ₗ[W] ((cochains W).obj (op P)).X i :=
          (ModuleCat.homLinearEquiv (S := W) (M := P.X i) (N := ModuleCat.of W W)).symm
        haveI : Module.Free W (((cochains W).obj (op P)).X i) := Module.Free.of_equiv e
        haveI := hfin i
        rw [genericTrace_eq_trace_of_free]
        have : (((cochains W).map f.op).f i).hom = e.conj (f.f i).hom.dualMap := LinearMap.ext fun x => rfl
        rw [this, LinearMap.trace_conj']
        exact congrArg _ (LinearMap.trace_transpose' (f.f i).hom)

end free

end ArtinAllFieldsProofs.LefschetzTraceInvariance
