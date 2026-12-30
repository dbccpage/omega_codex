import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermSpectrum
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace GermFibreProduct
open GermRingSpectrum
set_option linter.unusedSectionVars false
variable {T T' Y : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  [TopologicalSpace Y] [CHaus Y]
instance lc_mono (t : T) : Mono (lc t) := by
  haveI := IsPreimmersion.of_isLocalization (R := C(T, ℂ)) (S := gm t) (RingHom.ker (ev0 t)).primeCompl
  unfold lc specMapOfRingHom₂; infer_instance
abbrev germFibreProduct₂ (φ : C(T', T)) (t : T) : SmallScheme₂ := pullback (spc φ) (lc t)
abbrev zj (φ : C(T', T)) (t : T) : germFibreProduct₂ φ t ⟶ SpecContinuousFunctions T' := pullback.fst _ _
abbrev zp (φ : C(T', T)) (t : T) : germFibreProduct₂ φ t ⟶ Sp (gm t) := pullback.snd _ _
theorem z_sq (φ : C(T', T)) (t : T) : IsPullback (zj φ t) (zp φ t) (spc φ) (lc t) :=
  IsPullback.of_hasPullback _ _
theorem qsC (T : Type) [TopologicalSpace T] : IsQuasiCompactSeparated (SpecContinuousFunctions T) := ⟨inferInstance, inferInstance⟩
theorem qsZ (φ : C(T', T)) (t : T) : IsQuasiCompactSeparated (germFibreProduct₂ φ t) := by
  haveI := qsC T'
  exact isQuasiCompactSeparated_of_isAffineHom (zj φ t)
theorem sep_fn {a b : T} (hab : a ≠ b) : ∃ h k : C(T, ℂ), h a = 1 ∧ k b = 1 ∧ h * k = 0 := by
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation hab
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := a)) (Set.disjoint_singleton_right.2 fun h => h ha)
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl
    (isClosed_singleton (x := b)) (Set.disjoint_singleton_right.2 fun h => h hb)
  refine ⟨⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
    ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩, ?_, ?_, ?_⟩
  · simp [hf1 (Set.mem_singleton a)]
  · simp [hg1 (Set.mem_singleton b)]
  · ext x
    by_cases hx : x ∈ U
    · have : x ∉ V := fun h => Set.disjoint_left.1 hUV hx h
      simp [hg0 this]
    · simp [hf0 hx]
abbrev wS (φ : C(T', T)) (t : T) (x : T') : SmallScheme₂ := pullback (zj φ t) (lc x)
theorem empty (φ : C(T', T)) (t : T) (x : T') (hx : φ x ≠ t) : IsEmpty (wS φ t x) := by
  obtain ⟨h, k, ht, hk, hhk⟩ := sep_fn hx.symm
  refine ⟨fun w => ?_⟩
  have e1 : (zj φ t).base ((pullback.fst (zj φ t) (lc x)).base w) =
      (lc x).base ((pullback.snd (zj φ t) (lc x)).base w) :=
    congrArg (fun f => f.base w) (pullback.condition (f := zj φ t) (g := lc x))
  set z := (pullback.fst (zj φ t) (lc x)).base w
  have e2 : (spc φ).base ((zj φ t).base z) = (lc t).base ((zp φ t).base z) :=
    congrArg (fun f => f.base z) (pullback.condition (f := spc φ) (g := lc t))
  have P1 := lc_le x ((pullback.snd (zj φ t) (lc x)).base w)
  have P2 := lc_le t ((zp φ t).base z)
  rw [← e2, e1] at P2
  set P := (lc x).base ((pullback.snd (zj φ t) (lc x)).base w)
  have h1 : ContinuousMap.compRightAlgHom ℂ ℂ φ h ∉ P.asIdeal := fun hm => by
    have := P2 (show h ∈ ((spc φ).base P).asIdeal from hm)
    simp [RingHom.mem_ker, ht] at this
  have h2 : ContinuousMap.compRightAlgHom ℂ ℂ φ k ∉ P.asIdeal := fun hm => by
    have := P1 hm
    simp [RingHom.mem_ker, hk] at this
  have h3 : ContinuousMap.compRightAlgHom ℂ ℂ φ h * ContinuousMap.compRightAlgHom ℂ ℂ φ k ∈ P.asIdeal := by
    rw [← map_mul, hhk, map_zero]; exact zero_mem _
  rcases P.isPrime.mem_or_mem h3 with h4 | h4
  · exact h1 h4
  · exact h2 h4
def germMap₂ (φ : C(T', T)) (x : T') : gm (φ x) →+* gm x :=
  IsLocalization.lift (M := (RingHom.ker (ev0 (φ x))).primeCompl) (S := gm (φ x))
    (g := (algebraMap C(T', ℂ) (gm x)).comp (ContinuousMap.compRightAlgHom ℂ ℂ φ).toRingHom) fun y =>
    IsLocalization.map_units (gm x) (⟨_, fun hm => y.2 (by simpa [RingHom.mem_ker] using hm)⟩ :
      (RingHom.ker (ev0 x)).primeCompl)
theorem germMap_comp_algebraMap (φ : C(T', T)) (x : T') : (germMap₂ φ x).comp (algebraMap C(T, ℂ) (gm (φ x))) =
    (algebraMap C(T', ℂ) (gm x)).comp (ContinuousMap.compRightAlgHom ℂ ℂ φ).toRingHom :=
  IsLocalization.lift_comp _
theorem factor (φ : C(T', T)) (t : T) (x : T') (hx : φ x = t) : ∃ l : Sp (gm x) ⟶ germFibreProduct₂ φ t, l ≫ zj φ t = lc x := by
  subst hx
  refine ⟨pullback.lift (lc x) (specMapOfRingHom₂ (germMap₂ φ x)) ?_, pullback.lift_fst _ _ _⟩
  unfold lc spc specMapOfRingHom₂
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, germMap_comp_algebraMap]
def fibreToGermFibreProduct (φ : C(T', T)) (t : T) (ι : C(Y, T')) (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t) : SpecContinuousFunctions Y ⟶ germFibreProduct₂ φ t :=
  pullback.lift (spc ι) (specStructureMap Y ≫ pt t) (by rw [h, Category.assoc, pt_lc])
theorem iz_comp_zj (φ : C(T', T)) (t : T) (ι : C(Y, T')) (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t) :
    fibreToGermFibreProduct φ t ι h ≫ zj φ t = spc ι := pullback.lift_fst _ _ _
theorem iz_comp_zp (φ : C(T', T)) (t : T) (ι : C(Y, T')) (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t) :
    fibreToGermFibreProduct φ t ι h ≫ zp φ t = specStructureMap Y ≫ pt t := pullback.lift_snd _ _ _
theorem isClosedImmersion_spc (ι : C(Y, T')) (hι : Function.Injective ι) : IsClosedImmersion (spc ι) := by
  apply IsClosedImmersion.spec_of_surjective
  intro f
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension (ι.continuous.isClosedEmbedding hι) f
  refine ⟨g, ?_⟩
  ext y
  simpa using DFunLike.congr_fun hg y
theorem isClosedImmersion_iz (φ : C(T', T)) (t : T) (ι : C(Y, T')) (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t)
    (hι : Function.Injective ι) : IsClosedImmersion (fibreToGermFibreProduct φ t ι h) := by
  have := isClosedImmersion_spc ι hι
  have : IsClosedImmersion (fibreToGermFibreProduct φ t ι h ≫ zj φ t) := by rw [iz_comp_zj]; infer_instance
  exact IsClosedImmersion.of_comp _ (zj φ t)
end GermFibreProduct
end UniformisedCohomology
