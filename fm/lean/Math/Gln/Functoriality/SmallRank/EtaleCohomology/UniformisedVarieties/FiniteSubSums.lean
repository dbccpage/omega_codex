import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.CartesianArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Stalks
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace FiniteSubsumColimit
open SheafMapAdditivity FinsuppComapSingle PointwiseMapSums
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {ι : Type} (q : ι → LocalHomeoOver T)

abbrev finiteSubfamily (J : Finset ι) : J → LocalHomeoOver T := fun j => q j

def emb (J : Finset ι) : (LocalHomeoOver.sigma (finiteSubfamily q J)).E → (LocalHomeoOver.sigma q).E := fun x => ⟨x.1.1, x.2⟩

theorem emb_cont (J : Finset ι) : Continuous (emb q J) :=
  continuous_sigma fun j => continuous_sigmaMk (σ := fun i => (q i).E)

theorem emb_inj (J : Finset ι) : Function.Injective (emb q J) := by
  rintro ⟨⟨j, hj⟩, x⟩ ⟨⟨j', hj'⟩, x'⟩ h
  simp only [emb, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq] at h
  subst h
  rfl

def embL {J J' : Finset ι} (h : J ≤ J') : (LocalHomeoOver.sigma (finiteSubfamily q J)).E → (LocalHomeoOver.sigma (finiteSubfamily q J')).E :=
  fun x => ⟨⟨x.1.1, h x.1.2⟩, x.2⟩

theorem continuous_subSumEmbedding_of_le {J J' : Finset ι} (h : J ≤ J') : Continuous (embL q h) := by
  show Continuous (fun x : Σ j : J, (q j).E => (⟨⟨x.1.1, h x.1.2⟩, x.2⟩ : Σ j : J', (q j).E))
  exact continuous_sigma fun j => by exact continuous_sigmaMk (σ := fun j : J' => (q j).E) (i := ⟨j.1, h j.2⟩)

variable (Λ) in
def FiniteSubSumFunctor : Finset ι ⥤ Sh Λ (SpecContinuousFunctions T) where
  obj J := P Λ (LocalHomeoOver.sigma (finiteSubfamily q J))
  map h := freeSheafPushforward (embL q (leOfHom h)) (continuous_subSumEmbedding_of_le q _) fun _ => rfl
  map_id J := freeSheafPushforward_id _
  map_comp h h' := (freeSheafPushforward_comp (Λ := Λ) (embL q (leOfHom h')) (continuous_subSumEmbedding_of_le q _) (fun _ => rfl)
    (embL q (leOfHom h)) (continuous_subSumEmbedding_of_le q _) (fun _ => rfl)).symm

variable (Λ) in
def subSumInclusion (J : Finset ι) : P Λ (LocalHomeoOver.sigma (finiteSubfamily q J)) ⟶ P Λ (LocalHomeoOver.sigma q) :=
  freeSheafPushforward (emb q J) (emb_cont q J) fun _ => rfl

variable (Λ) in
def co : Cocone (FiniteSubSumFunctor Λ q) where
  pt := P Λ (LocalHomeoOver.sigma q)
  ι := { app := fun J => subSumInclusion Λ q J
         naturality := fun J J' h => (freeSheafPushforward_comp (Λ := Λ) (emb q J') (emb_cont q _) (fun _ => rfl)
           (embL q (leOfHom h)) (continuous_subSumEmbedding_of_le q _) (fun _ => rfl)).trans (Category.comp_id _).symm }

end FiniteSubsumColimit
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace SubsumStalkComparison
open SheafMapAdditivity FinsuppComapSingle PointwiseMapSums FiniteSubsumColimit
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {ι : Type} (q : ι → LocalHomeoOver T)

variable (Λ) in
def cmp : colimit (FiniteSubSumFunctor Λ q) ⟶ P Λ (LocalHomeoOver.sigma q) := colimit.desc _ (co Λ q)

theorem ι_cmp (J : Finset ι) : colimit.ι (FiniteSubSumFunctor Λ q) J ≫ cmp Λ q = subSumInclusion Λ q J := colimit.ι_desc _ _

theorem stalk_subSumInclusion (t : T) (J : Finset ι) (z) :
    ((FreeSheafStalks.stalkEquiv Λ (LocalHomeoOver.sigma q) t) ((stalk Λ (evalPoint t)).map (subSumInclusion Λ q J) z) : (LocalHomeoOver.sigma q).E →₀ Λ) =
      Finsupp.mapDomain (emb q J) (FreeSheafStalks.stalkEquiv Λ (LocalHomeoOver.sigma (finiteSubfamily q J)) t z : _) :=
  FreeSheafStalks.stalkEquiv_pHom (Finsupp.lmapDomain Λ Λ (emb q J)) (good_mapDomain _ (emb_cont q J) (fun _ => rfl)) t z

open scoped Classical in
theorem stalk_cmp_iso (t : T) : IsIso ((stalk Λ (evalPoint t)).map (cmp Λ q)) := by
  have e : ∀ J, (stalk Λ (evalPoint t)).map (subSumInclusion Λ q J) =
      (stalk Λ (evalPoint t)).map (colimit.ι (FiniteSubSumFunctor Λ q) J) ≫ (stalk Λ (evalPoint t)).map (cmp Λ q) := fun J => by
    rw [← Functor.map_comp, ι_cmp]; rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have hc := isColimitOfPreserves (stalk Λ (evalPoint t)) (colimit.isColimit (FiniteSubSumFunctor Λ q))
    obtain ⟨J, w', rfl⟩ := Concrete.isColimit_exists_rep _ hc w
    have h1 : (stalk Λ (evalPoint t)).map (subSumInclusion Λ q J) w' = 0 := by
      rw [e J]; exact hw
    have h2 := stalk_subSumInclusion q t J w'
    rw [h1, map_zero, ZeroMemClass.coe_zero] at h2
    have h3 : FreeSheafStalks.stalkEquiv Λ (LocalHomeoOver.sigma (finiteSubfamily q J)) t w' = 0 :=
      Subtype.ext ((Finsupp.mapDomain_injective (emb_inj q J)) (h2.symm.trans Finsupp.mapDomain_zero.symm))
    have h4 : w' = 0 := (FreeSheafStalks.stalkEquiv Λ _ t).map_eq_zero_iff.1 h3
    exact (congrArg _ h4).trans (map_zero _)
  · intro z
    let y : (LocalHomeoOver.sigma q).E →₀ Λ := FreeSheafStalks.stalkEquiv Λ (LocalHomeoOver.sigma q) t z
    have hyF : (y.support : Set _) ⊆ (LocalHomeoOver.sigma q).q ⁻¹' {t} :=
      (Finsupp.mem_supported Λ _).1 ((FreeSheafStalks.stalkEquiv Λ _ t z).2)
    let J : Finset ι := y.support.image Sigma.fst
    have hsub : (y.support : Set _) ⊆ Set.range (emb q J) := fun x hx =>
      ⟨⟨⟨x.1, Finset.mem_image_of_mem _ hx⟩, x.2⟩, rfl⟩
    let y' := Finsupp.comapDomain (emb q J) y (emb_inj q J).injOn
    have hy' : Finsupp.mapDomain (emb q J) y' = y := Finsupp.mapDomain_comapDomain _ (emb_inj q J) _ hsub
    have hy'F : y' ∈ Fib (LocalHomeoOver.sigma (finiteSubfamily q J)) t := by
      refine (Finsupp.mem_supported Λ _).2 fun x hx => ?_
      exact hyF (Finsupp.mem_support_iff.2 (by simpa [y', Finsupp.comapDomain_apply] using hx))
    refine ⟨(stalk Λ (evalPoint t)).map (colimit.ι (FiniteSubSumFunctor Λ q) J) ((FreeSheafStalks.stalkEquiv Λ _ t).symm ⟨y', hy'F⟩), ?_⟩
    have h5 : (stalk Λ (evalPoint t)).map (cmp Λ q) ((stalk Λ (evalPoint t)).map (colimit.ι (FiniteSubSumFunctor Λ q) J)
        ((FreeSheafStalks.stalkEquiv Λ _ t).symm ⟨y', hy'F⟩)) =
        (stalk Λ (evalPoint t)).map (subSumInclusion Λ q J) ((FreeSheafStalks.stalkEquiv Λ _ t).symm ⟨y', hy'F⟩) := by
      rw [e J]; rfl
    rw [h5]
    apply (FreeSheafStalks.stalkEquiv Λ (LocalHomeoOver.sigma q) t).injective
    apply Subtype.ext
    rw [stalk_subSumInclusion, LinearEquiv.apply_symm_apply]
    exact hy'

end SubsumStalkComparison
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace SubsumComparisonBijection
open SheafMapAdditivity PointwiseMapSums FiniteSubsumColimit SubsumStalkComparison
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {ι : Type} [DecidableEq ι]
  (q : ι → LocalHomeoOver T)

theorem cmp_bij (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (m : ℤ) : Function.Bijective (shA (cmp Λ q) m) :=
  closedPointIsoCriterion₂ T 0 _ _ _ (bounded_single₂ _) (bounded_single₂ _) (StalkwiseIsomorphism.cIso_of_stalk _ (stalk_cmp_iso q)) m m (by omega)

theorem inc_comp_subSumInclusion (J : Finset ι) (j : J) : inc Λ (finiteSubfamily q J) j ≫ subSumInclusion Λ q J = inc Λ q j.1 :=
  freeSheafPushforward_comp (Λ := Λ) (emb q J) (emb_cont q J) (fun _ => rfl) (sk (finiteSubfamily q J) j)
    (continuous_sigmaMk (σ := fun j : J => (q j).E)) (fun _ => rfl)

variable (Λ) in
abbrev subSumTransition {J J' : Finset ι} (h : J ≤ J') : P Λ (LocalHomeoOver.sigma (finiteSubfamily q J)) ⟶ P Λ (LocalHomeoOver.sigma (finiteSubfamily q J')) :=
  freeSheafPushforward (embL q h) (continuous_subSumEmbedding_of_le q h) fun _ => rfl

theorem inc_map {J J' : Finset ι} (h : J ≤ J') (j : J) :
    inc Λ (finiteSubfamily q J) j ≫ subSumTransition Λ q h = inc Λ (finiteSubfamily q J') ⟨j.1, h j.2⟩ :=
  freeSheafPushforward_comp (Λ := Λ) (embL q h) (continuous_subSumEmbedding_of_le q _) (fun _ => rfl) (sk (finiteSubfamily q J) j)
    (continuous_sigmaMk (σ := fun j : J => (q j).E)) (fun _ => rfl)

variable (Λ) in
abbrev Φ (m : ℤ) := DirectSum.toModule Λ ι (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m) fun i => shA (inc Λ q i) m

variable (Λ) in
abbrev ΦJ (J : Finset ι) (m : ℤ) :=
  DirectSum.toModule Λ J (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma (finiteSubfamily q J))) m) fun j => shA (inc Λ (finiteSubfamily q J) j) m

variable (Λ) in
def R (J : Finset ι) (m : ℤ) : (DirectSum J fun j => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q j)) m) →ₗ[Λ] DirectSum ι fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m :=
  DirectSum.toModule Λ J _ fun j => DirectSum.lof Λ ι (fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m) j.1

variable (Λ) in
def SubSumReindexing {J J' : Finset ι} (h : J ≤ J') (m : ℤ) :
    (DirectSum J fun j => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q j)) m) →ₗ[Λ] DirectSum J' fun j => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q j)) m :=
  DirectSum.toModule Λ J _ fun j => DirectSum.lof Λ J' (fun j => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q j)) m) ⟨j.1, h j.2⟩

theorem subSumInclusion_cohomology_comm (J : Finset ι) (m : ℤ) : shA (subSumInclusion Λ q J) m ∘ₗ ΦJ Λ q J m = Φ Λ q m ∘ₗ R Λ q J m := by
  refine DirectSum.linearMap_ext Λ fun j => LinearMap.ext fun y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof, R]
  rw [← sheafCohomologyMap_comp, inc_comp_subSumInclusion]

theorem map_ΦJ {J J' : Finset ι} (h : J ≤ J') (m : ℤ) :
    shA (subSumTransition Λ q h) m ∘ₗ ΦJ Λ q J m = ΦJ Λ q J' m ∘ₗ SubSumReindexing Λ q h m := by
  refine DirectSum.linearMap_ext Λ fun j => LinearMap.ext fun y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof, SubSumReindexing]
  rw [← sheafCohomologyMap_comp, inc_map]

theorem subSumMap_comp_transition {J J' : Finset ι} (h : J ≤ J') (m : ℤ) : R Λ q J' m ∘ₗ SubSumReindexing Λ q h m = R Λ q J m := by
  refine DirectSum.linearMap_ext Λ fun j => LinearMap.ext fun y => ?_
  simp [R, SubSumReindexing]

end SubsumComparisonBijection
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace SumCohomologyBijection
open SheafMapAdditivity PointwiseMapSums FiniteSubsumColimit SubsumStalkComparison SubsumComparisonBijection
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {ι : Type} [DecidableEq ι]
  (q : ι → LocalHomeoOver T)

theorem cmp_ι (J : Finset ι) (m : ℤ) (z : EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma (finiteSubfamily q J))) m) :
    shA (cmp Λ q) m ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (colimit.ι (FiniteSubSumFunctor Λ q) J))).act z m) = shA (subSumInclusion Λ q J) m z :=
  (sheafCohomologyMap_comp (colimit.ι (FiniteSubSumFunctor Λ q) J) (cmp Λ q) m z).symm.trans (by rw [ι_cmp]; rfl)

theorem exists_R (m : ℤ) (x : DirectSum ι fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m) :
    ∃ (J : Finset ι) (x' : DirectSum J fun j => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q j)) m), R Λ q J m x' = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, 0, map_zero _⟩
  | of i y =>
    refine ⟨{i}, DirectSum.lof Λ _ (fun j : ({i} : Finset ι) => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q j)) m) ⟨i, Finset.mem_singleton_self i⟩ y, ?_⟩
    simp only [R, DirectSum.toModule_lof]
    rfl
  | add x y hx hy =>
    obtain ⟨J, x', rfl⟩ := hx
    obtain ⟨K, y', rfl⟩ := hy
    refine ⟨J ∪ K, SubSumReindexing Λ q Finset.subset_union_left m x' + SubSumReindexing Λ q Finset.subset_union_right m y', ?_⟩
    rw [map_add, ← LinearMap.comp_apply, subSumMap_comp_transition, ← LinearMap.comp_apply, subSumMap_comp_transition]

theorem sum_surj (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (m : ℤ) : Function.Surjective (Φ Λ q m) := by
  intro c
  obtain ⟨c₁, rfl⟩ := (cmp_bij q closedPointIsoCriterion₂ m).2 c
  obtain ⟨J, c₂, rfl⟩ := colim_surj (FiniteSubSumFunctor Λ q) _ (colimit.isColimit _) m c₁
  obtain ⟨x, rfl⟩ := (sum_fin (finiteSubfamily q J) m).2 c₂
  refine ⟨R Λ q J m x, ?_⟩
  rw [← LinearMap.comp_apply, ← subSumInclusion_cohomology_comm, LinearMap.comp_apply, ← cmp_ι]
  rfl

theorem sum_inj (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (m : ℤ) : Function.Injective (Φ Λ q m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨J, x', rfl⟩ := exists_R q m x
  have h1 : shA (subSumInclusion Λ q J) m (ΦJ Λ q J m x') = 0 := by
    rw [← LinearMap.comp_apply, subSumInclusion_cohomology_comm]; exact hx
  rw [← cmp_ι] at h1
  have h2 := (cmp_bij q closedPointIsoCriterion₂ m).1 (h1.trans (map_zero _).symm)
  obtain ⟨J', h, h3⟩ := colim_inj (FiniteSubSumFunctor Λ q) _ (colimit.isColimit _) m J _ h2
  have h4 : ΦJ Λ q J' m (SubSumReindexing Λ q (leOfHom h) m x') = 0 := by
    rw [← LinearMap.comp_apply, ← map_ΦJ]; exact h3
  have h5 := (sum_fin (finiteSubfamily q J') m).1 (h4.trans (map_zero _).symm)
  rw [← subSumMap_comp_transition q (leOfHom h) m, LinearMap.comp_apply, h5, map_zero]

end SumCohomologyBijection
theorem stSum {Λ : Type} [CommRing Λ] (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) : StSum Λ :=
  fun _ _ _ _ _ q m => ⟨SumCohomologyBijection.sum_inj q closedPointIsoCriterion₂ m, SumCohomologyBijection.sum_surj q closedPointIsoCriterion₂ m⟩
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace LiftedPointRestriction
section
variable {X Y : SmallScheme₂} (f : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
  (x : Spec (.of Ω) ⟶ Y)

def liftPt (hx : s ≫ f = x) {V : Y.Etale} (e : (Scheme.pointSmallEtale x).fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V) :=
  Over.homMk ((etaleBaseChange_isPullback f V).lift e.left s ((Over.w e).trans hx.symm)) ((etaleBaseChange_isPullback f V).lift_snd _ _ _)

theorem liftPt_fst (hx : s ≫ f = x) {V : Y.Etale} (e : (Scheme.pointSmallEtale x).fiber.obj V) :
    (liftPt f s x hx e).left ≫ etaleBaseChangeFst f V = e.left := (etaleBaseChange_isPullback f V).lift_fst _ _ _

def dnPt (hx : s ≫ f = x) {V : Y.Etale} (e : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V)) :
    (Scheme.pointSmallEtale x).fiber.obj V :=
  Over.homMk (e.left ≫ etaleBaseChangeFst f V) ((Category.assoc _ _ _).trans
    ((congrArg (e.left ≫ ·) (etaleBaseChange_isPullback f V).w).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (Over.w e)).trans hx))))

theorem pt_ext {V : Y.Etale} {e e' : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V)}
    (h : e.left ≫ etaleBaseChangeFst f V = e'.left ≫ etaleBaseChangeFst f V) : e = e' := by
  apply Over.OverMorphism.ext
  exact (etaleBaseChange_isPullback f V).hom_ext h ((Over.w e).trans (Over.w e').symm)

theorem lift_map (hx : s ≫ f = x) {V V' : Y.Etale} (p : V' ⟶ V) (e : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V))
    (y : (Scheme.pointSmallEtale x).fiber.obj V')
    (hy : (Scheme.pointSmallEtale x).fiber.map p y = dnPt f s x hx e) :
    (Scheme.pointSmallEtale s).fiber.map ((bcE f).map p) (liftPt f s x hx y) = e := by
  apply pt_ext
  refine (Category.assoc _ _ _).trans ((congrArg ((liftPt f s x hx y).left ≫ ·) (etaleBaseChange_map_fst f p)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ p.left) (liftPt_fst f s x hx y)).trans ?_
  exact congrArg CommaMorphism.left hy
end

section
variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] {Λ : Type} [CommRing Λ]
  (φ : C(T', T)) (q : LocalHomeoOver T)

def pr : (q.pull φ).E → q.E := fun p => p.1.2

theorem fibreRestrict_single_of_eq (t' : T') (e : q.E) (c : Λ) (h : φ t' = q.q e) :
    fibreRestrict Λ φ q t' (Finsupp.single e c) = (Finsupp.single (⟨(t', e), h⟩ : (q.pull φ).E) c) := by
  rw [LocalHomeoPullback.fibreRestrict_single, dif_pos h]

theorem fibreRestrict_single_of_ne (t' : T') (e : q.E) (c : Λ) (h : ¬φ t' = q.q e) :
    fibreRestrict Λ φ q t' (Finsupp.single e c) = 0 := by
  rw [LocalHomeoPullback.fibreRestrict_single, dif_neg h]; rfl

open scoped Classical in
theorem mapDomain_fibreRestrict (t' : T') (x : q.E →₀ Λ) :
    Finsupp.mapDomain (pr φ q) (fibreRestrict Λ φ q t' x) = x.filter (fun e => φ t' = q.q e) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add a b ha hb => rw [map_add, Finsupp.mapDomain_add, ha, hb, Finsupp.filter_add]
  | single e c =>
    by_cases h : φ t' = q.q e
    · rw [fibreRestrict_single_of_eq φ q t' e c h, Finsupp.filter_single_of_pos (fun e => φ t' = q.q e) h]
      exact Finsupp.mapDomain_single
    · rw [fibreRestrict_single_of_ne φ q t' e c h, Finsupp.filter_single_of_neg (fun e => φ t' = q.q e) h]
      exact Finsupp.mapDomain_zero

theorem mapDomain_fibreRestrict_of_mem (t' : T') {x : q.E →₀ Λ} (hx : x ∈ Fib q (φ t')) :
    Finsupp.mapDomain (pr φ q) (fibreRestrict Λ φ q t' x) = x := by
  classical
  rw [mapDomain_fibreRestrict, Finsupp.filter_eq_self_iff]
  intro e he
  have h : (e : q.E) ∈ (x.support : Set q.E) := Finsupp.mem_support_iff.2 he
  exact ((Finsupp.mem_supported Λ x).1 hx h).symm

theorem eq_zero_of_fibreRestrict_eq_zero (t' : T') {x : q.E →₀ Λ} (hx : x ∈ Fib q (φ t')) (h0 : fibreRestrict Λ φ q t' x = 0) : x = 0 := by
  rw [← mapDomain_fibreRestrict_of_mem φ q t' hx, h0, Finsupp.mapDomain_zero]

open scoped Classical in
theorem fibreRestrict_mapDomain (t' : T') {y : (q.pull φ).E →₀ Λ} (hy : y ∈ Fib (q.pull φ) t') :
    fibreRestrict Λ φ q t' (Finsupp.mapDomain (pr φ q) y) = y := by
  have hs := (Finsupp.mem_supported Λ y).1 hy
  calc fibreRestrict Λ φ q t' (Finsupp.mapDomain (pr φ q) y)
      = ∑ p ∈ y.support, fibreRestrict Λ φ q t' (Finsupp.single (pr φ q p) (y p)) := by
        rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
    _ = ∑ p ∈ y.support, Finsupp.single p (y p) := Finset.sum_congr rfl fun p hp => by
        have hp1 : p.1.1 = t' := hs hp
        have h : φ t' = q.q (pr φ q p) := hp1 ▸ p.2
        rw [fibreRestrict_single_of_eq φ q t' _ _ h]
        exact congrArg (fun z => Finsupp.single z (y p)) (Subtype.ext (Prod.ext hp1.symm rfl))
    _ = y := Finsupp.sum_single y

theorem mapDomain_mem (t' : T') {y : (q.pull φ).E →₀ Λ} (hy : y ∈ Fib (q.pull φ) t') :
    Finsupp.mapDomain (pr φ q) y ∈ Fib q (φ t') := by
  classical
  have hs := (Finsupp.mem_supported Λ y).1 hy
  refine (Finsupp.mem_supported Λ _).2 fun e he => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
  have hp1 : p.1.1 = t' := hs hp
  show q.q p.1.2 = φ t'
  rw [← hp1]; exact p.2.symm
end

end LiftedPointRestriction
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace RhoStalkBijectivity
open CartesianAtPoint LiftedPointRestriction BasicOpenRestriction
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  (φ : C(T', T)) (q : LocalHomeoOver T)

def topPt (t : T) : (smallEtaleEvalPoint t).fiber.obj (top (SpecContinuousFunctions T)) := Over.homMk (evalPoint t) (Category.comp_id _)

theorem over_ptOf (t' : T') {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t').fiber.obj ((bcE (spc φ)).obj V)) :
    CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w (ptOf e) =
      ptOf (dnPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') e) := rfl

theorem value_rho (t' : T') {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t').fiber.obj ((bcE (spc φ)).obj V))
    (f : (P Λ q).obj.obj (op V)) :
    (((rho (Λ := Λ) φ q).hom.app (op V) f).1 (ptOf e) : (q.pull φ).E →₀ Λ) =
      fibreRestrict Λ φ q t' (f.1 (ptOf (dnPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') e))) := by
  show fibreRestrict Λ φ q (ptOf e).tp _ = _
  rw [ptOf_tp_eq, ← over_ptOf]

theorem rho_hs (t' : T') (g : (stalk Λ (evalPoint t')).obj (P Λ (q.pull φ))) :
    ∃ (V : (SpecContinuousFunctions T).Etale) (e : (smallEtaleEvalPoint t').fiber.obj ((bcE (spc φ)).obj V)) (f : (P Λ q).obj.obj (op V)),
      (smallEtaleEvalPoint t').toPresheafFiber _ e (P Λ (q.pull φ)).obj ((rho (Λ := Λ) φ q).hom.app (op V) f) = g := by
  let y : (q.pull φ).E →₀ Λ := FreeSheafStalks.stalkEquiv Λ (q.pull φ) t' g
  have hy : y ∈ Fib (q.pull φ) t' := (FreeSheafStalks.stalkEquiv Λ (q.pull φ) t' g).2
  obtain ⟨W, -, e', f, -, hf⟩ := FreeSheafStalks.exists_germ q (topPt (φ t')) (mapDomain_mem φ q t' hy)
  refine ⟨W, liftPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') e', f, ?_⟩
  apply (FreeSheafStalks.stalkEquiv Λ (q.pull φ) t').injective
  apply Subtype.ext
  refine (FreeSheafStalks.stalkEquiv_germ (q.pull φ) _ _).trans ?_
  refine (value_rho φ q t' _ f).trans ?_
  have e1 : dnPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t')
      (liftPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') e') = e' :=
    Over.OverMorphism.ext (liftPt_fst _ _ _ _ _)
  have e2 : f.1 (ptOf (dnPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t')
      (liftPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') e'))) = Finsupp.mapDomain (pr φ q) y := by
    rw [e1]; exact hf
  exact (congrArg (fibreRestrict Λ φ q t') e2).trans (fibreRestrict_mapDomain φ q t' hy)

theorem rho_hi (t' : T') (V : (SpecContinuousFunctions T).Etale) (e : (smallEtaleEvalPoint t').fiber.obj ((bcE (spc φ)).obj V))
    (f : (P Λ q).obj.obj (op V))
    (h0 : (smallEtaleEvalPoint t').toPresheafFiber _ e (P Λ (q.pull φ)).obj ((rho (Λ := Λ) φ q).hom.app (op V) f) = 0) :
    ∃ (V' : (SpecContinuousFunctions T).Etale) (p : V' ⟶ V) (e' : (smallEtaleEvalPoint t').fiber.obj ((bcE (spc φ)).obj V')),
      (smallEtaleEvalPoint t').fiber.map ((bcE (spc φ)).map p) e' = e ∧ (P Λ q).obj.map p.op f = 0 := by
  let e₁ := dnPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') e
  have h1 : fibreRestrict Λ φ q t' (f.1 (ptOf e₁)) = 0 := by
    refine (value_rho φ q t' e f).symm.trans ?_
    have := FreeSheafStalks.stalkEquiv_germ (Λ := Λ) (q.pull φ) e ((rho (Λ := Λ) φ q).hom.app (op V) f)
    rw [show (smallEtaleEvalPoint t').toPresheafFiber _ e (Pre Λ (q.pull φ)) ((rho (Λ := Λ) φ q).hom.app (op V) f) = 0 from h0] at this
    exact this.symm.trans (congrArg Subtype.val ((FreeSheafStalks.stalkEquiv Λ (q.pull φ) t').map_zero))
  have h2 := eq_zero_of_fibreRestrict_eq_zero φ q t' (FreeSheafStalks.val_mem q e₁ f) h1
  have h3 := FreeSheafStalks.germ_zero (Λ := Λ) q e₁ f h2
  have h4 : (smallEtaleEvalPoint (φ t')).toPresheafFiber V e₁ (Pre Λ q) f = (smallEtaleEvalPoint (φ t')).toPresheafFiber V e₁ (Pre Λ q) 0 := by
    rw [h3, map_zero]
  obtain ⟨V', p, y, hy, hz⟩ := (GrothendieckTopology.Point.toPresheafFiber_eq_iff' _ _ _ _ _).1 h4
  refine ⟨V', p, liftPt (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') y, lift_map _ _ _ _ p e y hy, ?_⟩
  rw [map_zero] at hz
  exact hz

end RhoStalkBijectivity
theorem stRes (Λ : Type) [CommRing Λ] : StRes Λ := fun T T' _ _ _ _ φ q t' =>
  CartesianAtPoint.isCartesianOfDegree_comp_ofSh (spc φ) _ t' (CartesianAtPoint.stalk_iso (spc φ) (evalPoint t') (rho φ q)
    (fun g => RhoStalkBijectivity.rho_hs φ q t' g) (fun V e f h => RhoStalkBijectivity.rho_hi φ q t' V e f h))
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace DiscreteFibreCompactum
open LiftedPointRestriction BasicOpenRestriction LocalHomeoPullback
section fibre
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) (t : T)

abbrev FibreOverPoint : Set T' := φ ⁻¹' {t}

instance compactHausdorff_Fb : CHaus (FibreOverPoint φ t) := CHaus.closed (isClosed_singleton.preimage φ.continuous)

abbrev ιF : C(FibreOverPoint φ t, T') := incl (FibreOverPoint φ t)

include h in
theorem exists_N (e : q.E) : ∃ N : Set q.E, IsOpen N ∧ e ∈ N ∧ Set.InjOn (φ ∘ q.q) N ∧ IsOpen (q.q '' N) := by
  obtain ⟨f₁, he₁, h₁⟩ := h e
  obtain ⟨f₂, he₂, h₂⟩ := q.loc e
  refine ⟨f₁.source ∩ f₂.source, f₁.open_source.inter f₂.open_source, ⟨he₁, he₂⟩, ?_, ?_⟩
  · rw [h₁]; exact f₁.injOn.mono Set.inter_subset_left
  · rw [h₂]; exact f₂.isOpen_image_of_subset_source (f₁.open_source.inter f₂.open_source) Set.inter_subset_right

include h in
theorem iso_pt (p : (q.pull (ιF φ t)).E) : IsOpen ({(q.pull (ιF φ t)).q p} : Set (FibreOverPoint φ t)) := by
  obtain ⟨⟨y, e⟩, hp⟩ := p
  obtain ⟨N, hN, heN, hinj, hqN⟩ := exists_N φ q h e
  have hs : ({y} : Set (FibreOverPoint φ t)) = ιF φ t ⁻¹' (q.q '' N) := by
    ext y'
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro rfl; exact ⟨e, heN, hp.symm⟩
    · rintro ⟨e', he', hq⟩
      have h1 : φ (q.q e') = t := by rw [hq]; exact y'.2
      have h2 : φ (q.q e) = t := by rw [← show _ = q.q e from hp]; exact y.2
      have h3 : e' = e := hinj he' heN (h1.trans h2.symm)
      subst h3
      exact Subtype.ext (hq.symm.trans (show _ = q.q e' from hp).symm)
  show IsOpen ({y} : Set (FibreOverPoint φ t))
  rw [hs]; exact hqN.preimage (ιF φ t).continuous

include h in
theorem disc : DiscreteTopology (q.pull (ιF φ t)).E := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨⟨y, e⟩, hp⟩
  obtain ⟨N, hN, heN, hinj, -⟩ := exists_N φ q h e
  have hs : ({⟨(y, e), hp⟩} : Set (q.pull (ιF φ t)).E) = (fun p' : (q.pull (ιF φ t)).E => p'.1.2) ⁻¹' N := by
    ext ⟨⟨y', e'⟩, hp'⟩
    refine ⟨fun h0 => ?_, fun he' => ?_⟩
    · have h0' : (⟨(y', e'), hp'⟩ : (q.pull (ιF φ t)).E) = ⟨(y, e), hp⟩ := h0
      have h1 : e' = e := congrArg (fun p' : (q.pull (ιF φ t)).E => p'.1.2) h0'
      show e' ∈ N
      rw [h1]; exact heN
    · have he' : e' ∈ N := he'
      show (⟨(y', e'), hp'⟩ : (q.pull (ιF φ t)).E) = ⟨(y, e), hp⟩
      have h1 : φ (q.q e') = t := by rw [← show _ = q.q e' from hp']; exact y'.2
      have h2 : φ (q.q e) = t := by rw [← show _ = q.q e from hp]; exact y.2
      have h3 : e' = e := hinj he' heN (h1.trans h2.symm)
      subst h3
      exact Subtype.ext (Prod.ext (Subtype.ext ((show _ = q.q e' from hp').trans (show _ = q.q e' from hp).symm)) rfl)
  rw [hs]
  exact hN.preimage (continuous_snd.comp continuous_subtype_val)
end fibre

end DiscreteFibreCompactum
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace ClosedPointSections
open LiftedPointRestriction DiscreteFibreCompactum BasicOpenRestriction LocalHomeoPullback
section point
variable {Y : Type} [TopologicalSpace Y] [CHaus Y] {Λ : Type} [CommRing Λ]

def cp (y : Y) : CPt (top (SpecContinuousFunctions Y)) := ⟨evalPoint y, y, Category.comp_id _⟩

theorem tp_cp_eq (y : Y) : (cp y).tp = y :=
  evalPoint_inj ((cp y).complexPoint_comp_eq_evalPoint.symm.trans (Category.comp_id _))

theorem cp_tp_eq (w : CPt (top (SpecContinuousFunctions Y))) : cp w.tp = w :=
  Subtype.ext ((Category.comp_id _).symm.trans w.complexPoint_comp_eq_evalPoint).symm

theorem continuous_toComplexPoint : Continuous (cp : Y → CPt (top (SpecContinuousFunctions Y))) := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun y : Y => ((evalPoint y).base (IsLocalRing.closedPoint ℂ) : PrimeSpectrum C(Y, ℂ))
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 ?_
  rintro _ ⟨r, rfl⟩
  have : (fun y : Y => ((evalPoint y).base (IsLocalRing.closedPoint ℂ) : PrimeSpectrum C(Y, ℂ))) ⁻¹'
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum C(Y, ℂ))) = r ⁻¹' {0}ᶜ := by
    ext y
    exact ClosedPointProjection.notMem_evalPoint_closedPoint_iff y r
  have key := r.continuous.isOpen_preimage _ (isOpen_compl_singleton (x := (0 : ℂ)))
  rw [← this] at key
  exact key

theorem fin_supp (p : LocalHomeoOver Y) (hiso : ∀ e, IsOpen ({p.q e} : Set Y)) (g : CPt (top (SpecContinuousFunctions Y)) → (p.E →₀ Λ))
    (hg : Good Λ p g) : ∃ F : Finset Y, ∀ y ∉ F, g (cp y) = 0 := by
  have key : ∀ y : Y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ (W = {y} ∨ ∀ y' ∈ W, g (cp y') = 0) := by
    intro y
    by_cases hy : ∃ e, p.q e = y
    · obtain ⟨e, rfl⟩ := hy
      exact ⟨_, hiso e, rfl, Or.inl rfl⟩
    · obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hg (cp y)
      have hn : n = 0 := by
        by_contra hn0
        have hy' : y ∈ U := tp_cp_eq y ▸ hOU _ hv
        exact hy ⟨σ ⟨0, Nat.pos_of_ne_zero hn0⟩ y, (hσ _).2 y hy'⟩
      subst hn
      refine ⟨cp ⁻¹' O, hO.preimage continuous_toComplexPoint, hv, Or.inr fun y' hy' => ?_⟩
      rw [he _ hy']
      simp
  choose W hWo hWm hW using key
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover W fun y => (hWo y).mem_nhds (hWm y)
  refine ⟨S, fun y hy => ?_⟩
  have hmem : y ∈ ⋃ x ∈ S, W x := hS ▸ Set.mem_univ y
  obtain ⟨y₀, hy₀, hyW⟩ := Set.mem_iUnion₂.1 hmem
  rcases hW y₀ with h1 | h1
  · rw [h1] at hyW
    exact absurd (Set.mem_singleton_iff.1 hyW ▸ hy₀) hy
  · exact h1 y hyW
end point

section fibre
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) (t : T)

theorem res_zero {Y : Type} [TopologicalSpace Y] (ι : C(Y, T')) (y : Y) {s : T'} {x : q.E →₀ Λ}
    (hx : x ∈ Fib q s) (hne : ι y ≠ s) : fibreRestrict Λ ι q y x = 0 := by
  have hs := (Finsupp.mem_supported Λ x).1 hx
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun e he => fibreRestrict_single_of_ne ι q y e _ fun h1 => hne (h1.trans (hs he))

theorem x_zero {x : q.E →₀ Λ} (hx : x ∈ Fib (q.push φ h) t)
    (h0 : ∀ y : FibreOverPoint φ t, fibreRestrict Λ (ιF φ t) q y x = 0) : x = 0 := by
  classical
  have hs := (Finsupp.mem_supported Λ x).1 hx
  ext e
  by_contra hne
  have he : e ∈ x.support := Finsupp.mem_support_iff.2 hne
  have h1 : q.q e ∈ FibreOverPoint φ t := hs he
  have h2 := mapDomain_fibreRestrict (ιF φ t) q ⟨q.q e, h1⟩ x
  rw [h0, Finsupp.mapDomain_zero] at h2
  have h3 := congrArg (fun z : q.E →₀ Λ => z e) h2
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h3
  rw [Finsupp.filter_apply_pos (fun e' => (ιF φ t) ⟨q.q e, h1⟩ = q.q e') x
    (show (ιF φ t) ⟨q.q e, h1⟩ = q.q e from rfl)] at h3
  exact hne h3.symm

include h in
theorem exists_x (g : CPt (top (SpecContinuousFunctions (FibreOverPoint φ t))) → ((q.pull (ιF φ t)).E →₀ Λ)) (hg : Good Λ (q.pull (ιF φ t)) g) :
    ∃ x ∈ Fib (Λ := Λ) (q.push φ h) t, ∀ w, g w = fibreRestrict Λ (ιF φ t) q w.tp x := by
  classical
  obtain ⟨F, hF⟩ := fin_supp (q.pull (ιF φ t)) (iso_pt φ q h t) g hg
  have hmem : ∀ y, g (cp y) ∈ Fib (q.pull (ιF φ t)) y := fun y => by
    have := LocalSectionBumps.good_val_mem _ hg (cp y); rwa [tp_cp_eq] at this
  have hq : ∀ y, Finsupp.mapDomain (pr (ιF φ t) q) (g (cp y)) ∈ Fib q (ιF φ t y) := fun y =>
    mapDomain_mem (ιF φ t) q y (hmem y)
  refine ⟨∑ y ∈ F, Finsupp.mapDomain (pr (ιF φ t) q) (g (cp y)), Submodule.sum_mem _ fun y _ => ?_, fun w => ?_⟩
  · refine Finsupp.supported_mono ?_ (hq y)
    intro e he
    have h1 : q.q e = (y : T') := he
    show φ (q.q e) = t
    rw [h1]; exact y.2
  · have hw : g w = g (cp w.tp) := by rw [cp_tp_eq]
    have hsum : fibreRestrict Λ (ιF φ t) q w.tp (∑ y ∈ F, Finsupp.mapDomain (pr (ιF φ t) q) (g (cp y))) =
        ∑ y ∈ F, fibreRestrict Λ (ιF φ t) q w.tp (Finsupp.mapDomain (pr (ιF φ t) q) (g (cp y))) := map_sum _ _ _
    refine hw.trans (Eq.trans ?_ hsum.symm)
    have hzero : ∀ y ∈ F, y ≠ w.tp → fibreRestrict Λ (ιF φ t) q w.tp (Finsupp.mapDomain (pr (ιF φ t) q) (g (cp y))) = 0 :=
      fun y _ hne => res_zero q (ιF φ t) w.tp (hq y) fun h1 => hne (Subtype.ext h1.symm)
    by_cases hin : w.tp ∈ F
    · rw [Finset.sum_eq_single_of_mem _ hin hzero, fibreRestrict_mapDomain _ _ _ (hmem _)]
    · rw [hF _ hin, Finset.sum_eq_zero fun y hy => hzero y hy fun h1 => hin (h1 ▸ hy)]
end fibre

end ClosedPointSections
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace StalkClassSurjectivity
open LiftedPointRestriction BasicOpenRestriction
variable {Λ : Type} [CommRing Λ]

theorem cl_surj {T : Type} [TopologicalSpace T] (F : Sh Λ (SpecContinuousFunctions T)) (t : T) (m : PullbackHypercohomologyAlong ((singleTerm₂ Λ _).obj F) (evalPoint t) 0) :
    ∃ (V : (SpecContinuousFunctions T).Etale) (e : Sp ℂ ⟶ V.left) (he : e ≫ eh V = evalPoint t) (s : F.obj.obj (op V)),
      cl F (evalPoint t) V e he s = m := by
  obtain ⟨u, b, h, y, rfl⟩ := stalk_from_small ((singleTerm₂ Λ _).obj F) (bounded_single₂ _) ⟨ℂ, evalPoint t⟩ 0 m
  refine ⟨_, b, h, etSec F _ y, ?_⟩
  simp only [cl, LinearEquiv.symm_apply_apply]

theorem cl_zero {X W : SmallScheme₂} (F : Sh Λ X) (x : W ⟶ X) (V : X.Etale) (e : W ⟶ V.left) (he : e ≫ eh V = x)
    (s : F.obj.obj (op V)) (V' : X.Etale) (p : V' ⟶ V) (e' : W ⟶ V'.left) (hp : e' ≫ p.left = e)
    (hz : F.obj.map p.op s = 0) : cl F x V e he s = 0 := by
  have h1 : PullbackHypercohomologyAlong.res ((etSec F V).symm s) p.left (eh V') (e_w p) = 0 := by
    apply (etSec F V').injective
    rw [etSec_res, LinearEquiv.apply_symm_apply, hz, map_zero]
  have h2 := PullbackHypercohomologyAlong.res_res ((etSec F V).symm s) p.left (eh V') e' x (e_w p)
    (by rw [← he, ← hp, Category.assoc, e_w])
  unfold cl
  simp only [hp] at h2
  rw [← h2, h1]
  exact map_zero ((DerivedArrowOver.tr ((singleTerm₂ Λ X).obj F) e' (eh V') x _).actLinearMap 0 0)

end StalkClassSurjectivity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace RhoIotaComposite
open LiftedPointRestriction BasicOpenRestriction LocalHomeoPullback
variable {T T' Y : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] [TopologicalSpace Y] [CHaus Y]
  {Λ : Type} [CommRing Λ] (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) (ι : C(Y, T'))

def aS : (pb Λ (spc (φ.comp ι))).obj (P Λ (q.push φ h)) ⟶ P Λ (q.pull ι) :=
  (pbComp Λ (spc ι) (spc φ) (spc (φ.comp ι)) (spc_comp_spc ι φ)).inv.app _ ≫
    (pb Λ (spc ι)).map (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota φ q h)) ≫
      ((etalePullbackPushAdj Λ (spc ι)).homEquiv _ _).symm (rho ι q)

def aM : P Λ (q.push φ h) ⟶ (push Λ (spc (φ.comp ι))).obj (P Λ (q.pull ι)) :=
  (etalePullbackPushAdj Λ _).homEquiv _ _ (aS φ q h ι)

theorem rho_iota : (rhoArrow (Λ := Λ) ι q).comp (iotaArrow φ q h) (spc (φ.comp ι)) 0 (spc_comp_spc ι φ) (by omega) =
    DerivedArrowOver.ofSh (aS φ q h ι) := DerivedArrowOver.ofSh_comp _ _ _

open scoped Classical in
theorem fibreRestrict_filter (y : Y) (x : q.E →₀ Λ) :
    fibreRestrict Λ ι q y (x.filter fun e => q.q e = ι y) = fibreRestrict Λ ι q y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add a b ha hb => rw [Finsupp.filter_add, map_add, map_add, ha, hb]
  | single e c =>
    by_cases hc : q.q e = ι y
    · rw [Finsupp.filter_single_of_pos (fun e => q.q e = ι y) hc]
    · rw [Finsupp.filter_single_of_neg (fun e => q.q e = ι y) hc, map_zero,
        fibreRestrict_single_of_ne ι q y e c (fun h' => hc h'.symm)]

theorem point_comp_stc_eq_id (w : CPt (top (SpecContinuousFunctions Y))) : w.1 ≫ specStructureMap Y = 𝟙 _ := by
  have h1 : w.1 = evalPoint w.tp := (Category.comp_id _).symm.trans w.complexPoint_comp_eq_evalPoint
  rw [h1]; exact evalPoint_comp_structMap w.tp

variable {t : T} (hψ : specStructureMap Y ≫ evalPoint t = spc (φ.comp ι)) {V : (SpecContinuousFunctions T).Etale} (e₀ : (smallEtaleEvalPoint t).fiber.obj V)

include hψ in
theorem w_b₁ : (specStructureMap Y ≫ e₀.left) ≫ eh V = (eh (top (SpecContinuousFunctions Y)) ≫ spc ι) ≫ spc φ := by
  have h1 : e₀.left ≫ eh V = evalPoint t := Over.w e₀
  exact (Category.assoc _ _ _).trans ((congrArg (specStructureMap Y ≫ ·) h1).trans (hψ.trans ((spc_comp_spc ι φ).symm.trans
    (congrArg (· ≫ spc φ) (Category.id_comp _).symm))))

def b₁ : (top (SpecContinuousFunctions Y)).left ⟶ ((bcE (spc φ)).obj V).left :=
  (etaleBaseChange_isPullback (spc φ) V).lift (specStructureMap Y ≫ e₀.left) (eh (top (SpecContinuousFunctions Y)) ≫ spc ι) (w_b₁ φ ι hψ e₀)

theorem b₁_fst : b₁ φ ι hψ e₀ ≫ etaleBaseChangeFst (spc φ) V = specStructureMap Y ≫ e₀.left := (etaleBaseChange_isPullback (spc φ) V).lift_fst _ _ _

theorem b₁_snd : b₁ φ ι hψ e₀ ≫ eh ((bcE (spc φ)).obj V) = eh (top (SpecContinuousFunctions Y)) ≫ spc ι :=
  (etaleBaseChange_isPullback (spc φ) V).lift_snd _ _ _

def bb : top (SpecContinuousFunctions Y) ⟶ (bcE (spc ι)).obj ((bcE (spc φ)).obj V) :=
  etaleBaseChangeLift (spc ι) (b₁ φ ι hψ e₀) (b₁_snd φ ι hψ e₀)

end RhoIotaComposite
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PushforwardSectionValue
open LiftedPointRestriction RhoIotaComposite BasicOpenRestriction LocalHomeoPullback
variable {T T' Y : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] [TopologicalSpace Y] [CHaus Y]
  {Λ : Type} [CommRing Λ] (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) (ι : C(Y, T'))
  {t : T} (hψ : specStructureMap Y ≫ evalPoint t = spc (φ.comp ι)) {V : (SpecContinuousFunctions T).Etale} (e₀ : (smallEtaleEvalPoint t).fiber.obj V)
  (hb : (specStructureMap Y ≫ e₀.left) ≫ eh V = eh (top (SpecContinuousFunctions Y)) ≫ spc (φ.comp ι))

theorem sec_aS (s : (P Λ (q.push φ h)).obj.obj (op V)) :
    sec (W := top (SpecContinuousFunctions Y)) (V := V) (aS φ q h ι) (specStructureMap Y ≫ e₀.left) hb s =
      (P Λ (q.pull ι)).obj.map (bb φ ι hψ e₀).op
        ((rho ι q).hom.app (op ((bcE (spc φ)).obj V)) ((iota φ q h).hom.app (op V) s)) := by
  have h1 := sec_comp (f := spc ι) (g := spc φ) (F := P Λ (q.pull ι)) (G := P Λ q) (H := P Λ (q.push φ h))
    (((etalePullbackPushAdj Λ (spc ι)).homEquiv _ _).symm (rho ι q)) (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota φ q h))
    (spc_comp_spc ι φ) (W := top (SpecContinuousFunctions Y)) (V := (bcE (spc φ)).obj V) (U := V) (b₁ φ ι hψ e₀) (b₁_snd φ ι hψ e₀) (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w
    (specStructureMap Y ≫ e₀.left) hb (b₁_fst φ ι hψ e₀)
  have h2 : sec (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota φ q h)) (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w =
      (iota φ q h).hom.app (op V) := (sec_fst _ V).trans (adjointOnSections_homEquiv_symm _ V)
  have h3 : sec (((etalePullbackPushAdj Λ (spc ι)).homEquiv _ _).symm (rho ι q)) (W := top (SpecContinuousFunctions Y)) (V := (bcE (spc φ)).obj V) (b₁ φ ι hψ e₀) (b₁_snd φ ι hψ e₀) =
      (rho ι q).hom.app (op ((bcE (spc φ)).obj V)) ≫
        (P Λ (q.pull ι)).obj.map (bb φ ι hψ e₀).op := by
    rw [sec_eq, adjointOnSections_homEquiv_symm]; rfl
  have h4 : sec (W := top (SpecContinuousFunctions Y)) (V := V) (aS φ q h ι) (specStructureMap Y ≫ e₀.left) hb = _ := h1.symm
  rw [h4, h2, h3]
  rfl

include hψ in
open scoped Classical in
theorem value (s : (P Λ (q.push φ h)).obj.obj (op V)) (w : CPt (top (SpecContinuousFunctions Y))) :
    (sec (W := top (SpecContinuousFunctions Y)) (V := V) (aS φ q h ι) (specStructureMap Y ≫ e₀.left) hb s).1 w = fibreRestrict Λ ι q w.tp (s.1 (ptOf e₀)) := by
  rw [sec_aS φ q h ι hψ e₀ hb]
  let b := bb φ ι hψ e₀
  have e1 : (w.1 ≫ b.left) ≫ etaleBaseChangeFst (spc ι) ((bcE (spc φ)).obj V) = w.1 ≫ b₁ φ ι hψ e₀ :=
    (Category.assoc _ _ _).trans (congrArg (w.1 ≫ ·) (etaleBaseChangeLift_fst _ _ _))
  have e2 : (w.1 ≫ b₁ φ ι hψ e₀) ≫ etaleBaseChangeFst (spc φ) V = w.1 ≫ specStructureMap Y ≫ e₀.left :=
    (Category.assoc _ _ _).trans (congrArg (w.1 ≫ ·) (b₁_fst φ ι hψ e₀))
  have e3 : w.1 ≫ specStructureMap Y ≫ e₀.left = e₀.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₀.left) (point_comp_stc_eq_id w)).trans (Category.id_comp _))
  have e4 : CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w
      (CPt.over ι (etaleBaseChangeFst (spc ι) ((bcE (spc φ)).obj V)) (etaleBaseChange_isPullback (spc ι) ((bcE (spc φ)).obj V)).w (CPt.map b w)) =
      ptOf e₀ := Subtype.ext ((congrArg (· ≫ etaleBaseChangeFst (spc φ) V) e1).trans (e2.trans e3))
  have e5 : (CPt.over ι (etaleBaseChangeFst (spc ι) ((bcE (spc φ)).obj V)) (etaleBaseChange_isPullback (spc ι) ((bcE (spc φ)).obj V)).w
      (CPt.map b w)).tp = ι w.tp := by rw [basePoint_over_eq, CPt.basePoint_map]
  show fibreRestrict Λ ι q (CPt.map b w).tp ((s.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w
    (CPt.over ι (etaleBaseChangeFst (spc ι) ((bcE (spc φ)).obj V)) (etaleBaseChange_isPullback (spc ι) ((bcE (spc φ)).obj V)).w (CPt.map b w)))).filter
      fun e => q.q e = (CPt.over ι (etaleBaseChangeFst (spc ι) ((bcE (spc φ)).obj V)) (etaleBaseChange_isPullback (spc ι) ((bcE (spc φ)).obj V)).w
        (CPt.map b w)).tp) = _
  rw [CPt.basePoint_map, e4, e5]
  exact fibreRestrict_filter q ι w.tp _

end PushforwardSectionValue
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace DegreeZeroValueBijection
open LiftedPointRestriction StalkClassSurjectivity RhoIotaComposite PushforwardSectionValue DiscreteFibreCompactum ClosedPointSections BasicOpenRestriction LocalHomeoPullback
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) (t : T)

theorem van_pt (F : Sh Λ (SpecContinuousFunctions T)) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj F)) n) := by
  have hc := DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) ((singleTerm₂ Λ _).obj F)
  have : ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj F)).IsGE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hc 0 0 (by simp)
  have : ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj F)).IsLE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isLE hc 0 0 (by simp)
  rcases lt_or_gt_of_ne hn with h1 | h1
  · exact (isGE_iff_hypercohomology _ 0).1 inferInstance n h1
  · exact (isLE_iff_hypercohomology _ 0).1 inferInstance n h1

variable {φ q h t}
variable (hH : StH0fib Λ) (hψ : specStructureMap (FibreOverPoint φ t) ≫ evalPoint t = spc (φ.comp (ιF φ t)))
  (c : DerivedArrowOver (specStructureMap (FibreOverPoint φ t)) 0 (LocalHomeoSheafComplex Λ (q.pull (ιF φ t))) ((derivedEtalePullback Λ (evalPoint t)).obj (LocalHomeoSheafComplex Λ (q.push φ h))))
  (hc : c.comp (DerivedArrowOver.cartesianArrow (evalPoint t) _) (spc (φ.comp (ιF φ t))) 0 hψ = DerivedArrowOver.ofSh (aS φ q h (ιF φ t)))

include hH hc in
theorem h0_val {V : (SpecContinuousFunctions T).Etale} (e₀ : (smallEtaleEvalPoint t).fiber.obj V) (s : (P Λ (q.push φ h)).obj.obj (op V))
    (w : CPt (top (SpecContinuousFunctions (FibreOverPoint φ t)))) :
    (h0Equiv (P Λ (q.pull (ιF φ t))) (c.act (cl (P Λ (q.push φ h)) (evalPoint t) V e₀.left (Over.w e₀) s) 0)).1 w =
      fibreRestrict Λ (ιF φ t) q w.tp (s.1 (ptOf e₀)) := by
  have hb : (specStructureMap (FibreOverPoint φ t) ≫ e₀.left) ≫ eh V = eh (top (SpecContinuousFunctions (FibreOverPoint φ t))) ≫ spc (φ.comp (ιF φ t)) :=
    (w_b₁ φ (ιF φ t) hψ e₀).trans ((Category.assoc _ _ _).trans
      (congrArg (eh (top (SpecContinuousFunctions (FibreOverPoint φ t))) ≫ ·) (spc_comp_spc (ιF φ t) φ)))
  have h1 := hH T (FibreOverPoint φ t) t (φ.comp (ιF φ t)) hψ _ _ (aM φ q h (ιF φ t)) c
    (hc.trans (by simp [aM])) V e₀.left (Over.w e₀) hb s
  rw [h1]
  exact value φ q h (ιF φ t) hψ e₀ hb s w

include hH hc in
theorem act_bijective_degree_zero : Function.Bijective fun m : EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj (LocalHomeoSheafComplex Λ (q.push φ h))) 0 => c.act m 0 := by
  constructor
  · have hz : Function.Injective (c.actLinearMap 0 0) := by
      rw [injective_iff_map_eq_zero]
      intro m hm
      obtain ⟨V, e, he, s, rfl⟩ := cl_surj (P Λ (q.push φ h)) t m
      let e₀ : (smallEtaleEvalPoint t).fiber.obj V := Over.homMk e he
      have hm' : c.act (cl (P Λ (q.push φ h)) (evalPoint t) V e₀.left (Over.w e₀) s) 0 = 0 := hm
      have hv : ∀ w : CPt (top (SpecContinuousFunctions (FibreOverPoint φ t))), fibreRestrict Λ (ιF φ t) q w.tp (s.1 (ptOf e₀)) = 0 := fun w => by
        rw [← h0_val hH hψ c hc e₀ s w, hm', map_zero]; rfl
      have hx : s.1 (ptOf e₀) = 0 := x_zero φ q h t (FreeSheafStalks.val_mem _ e₀ s) fun y => by
        have := hv (cp y); rwa [tp_cp_eq] at this
      have hg := FreeSheafStalks.germ_zero (Λ := Λ) (q.push φ h) e₀ s hx
      have h4 : (smallEtaleEvalPoint t).toPresheafFiber V e₀ (Pre Λ (q.push φ h)) s =
          (smallEtaleEvalPoint t).toPresheafFiber V e₀ (Pre Λ (q.push φ h)) 0 := by rw [hg, map_zero]
      obtain ⟨V', p, y, hy, hz⟩ := (GrothendieckTopology.Point.toPresheafFiber_eq_iff' _ _ _ _ _).1 h4
      rw [map_zero] at hz
      exact cl_zero _ _ V e he s V' p y.left (congrArg CommaMorphism.left hy) hz
    exact hz
  · intro g
    obtain ⟨x, hx, hval⟩ := exists_x φ q h t (h0Equiv (P Λ (q.pull (ιF φ t))) g).1
      (h0Equiv (P Λ (q.pull (ιF φ t))) g).2
    obtain ⟨W, -, e', f, -, hf⟩ := FreeSheafStalks.exists_germ (q.push φ h) (RhoStalkBijectivity.topPt t) hx
    refine ⟨cl _ (evalPoint t) W e'.left (Over.w e') f, ?_⟩
    apply (h0Equiv (P Λ (q.pull (ιF φ t)))).injective
    apply Subtype.ext
    funext w
    refine (h0_val hH hψ c hc e' f w).trans ?_
    rw [hf, ← hval]

end DegreeZeroValueBijection
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace IotaFibreAcyclicity
open LiftedPointRestriction StalkClassSurjectivity RhoIotaComposite PushforwardSectionValue DiscreteFibreCompactum ClosedPointSections DegreeZeroValueBijection BasicOpenRestriction LocalHomeoPullback
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) (t : T)

theorem fibre_acyc (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (hH : StH0fib Λ) (hV : StVanIso Λ)
    (hc : spc (ιF φ t) ≫ spc φ = specStructureMap (FibreOverPoint φ t) ≫ evalPoint t)
    (b : DerivedArrowOver (specStructureMap (FibreOverPoint φ t)) 0 ((derivedEtalePullback Λ (spc (ιF φ t))).obj (LocalHomeoSheafComplex Λ q)) ((derivedEtalePullback Λ (evalPoint t)).obj (LocalHomeoSheafComplex Λ (q.push φ h))))
    (hb : b.comp (DerivedArrowOver.cartesianArrow (evalPoint t) (LocalHomeoSheafComplex Λ (q.push φ h))) (specStructureMap (FibreOverPoint φ t) ≫ evalPoint t) 0 =
      (DerivedArrowOver.cartesianArrow (spc (ιF φ t)) (LocalHomeoSheafComplex Λ q)).comp (iotaArrow φ q h) (specStructureMap (FibreOverPoint φ t) ≫ evalPoint t) 0 hc) : b.Acyc := by
  have hψ : specStructureMap (FibreOverPoint φ t) ≫ evalPoint t = spc (φ.comp (ιF φ t)) := hc.symm.trans (spc_comp_spc (ιF φ t) φ)
  have hcart := DerivedArrowOver.cart_isCartesianOfDegree (spc (ιF φ t)) (LocalHomeoSheafComplex Λ q)
  obtain ⟨β, hβ⟩ := (hcart.bij (𝟙 _) (spc (ιF φ t)) (Category.id_comp _) 0 0 rfl (LocalHomeoSheafComplex Λ (q.pull (ιF φ t)))).2
    (rhoArrow (ιF φ t) q)
  simp only at hβ
  have hβC : CartesianAtClosedPoints β := fun y => by
    have h1 := stRes Λ T' (FibreOverPoint φ t) (ιF φ t) q y
    rw [← hβ, ← DerivedArrowOver.comp_assoc _ _ _ (ef := evalPoint y ≫ 𝟙 _) rfl (Category.id_comp _) (by rw [Category.comp_id])
      (zero_add 0) (zero_add 0) (zero_add 0)] at h1
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 hcart
  have hβA : β.Acyc := closedPointIsoCriterion₂ (FibreOverPoint φ t) 0 _ _ β (bounded_single₂ _) (DerivedArrowOver.IsCartesianOfDegree.bdd hcart (bounded_single₂ _)) hβC
  have hcc : (β.comp b (specStructureMap (FibreOverPoint φ t)) 0 (Category.id_comp _) (zero_add 0)).comp (DerivedArrowOver.cartesianArrow (evalPoint t) (LocalHomeoSheafComplex Λ (q.push φ h)))
      (spc (φ.comp (ιF φ t))) 0 hψ (zero_add 0) = DerivedArrowOver.ofSh (aS φ q h (ιF φ t)) := by
    rw [DerivedArrowOver.comp_assoc β b (DerivedArrowOver.cartesianArrow (evalPoint t) _) (ef := specStructureMap _) (fg := specStructureMap _ ≫ evalPoint t) (efg := spc (φ.comp (ιF φ t)))
      (Category.id_comp _) rfl hψ (zero_add 0) (zero_add 0) (zero_add 0), hb,
      ← DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow (spc (ιF φ t)) _) (iotaArrow φ q h) (ef := spc (ιF φ t)) (fg := specStructureMap _ ≫ evalPoint t)
        (efg := spc (φ.comp (ιF φ t))) (Category.id_comp _) hc (spc_comp_spc _ _) (zero_add 0) (zero_add 0) (zero_add 0), hβ]
    exact rho_iota φ q h (ιF φ t)
  refine DerivedArrowOver.Acyc.of_comp_left (Category.id_comp _) (zero_add 0) ?_ hβA
  intro n k hk
  obtain rfl : k = n := by omega
  by_cases hn : k = 0
  · subst hn
    exact act_bijective_degree_zero hH hψ _ hcc
  · have h1 := van_pt t (P Λ (q.push φ h)) k hn
    have h2 := hV (FibreOverPoint φ t) (q.pull (ιF φ t)) (disc φ q h t) (iso_pt φ q h t) k hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end IotaFibreAcyclicity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
theorem stIota {Λ : Type} [CommRing Λ] (hAC : TopologicalProperBaseChange Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) : StIota Λ := by
  intro T T' _ _ _ _ φ q h
  refine hAC T T' φ 0 _ _ (iotaArrow φ q h) (bounded_single₂ _) (bounded_single₂ _) fun t => ?_
  refine ⟨DiscreteFibreCompactum.FibreOverPoint φ t, inferInstance, inferInstance, DiscreteFibreCompactum.ιF φ t, Subtype.val_injective, Subtype.range_val,
    fun hc b hb => ?_⟩
  exact IotaFibreAcyclicity.fibre_acyc φ q h t closedPointIsoCriterion₂ (stH0fib Λ) (stVanIso (stIsoPt Λ hAC) (stSum closedPointIsoCriterion₂)) hc b hb
end UniformisedCohomology
end
end
