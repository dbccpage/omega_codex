import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.Defs
open CategoryTheory Limits Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

variable (R : Type) [CommRing R] {X : GammaSet₂} {n : SimplexCategoryᵒᵖ}

def barElementMk (σ : GammaChain n) (x : X.obj σ.src) {K : FinPt} (f : σ.tgt ⟶ K) : (barObj X n).obj K := ⟨σ, x, f⟩

def pointedBasisVector {K L : FinPt} (x : X.obj K) (f : L ⟶ .one) (k : L) : ((freeM R).obj X).obj K := (f.fn k).elim 0 fun _ => fm R x

lemma bvec_comp_ind_univ {K L : FinPt} (x : X.obj K) (f : L ⟶ .of Bool) : pointedBasisVector R x (f ≫ FinPt.ind .univ) =
    pointedBasisVector R x (f ≫ FinPt.ind (K := .of Bool) {true}) + pointedBasisVector R x (f ≫ FinPt.ind (K := .of Bool) {false}) := by
  ext k
  rcases h : f.fn k with _ | _ | _ <;> simp [pointedBasisVector, h, FinPt.ind]

def barGenerator (y : (barObj X n).obj .one) : BarModule ((freeM R).obj X) n := gen _ y.1 (pointedBasisVector R y.2.1 y.2.2)

variable (X n) in
def toBarModule : (lin R).obj (barObj X n) →ₗ[R] BarModule ((freeM R).obj X) n :=
  Submodule.liftQ (linRel R _) (Finsupp.linearCombination R (barGenerator R)) <| Submodule.span_le.2 <| by
    rintro _ ⟨y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [sub_sub, sub_eq_zero]
    exact (congrArg (gen ((freeM R).obj X) y.1) (bvec_comp_ind_univ R y.2.1 y.2.2)).trans (map_add _ _ _)

lemma toBarModule_mk (σ : GammaChain n) (x : X.obj σ.src) (f) : toBarModule R X n (linMk R (barElementMk σ x f)) = gen _ σ (pointedBasisVector R x f) :=
  (Finsupp.linearCombination_single R (v := barGenerator R) 1 (barElementMk σ x f)).trans (one_smul _ _)

lemma linMk_bmk_ind_union (σ : GammaChain n) (x : X.obj σ.src) (s t : Set σ.tgt) (h : Disjoint s t) :
    linMk R (barElementMk σ x (FinPt.ind (s ∪ t))) = linMk R (barElementMk σ x (FinPt.ind s)) + linMk R (barElementMk σ x (FinPt.ind t)) := by
  classical
  let a : σ.tgt ⟶ .of Bool := FinPt.hom fun k => if k ∈ s then some true else if k ∈ t then some false else none
  obtain ⟨e1, e2, e3⟩ : FinPt.ind (s ∪ t) = a ≫ FinPt.ind .univ ∧ FinPt.ind s = a ≫ FinPt.ind (K := .of Bool) {true} ∧
      FinPt.ind t = a ≫ FinPt.ind (K := .of Bool) {false} := by
    refine ⟨?_, ?_, ?_⟩ <;> refine FinPt.hom_ext fun k => ?_ <;> by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ t <;>
      simp [a, FinPt.ind, h1, h2]
    exact Set.disjoint_left.1 h h1 h2
  rw [e1, e2, e3, ← sub_eq_zero, ← sub_sub]
  exact (Submodule.Quotient.mk_eq_zero (linRel R (barObj X n))).2 (Submodule.subset_span ⟨barElementMk σ x a, rfl⟩)

variable {R} in
lemma lin_barObj_hom_ext {V : Type} [AddCommGroup V] [Module R V] {f g : (lin R).obj (barObj X n) →ₗ[R] V}
    (h : ∀ σ x k, f (linMk R (barElementMk σ x (FinPt.ind {k}))) = g (linMk R (barElementMk σ x (FinPt.ind {k})))) : f = g := by
  suffices H : ∀ σ x u, f (linMk R (barElementMk σ x u)) = g (linMk R (barElementMk σ x u)) from
    Submodule.linearMap_qext (linRel R _) (Finsupp.lhom_ext' fun y => LinearMap.ext_ring (H y.1 y.2.1 y.2.2))
  intro σ x u
  obtain ⟨s, rfl⟩ : ∃ s, u = FinPt.ind s := ⟨{k | u.fn k = some ()}, FinPt.hom_ext fun k => by cases h : u.fn k <;> simp [FinPt.ind, h]⟩
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    have := linMk_bmk_ind_union R σ x ∅ ∅ (by simp)
    rw [Set.union_self, left_eq_add] at this
    rw [this, map_zero, map_zero]
  | insert hk _ ih => rw [Set.insert_eq, linMk_bmk_ind_union R σ x _ _ (Set.disjoint_singleton_left.2 hk), map_add, map_add, h, ih]

variable (X n) in
lemma toBarModule_bijective : Function.Bijective (toBarModule R X n) := by
  classical
  have : ∀ K : FinPt, Fintype K := fun K => .ofFinite K
  let u : BarModule ((freeM R).obj X) n →ₗ[R] (lin R).obj (barObj X n) :=
    genLift fun σ => LinearMap.lsum R (fun _ => ((freeM R).obj X).obj σ.src) R fun k => freeModuleLift fun x => linMk R (barElementMk σ x (FinPt.ind {k}))
  have hv {K L : FinPt} (x : X.obj K) (k : L) : pointedBasisVector R x (FinPt.ind {k}) = Pi.single k (fm R x) := by
    ext l; by_cases h : l = k <;> simp [pointedBasisVector, FinPt.ind, h]
  have hu (σ x k) : u (gen _ σ (Pi.single k (fm R x))) = linMk R (barElementMk σ x (FinPt.ind {k})) := by
    simp only [u, genLift_gen, LinearMap.lsum_piSingle, freeModuleLift_generator]
  refine (LinearEquiv.ofLinear (re₁₂ := inferInstance) (re₂₁ := inferInstance) (toBarModule R X n) u (gen_ext fun σ v => ?_) (lin_barObj_hom_ext fun σ x k => ?_)).bijective
  · refine LinearMap.congr_fun (?_ : toBarModule R X n ∘ₗ u ∘ₗ gen _ σ = gen _ σ) v
    refine LinearMap.pi_ext' fun k => freeModule_hom_ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply, hu, toBarModule_mk, hv]
  · simp only [LinearMap.comp_apply, toBarModule_mk, hv, hu, LinearMap.id_apply]

lemma toBarModule_map {Y : GammaSet₂} {m} (φ : Y ⟶ barObj X m) (y σ x f) (h : φ.app _ y = barElementMk σ x f) :
    toBarModule R X m ((lin R).map φ (linMk R y)) = gen _ σ (pointedBasisVector R x f) := by
  rw [← toBarModule_mk, ← h]
  exact congrArg (fun z => toBarModule R X m (Submodule.Quotient.mk z)) Finsupp.mapDomain_single

lemma toBarModule_face {m} (θ : n ⟶ m) : toBarModule R X m ∘ₗ ((lin R).map (barMap X θ)).hom = face _ θ ∘ₗ toBarModule R X n := by
  refine lin_barObj_hom_ext fun σ x k => ?_
  generalize FinPt.ind {k} = f
  refine (toBarModule_map R (barMap X θ) _ (σ.res θ) (X.map (σ.srcMap θ) x) (σ.tgtMap θ ≫ f) rfl).trans ?_
  rw [LinearMap.comp_apply, toBarModule_mk, face_gen]
  refine congrArg _ (funext fun l => ?_)
  rcases h : (σ.tgtMap θ).fn l with _ | k
  · simp [bimap_apply, pointedBasisVector, h]
  · cases h' : f.fn k <;> simp [bimap_apply, pointedBasisVector, h, h']

lemma toBarModule_naturality {Y : GammaSet₂} (φ : X ⟶ Y) :
    toBarModule R Y n ∘ₗ ((lin R).map ((bar.map φ).app n)).hom = barModuleMap ((freeM R).map φ) n ∘ₗ toBarModule R X n := by
  refine lin_barObj_hom_ext fun σ x k => ?_
  generalize FinPt.ind {k} = f
  refine (toBarModule_map R ((bar.map φ).app n) _ σ (φ.app _ x) f rfl).trans ?_
  change _ = barModuleMap ((freeM R).map φ) n (toBarModule R X n (linMk R (barElementMk σ x f)))
  rw [toBarModule_mk, barMap_gen]
  refine congrArg _ (funext fun l => ?_)
  cases h : f.fn l <;> simp [pointedBasisVector, h]

def simplicialBarIso : bar ⋙ underivedChains R ≅ freeM R ⋙ simplicialBar R :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun n => (LinearEquiv.ofBijective _ (toBarModule_bijective R X n)).toModuleIso)
    fun θ => ModuleCat.hom_ext (toBarModule_face R θ)) fun φ => NatTrans.ext (funext fun _ => ModuleCat.hom_ext (toBarModule_naturality R φ))

def discreteResolutionIso : disc ⋙ flatResolution ≅ bar := Iso.refl _

def torIso (i : ℕ) : disc ⋙ H R i ≅ freeM R ⋙ T R i :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight discreteResolutionIso (underivedChains R) ≪≫ simplicialBarIso R)
    (alternatingFaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ i)

end ArtinAllFields.GammaSpaceModel.Cross
