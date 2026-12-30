import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.ChangeOfRing
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DerivedCategory
noncomputable section
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
namespace ArtinAllFields.GammaSpaceModel.Witt

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

structure Reduction (N : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) (C' : ChainComplex (ModuleCat.{0} R') ℕ) where
  r : ∀ n, C.X n →+ C'.X n
  comm : ∀ i j x, r j (C.d i j x) = C'.d i j (r i x)
  surj : ∀ n, Function.Surjective (r n)
  ker : ∀ n x, r n x = 0 ↔ ∃ y, x = N • y

section
variable (σ : R →+* R') (surj : Function.Surjective σ) {N : ℕ} (ker : ∀ x, σ x = 0 ↔ (N : R) ∣ x)
include surj

theorem linCoef_surj (X : GammaSet₂) : Function.Surjective (linCoef σ X) := fun y => by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (linRel R' X) y
  obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective σ σ.map_zero surj y
  exact ⟨Submodule.Quotient.mk (p := linRel R X) x, rfl⟩

include ker in
theorem linCoef_ker (X : GammaSet₂) (x) : linCoef σ X x = 0 ↔ ∃ y, x = N • y := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (linRel R X) x
    have : RingHomSurjective σ := ⟨surj⟩
    let f := Finsupp.mapRange.linearMap (α := X.obj .one) σ.toSemilinearMap
    have le : linRel R' X ≤ (linRel R X).map f := Submodule.span_le.2 <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨u, rfl⟩, by simp only [map_sub]; simp [f]⟩
    obtain ⟨g, hg, e⟩ := le ((Submodule.Quotient.mk_eq_zero (linRel R' X) (x := f x)).1 h)
    obtain ⟨y, hy : N • y = _⟩ : x - g ∈ (nsmulAddMonoidHom (α := X.obj .one →₀ R) N).range := by
      rw [← Finsupp.sum_single (x - g)]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      obtain ⟨c, hc⟩ := (ker ((x - g) i)).1 (by rw [Finsupp.sub_apply, map_sub, sub_eq_zero]; exact DFunLike.congr_fun e.symm i)
      exact ⟨.single i c, by rw [hc, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_eq_mul]⟩
    exact ⟨Submodule.Quotient.mk (p := linRel R X) y, (Submodule.Quotient.eq (linRel R X) (y := N • y)).2 (by rwa [hy, sub_sub_cancel])⟩
  · rintro ⟨y, rfl⟩
    rw [← Nat.cast_smul_eq_nsmul R, LinearMap.map_smulₛₗ, (ker _).2 dvd_rfl, zero_smul]

def stableChainsReduction (X : GSp) : Reduction N ((ch R).obj X) ((ch R').obj X) where
  r n := (linCoef σ ((flatResolution.obj X) _⦋n⦌)).toAddMonoidHom
  comm := linCoef_d σ X
  surj _ := linCoef_surj σ surj _
  ker _ := linCoef_ker σ surj ker _
end

variable {C : ChainComplex (ModuleCat.{0} R) ℕ} {C' : ChainComplex (ModuleCat.{0} R') ℕ} {C'' : ChainComplex (ModuleCat.{0} R'') ℕ} {p : ℕ}

theorem exactAt_succ_iff (n : ℕ) : C.ExactAt (n + 1) ↔ ∀ x, C.d (n + 1) n x = 0 → ∃ y, C.d (n + 2) (n + 1) y = x :=
  (C.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).trans (ShortComplex.moduleCat_exact_iff _)

theorem d_d_apply_eq_zero₃ (i j k x) : C.d j k (C.d i j x) = 0 := by rw [← ModuleCat.comp_apply, C.d_comp_d]; rfl

namespace Reduction
variable (r : Reduction p C C')

theorem bd_iff (i j x) : (∃ y, C'.d i j y = r.r j x) ↔ ∃ z y, C.d i j y = x - p • z := by
  rw [(r.surj i).exists, exists_comm]
  refine exists_congr fun y => ?_
  rw [← r.comm, eq_comm, ← sub_eq_zero, ← map_sub, r.ker]
  exact exists_congr fun z => by constructor <;> intro h <;> grind

variable (tf : ∀ n (x y : C.X n), p • x = p • y → x = y) {n : ℕ} (h : C'.ExactAt (n + 1))
include r tf h

theorem divide {x y} (e : C.d (n + 1) n x = p • y) : ∃ z u, x = C.d (n + 2) (n + 1) u + p • z ∧ C.d (n + 1) n z = y := by
  obtain ⟨z, u, hu⟩ := (r.bd_iff _ _ x).1 ((exactAt_succ_iff n).1 h _ (by rw [← r.comm, r.ker]; exact ⟨y, e⟩))
  obtain rfl := eq_sub_iff_add_eq.1 hu
  exact ⟨z, u, rfl, tf _ _ _ (by rwa [map_add, d_d_apply_eq_zero₃, zero_add, map_nsmul] at e)⟩

theorem exactAt {a : ℕ} (r' : Reduction (p ^ a) C C'') : C''.ExactAt (n + 1) := by
  rw [exactAt_succ_iff, (r'.surj _).forall]
  simp only [← r'.comm, r'.ker, r'.bd_iff]
  clear r'
  induction a with
  | zero => exact fun x _ => ⟨x, 0, by simp⟩
  | succ a ih =>
    rintro x ⟨y, e⟩
    rw [pow_succ', mul_smul] at e
    obtain ⟨z, u, rfl, hz⟩ := r.divide tf h e
    obtain ⟨z', u', hu⟩ := ih z ⟨y, hz⟩
    exact ⟨z', u + p • u', by rw [map_add, map_nsmul, hu]; module⟩
end Reduction

theorem nsmul_inj (R : Type) [CommRing R] [IsDomain R] [CharZero R] (M : ModuleCat.{0} R) [Module.Free R M] (hp : p ≠ 0) (x y : M)
    (h : p • x = p • y) : x = y :=
  smul_right_injective M (Nat.cast_ne_zero (R := R).2 hp) (by simpa only [Nat.cast_smul_eq_nsmul] using h)

structure IsAug (C : ChainComplex (ModuleCat.{0} R) ℕ) {V : Type} [AddCommGroup V] (e : C.X 0 →+ V) : Prop where
  surj : Function.Surjective e
  ker : ∀ x, e x = 0 ↔ ∃ y, C.d 1 0 y = x
  exact : ∀ n, C.ExactAt (n + 1)

section
variable (S : SimplicialObject (ModuleCat.{0} R))

theorem d_one_zero (x : S _⦋1⦌) : ((alternatingFaceMapComplex _).obj S).d 1 0 x = S.δ 0 x - S.δ 1 x := by
  have : ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • S.δ (n := 0) i = S.δ 0 - S.δ 1 := by simp [sub_eq_add_neg]
  exact congrArg (fun f : S _⦋1⦌ ⟶ S _⦋0⦌ => f x) ((AlternatingFaceMapComplex.obj_d_eq S 0).trans this)

def initialVertexMap (n : SimplexCategoryᵒᵖ) : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op

theorem initialVertexMap_map_invariant {V : Type} [AddCommGroup V] (e : S _⦋0⦌ →+ V) (h : ∀ x, e (((alternatingFaceMapComplex _).obj S).d 1 0 x) = 0)
    {m n} (θ : m ⟶ n) (x) : e (S.map (initialVertexMap n) (S.map θ x)) = e (S.map (initialVertexMap m) x) := by
  let g : m ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe 0 (θ.unop.toOrderHom 0) (Fin.zero_le _)).op
  have a : θ ≫ initialVertexMap n = g ≫ (SimplexCategory.δ 0).op := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have b : initialVertexMap m = g ≫ (SimplexCategory.δ 1).op := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  rw [← ModuleCat.comp_apply, ← S.map_comp, a, b, S.map_comp, S.map_comp, ← sub_eq_zero, ← map_sub]
  exact (congrArg e (d_one_zero S (S.map g x)).symm).trans (h _)

theorem IsAug.exists_quasiIso {V : ModuleCat.{0} R} (e : S _⦋0⦌ ⟶ V) (h : IsAug ((alternatingFaceMapComplex _).obj S) e.hom.toAddMonoidHom) :
    ∃ ε : S ⟶ (Functor.const _).obj V, QuasiIso ((alternatingFaceMapComplex _).map ε) ∧ ∀ n x, ε.app n x = e (S.map (initialVertexMap n) x) := by
  have v0 (x) : e (S.map (initialVertexMap (op ⦋0⦌)) x) = e x := by simp [initialVertexMap]
  have d0 (x : V) : ((alternatingFaceMapComplex _).obj ((Functor.const _).obj V)).d 1 0 x = (0 : V) :=
    (d_one_zero ((Functor.const _).obj V) x).trans (sub_self x)
  refine ⟨⟨fun n => S.map (initialVertexMap n) ≫ e, fun m n θ => ConcreteCategory.hom_ext _ _
    (initialVertexMap_map_invariant S e.hom.toAddMonoidHom (fun x => (h.ker _).2 ⟨x, rfl⟩) θ)⟩, ⟨?_⟩, fun _ _ => rfl⟩
  rintro (_ | n)
  · refine (SphericalLifts.quasiIsoAt_iff _ 1 0 0 (by simp) (by simp)).2 ⟨fun x y _ k => (h.ker x).1 ((v0 x).symm.trans (k.symm.trans (d0 y))), fun y _ => ?_⟩
    obtain ⟨x, hx⟩ := h.surj y
    exact ⟨x, 0, by rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl, by rw [map_zero, add_zero]; exact (v0 x).trans hx⟩
  · exact (quasiIsoAt_iff_exactAt _ _ (h.exact n)).2
      ((ChainComplex.alternatingConst_exactAt V (n + 1) n.succ_ne_zero).of_iso (alternatingFaceMapComplexConst.app V).symm)
end

open DerivedCategory in
theorem exists_isAug {I : Type} [SmallCategory I] (C : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ) (V : I ⥤ ModuleCat.{0} R)
    (e : (complexToDerived R I).obj C ≅ (singleFunctor _ 0).obj V) : ∃ ε : ∀ i, (C.obj i).X 0 →+ V.obj i, (∀ i, IsAug (C.obj i) (ε i)) ∧
      ∀ {i j} (φ : i ⟶ j) x, ε j ((C.map φ).f 0 x) = V.map φ (ε i x) := by
  let K := (pack R I _).obj C
  let h (n : ℕ) : K.homology n ≅ (homologyFunctor _ (-n)).obj ((singleFunctor _ 0).obj V) :=
    (K.extendHomologyIso ComplexShape.embeddingDownNat (j := n) (j' := -n) rfl).symm ≪≫
      ((homologyFunctorFactors _ (-n)).app (K.extend ComplexShape.embeddingDownNat)).symm ≪≫ (homologyFunctor _ (-n)).mapIso e
  have ex (n : ℕ) : K.ExactAt (n + 1) := (K.exactAt_iff_isZero_homology _).2 ((isZero_of_isGE _ 0 _ (by omega)).of_iso (h _))
  have o : K.opcycles 0 ≅ V := (ChainComplex.isoHomologyι₀ K).symm ≪≫ h 0 ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app V
  obtain ⟨ε, _, w, ex0⟩ : ∃ (ε : K.X 0 ⟶ V) (_ : Epi ε) (w : K.d 1 0 ≫ ε = 0), (ShortComplex.mk _ _ w).Exact :=
    ⟨K.pOpcycles 0 ≫ o.hom, inferInstance, by simp, ShortComplex.exact_of_iso (S₁ := .mk _ _ (K.d_pOpcycles 1 0))
      (ShortComplex.isoMk (.refl _) (.refl _) o) (ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel 1 0 (by simp)))⟩
  refine ⟨fun i => (ε.app i).hom.toAddMonoidHom, fun i => ⟨(ModuleCat.epi_iff_surjective (ε.app i)).1 inferInstance, fun x => ⟨?_, ?_⟩,
    fun n => ShortComplex.Exact.map (ex n) ((evaluation _ _).obj i)⟩, fun φ x => ?_⟩
  · exact (ShortComplex.moduleCat_exact_iff _).1 (ex0.map ((evaluation _ _).obj i)) x
  · rintro ⟨y, rfl⟩
    have := ConcreteCategory.congr_hom (congr_app w i) y
    exact this
  · have := ConcreteCategory.congr_hom (ε.naturality φ) x
    exact this

end ArtinAllFields.GammaSpaceModel.Witt
