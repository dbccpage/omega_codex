import Mathlib
open CategoryTheory Limits Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Prods
variable {R J : Type} [Ring R] {C : Type*} [Category* C]

theorem isLimit_types {K : Discrete J ⥤ Type} (c : Cone K) :
    Nonempty (IsLimit c) ↔ Bijective fun (x : c.pt) (j : J) => c.π.app ⟨j⟩ x := by
  rw [Types.isLimit_iff, bijective_iff_existsUnique]
  refine ⟨fun h y => ?_, fun h y _ => ?_⟩
  · obtain ⟨x, e, u⟩ := h (fun j => y j.as) (by rintro ⟨i⟩ ⟨j⟩ ⟨⟨⟨⟩⟩⟩; exact ConcreteCategory.congr_hom (K.map_id _) _)
    exact ⟨x, funext fun j => e ⟨j⟩, fun z hz => u z fun j => congrFun hz j.as⟩
  · obtain ⟨x, e, u⟩ := h fun j => y ⟨j⟩
    exact ⟨x, fun j => congrFun e j.as, fun z hz => u z (funext fun j => hz ⟨j⟩)⟩

theorem preserves_iff (F : C ⥤ ModuleCat.{0} R) {Y : J → C} {c : Fan Y} (hc : IsLimit c) :
    PreservesLimit (Discrete.functor Y) F ↔ Bijective fun x j => F.map (c.proj j) x :=
  Iff.trans ⟨fun _ => ⟨isLimitOfPreserves _ (isLimitOfPreserves F hc)⟩,
    fun ⟨h⟩ => preservesLimit_of_preserves_limit_cone hc (isLimitOfReflects (forget _) h)⟩
    (isLimit_types ((forget _).mapCone (F.mapCone c)))

open ShortComplex in
theorem bijective_homology {S : ShortComplex (ModuleCat.{0} R)} {T : J → ShortComplex (ModuleCat.{0} R)} (φ : ∀ j, S ⟶ T j)
    (h₁ : Surjective fun x j => (φ j).τ₁ x) (h₂ : Bijective fun x j => (φ j).τ₂ x) (h₃ : Function.Injective fun x j => (φ j).τ₃ x) :
    Bijective fun x j => homologyMap (φ j) x := by
  have inj (S : ShortComplex (ModuleCat.{0} R)) := (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
  have sur (S : ShortComplex (ModuleCat.{0} R)) := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance
  have cyc (S : ShortComplex (ModuleCat.{0} R)) : Function.Exact S.iCycles S.g :=
    (ShortExact.moduleCat_exact_iff_function_exact _).1 (exact_of_f_is_kernel (.mk _ _ S.iCycles_g) S.cyclesIsKernel)
  have bd (S : ShortComplex (ModuleCat.{0} R)) : Function.Exact S.toCycles S.homologyπ :=
    (ShortExact.moduleCat_exact_iff_function_exact _).1 (exact_of_g_is_cokernel (.mk _ _ S.toCycles_comp_homologyπ) S.homologyIsCokernel)
  have ni (j : J) (x : S.cycles) : (φ j).τ₂ (S.iCycles x) = (T j).iCycles (cyclesMap (φ j) x) := congr($(cyclesMap_i (φ j)) x).symm
  have nπ (j : J) (x : S.cycles) : homologyMap (φ j) (S.homologyπ x) = (T j).homologyπ (cyclesMap (φ j) x) :=
    congr($(homologyπ_naturality (φ j)) x)
  refine ⟨(injective_iff_map_eq_zero (LinearMap.pi fun j => (homologyMap (φ j)).hom)).2 ((sur S).forall.2 fun z e => ?_), fun y => ?_⟩
  · choose a ha using fun j => (bd (T j) _).1 ((nπ j z).symm.trans (congrFun e j))
    obtain ⟨a, rfl⟩ := h₁ a
    refine (bd S z).2 ⟨a, inj S (h₂.1 (funext fun j => ?_))⟩
    simp only [ni, ← ha]
    exact congrArg (T j).iCycles congr($(toCycles_naturality (φ j)) a)
  · choose z hz using fun j => sur (T j) (y j)
    obtain ⟨x, hx⟩ := h₂.2 fun j => (T j).iCycles (z j)
    obtain ⟨x, rfl⟩ := (cyc S x).1 (h₃ (funext fun j => (ConcreteCategory.congr_hom (φ j).comm₂₃ x).symm.trans
      (((cyc (T j) _).2 ⟨z j, (congrFun hx j).symm⟩).trans (map_zero (φ j).τ₃.hom).symm)))
    exact ⟨S.homologyπ x, funext fun j => (nπ j x).trans (by rw [inj (T j) ((ni j x).symm.trans (congrFun hx j)), hz])⟩

open HomologicalComplex in
theorem preserves_homology {I ι : Type} [SmallCategory I] {c : ComplexShape ι} (Y : J → HomologicalComplex (I ⥤ ModuleCat.{0} R) c)
    (n : ι) : PreservesLimit (Discrete.functor Y) (homologyFunctor _ c n) := by
  refine preservesLimit_of_evaluation _ _ fun i => ?_
  let ev := (evaluation I (ModuleCat.{0} R)).obj i
  have k (a : ι) := (preserves_iff (HomologicalComplex.eval _ c a ⋙ ev) (productIsProduct Y)).1 inferInstance
  exact (preservesLimit_iff_of_natIso _ ((shortComplexFunctor _ c n).isoWhiskerLeft (ShortComplex.homologyFunctorIso ev))).1
    ((preserves_iff _ (productIsProduct Y)).2
      (bijective_homology (fun j => (shortComplexFunctor _ c n ⋙ ev.mapShortComplex).map (Pi.π Y j)) (k _).2 (k _) (k _).1))

end ArtinAllFields.GammaSpaceModel.Prods
