import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.CartesianClassField
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SingleSectionBijection
set_option linter.unusedSectionVars false
variable {T : Type} [TopologicalSpace T] [CHaus T] {Λ : Type} [CommRing Λ]

theorem bij_single (q : LocalHomeoOver T) {t : T} {e : q.E} (he : q.q ⁻¹' {t} = {e}) (y : Fib (Λ := Λ) q t)
    (hy : (y : q.E →₀ Λ) = Finsupp.single e 1) : Function.Bijective fun r : Λ => r • y := by
  refine ⟨fun r r' h => ?_, fun z => ?_⟩
  · have h1 := congrArg (fun w : Fib (Λ := Λ) q t => (w : q.E →₀ Λ) e) h
    simpa [hy] using h1
  · refine ⟨(z : q.E →₀ Λ) e, Subtype.ext ?_⟩
    have hz : ((z : q.E →₀ Λ)).support ⊆ {e} := by
      intro x hx
      have := z.2 (Finset.mem_coe.2 hx)
      rw [he] at this
      simpa using this
    show (z : q.E →₀ Λ) e • (y : q.E →₀ Λ) = z
    rw [hy, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.support_subset_singleton.1 hz).symm

omit [TopologicalSpace T] [CHaus T] in
theorem bij_of_equiv {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (L : M ≃ₗ[Λ] N) (x : M)
    (h : Function.Bijective fun r : Λ => r • L x) : Function.Bijective fun r : Λ => r • x := by
  have e := L.symm.bijective.comp h
  simpa only [Function.comp_def, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply] using e

theorem bij_sec (q : LocalHomeoOver T) (V : (SpecContinuousFunctions T).Etale) (t : T) (v : Sp ℂ ⟶ V.left) (hv : v ≫ eh V = evalPoint t) (e : q.E)
    (he : q.q ⁻¹' {t} = {e}) (g : (P Λ q).obj.obj (op V))
    (hg : (show goodSub Λ q V from g).1 ⟨v, t, hv⟩ = Finsupp.single e 1)
    (h : v ≫ eh V = eh (top (Sp ℂ)) ≫ evalPoint t) :
    Function.Bijective fun r : Λ => r • sec (𝟙 ((pb Λ (evalPoint t)).obj (P Λ q))) (W := top (Sp ℂ)) v h g := by
  obtain ⟨Ti, hT⟩ := EtaleDuality.B.SkyscraperRestriction.exists_T (Λ := Λ) (evalPoint t) (evalPoint t) (Category.id_comp _) (P Λ q)
  let ve : (BasicOpenRestriction.smallEtaleEvalPoint t).fiber.obj V := Over.homMk v hv
  have h1 := ConcreteCategory.congr_hom (hT V ve h) g
  let L := Ti.symm.toLinearEquiv.trans (FreeSheafStalks.stalkEquiv Λ q t)
  have h2 : L (sec (𝟙 ((pb Λ (evalPoint t)).obj (P Λ q))) (W := top (Sp ℂ)) v h g) =
      FreeSheafStalks.stalkEquiv Λ q t ((BasicOpenRestriction.smallEtaleEvalPoint t).toPresheafFiber V ve (Pre Λ q) g) := by
    refine (congrArg L h1.symm).trans ?_
    show (FreeSheafStalks.stalkEquiv Λ q t) (Ti.inv (Ti.hom _)) = _
    exact congrArg (FreeSheafStalks.stalkEquiv Λ q t) (Iso.hom_inv_id_apply Ti _)
  have h3 : ((L (sec (𝟙 ((pb Λ (evalPoint t)).obj (P Λ q))) (W := top (Sp ℂ)) v h g) : Fib (Λ := Λ) q t) : q.E →₀ Λ) =
      Finsupp.single e 1 := by
    rw [h2]
    exact (FreeSheafStalks.stalkEquiv_germ (Λ := Λ) q ve g).trans hg
  have h4 := bij_of_equiv (M := (Γ' Λ (Sp ℂ)).obj ((pb Λ (evalPoint t)).obj (P Λ q))) (N := Fib (Λ := Λ) q t) L _ (bij_single q he _ h3)
  exact h4

end SingleSectionBijection
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CartesianRestriction
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

omit [TopologicalSpace T] [CHaus T] in
theorem isCartesianOfDegree_of_eq {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y} {a b : DerivedArrowOver f n K L} (e : a = b)
    (h : b.IsCartesianOfDegree) : a.IsCartesianOfDegree := e ▸ h

omit [TopologicalSpace T] [CHaus T] in
theorem act_fac {X Y : SmallScheme₂} {v : X ⟶ Y} {J K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y} (χ : DerivedArrowOver (𝟙 X) 0 J K) (φ : DerivedArrowOver v 0 K L)
    (τ : DerivedArrowOver v 0 J L) (e : χ.comp φ v 0 (Category.id_comp v) (zero_add 0) = τ) (c : EtaleHypercohomology L 0) (hc : (φ.act c 0).IsCartesianOfDegree)
    (hχ : χ.IsCartesianOfDegree) : (τ.act c 0).IsCartesianOfDegree := by
  subst e
  rw [← DerivedArrowOver.act_act χ φ c (Category.id_comp v) (zero_add 0) (zero_add 0) (zero_add 0), DerivedArrowOver.act_id_map]
  exact hχ.comp hc (Category.comp_id _) (zero_add 0)

theorem isCartesianOfDegree_res (q : LocalHomeoOver T) (V : (SpecContinuousFunctions T).Etale) (s : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ q) (eh V) 0) (t : T) (v : Sp ℂ ⟶ V.left)
    (hv : v ≫ eh V = evalPoint t) (e : q.E) (he : q.q ⁻¹' {t} = {e})
    (hs : (show goodSub Λ q V from etSec (P Λ q) V s).1 ⟨v, t, hv⟩ = Finsupp.single e 1) :
    (s.res v (evalPoint t) hv).IsCartesianOfDegree := by
  let F := (pb Λ (evalPoint t)).obj (P Λ q)
  have h : v ≫ eh V = eh (top (Sp ℂ)) ≫ evalPoint t := hv.trans (Category.id_comp _).symm
  have hR : ((DerivedArrowOver.cartesianArrow (eh (top (Sp ℂ))) ((singleTerm₂ Λ _).obj F)).comp (DerivedArrowOver.ofSh (𝟙 F)) (eh (top (Sp ℂ)) ≫ evalPoint t) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) rfl (by omega)
  obtain ⟨φ, hφ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh V) (LocalHomeoSheafComplex Λ q)).bij v (eh (top (Sp ℂ)) ≫ evalPoint t) h 0 0 rfl
    ((derivedEtalePullback Λ (eh (top (Sp ℂ)))).obj ((singleTerm₂ Λ _).obj F))).2
    ((DerivedArrowOver.cartesianArrow (eh (top (Sp ℂ))) ((singleTerm₂ Λ _).obj F)).comp (DerivedArrowOver.ofSh (𝟙 F)) (eh (top (Sp ℂ)) ≫ evalPoint t) 0)
  have hφc : φ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := eh (top (Sp ℂ)) ≫ evalPoint t) (k := 0) h (zero_add 0) (isCartesianOfDegree_of_eq hφ hR) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hb := SingleSectionBijection.bij_sec q V t v hv e he (etSec (P Λ q) V s) hs h
  have hc : (φ.act s 0).IsCartesianOfDegree := SepClosedGeneratorIso.isCartesianOfDegree_of_gen F _ ((congrArg (fun z => Function.Bijective fun r : Λ => r • z)
    (etSec_arrow (𝟙 F) (top (Sp ℂ)) V v h φ hφ s)).mpr hb)
  obtain ⟨χ, hχ⟩ := (hφc.bij (𝟙 (Sp ℂ)) v (Category.id_comp v) 0 0 rfl ((derivedEtalePullback Λ (evalPoint t)).obj (LocalHomeoSheafComplex Λ q))).2
    (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ q) v (eh V) (evalPoint t) hv)
  have hχc : χ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := v) (k := 0) (Category.id_comp v) (zero_add 0)
    (isCartesianOfDegree_of_eq hχ (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _)) hφc
  exact act_fac χ φ _ hχ s hc hχc

end CartesianRestriction
end UniformisedCohomology
end
end
