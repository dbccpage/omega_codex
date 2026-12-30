import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Values

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry MonObj AbelianCuspForms ProPGrothendieck.FW

variable {K k F : Type} [Field K] [Field k] [Field F] [Algebra K k] [Algebra k F] [Algebra K F]

def conjugatePlace {g : k ≃ₐ[K] k} {s : F ≃ₐ[K] F}
    (hs : ∀ c, s (algebraMap k F c) = algebraMap k F (g c)) (V : Pl k F) : Pl k F := by
  refine ⟨V.1.comap s.toRingEquiv.symm.toRingHom, g.surjective.forall.2 fun c => ?_,
    fun hV => V.2.2 (eq_top_iff.2 fun z _ => ?_)⟩
  · change s.symm _ ∈ V.1
    rw [← hs, s.symm_apply_apply]
    exact V.2.1 c
  · have hz : s.symm (s z) ∈ V.1 := hV.ge (ValuationSubring.mem_top (s z))
    rwa [s.symm_apply_apply] at hz

namespace IsJacobian
variable [IsScalarTower K k F] {J : AbelianVariety K} {α : Point J F} {a : Pl k F → Point J k}
  (h : IsJacobian J α a)

def classDegree : Pic k F →+ ℤ :=
  QuotientAddGroup.lift _ (Finsupp.liftAddHom fun _ => .id ℤ) fun D hD =>
    ((h.abel D).1 ((QuotientAddGroup.eq_zero_iff D).2 hD)).1

def classSum : Pic k F →+ Additive (Point J k) :=
  QuotientAddGroup.lift _ (Finsupp.liftAddHom fun V => zmultiplesHom _ (.ofMul (a V))) fun D hD =>
    ((h.abel D).1 ((QuotientAddGroup.eq_zero_iff D).2 hD)).2

theorem classDegree_mk (D : Pl k F →₀ ℤ) : h.classDegree D = D.sum fun _ n => n := rfl

theorem classSum_mk (D : Pl k F →₀ ℤ) : (h.classSum D).toMul = D.prod fun V n => a V ^ n := rfl

theorem class_ext {x y : Pic k F} (hd : h.classDegree x = h.classDegree y)
    (hs : h.classSum x = h.classSum y) : x = y := by
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (x - y)
  rw [← sub_eq_zero, ← hD, h.abel, ← h.classDegree_mk, ← h.classSum_mk, hD, map_sub, map_sub,
    hd, hs]
  simp

theorem classDegree_torsion (x : To k F) : h.classDegree x = 0 :=
  (h.classDegree.isOfFinAddOrder x.2).eq_zero'

theorem sumsTo_iff_classSum (x : To k F) (y : Point J k) :
    SumsTo J a x y ↔ (h.classSum x).toMul = y := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    rw [hD, classSum_mk]
  · rintro rfl
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
    exact ⟨D, hD.symm, by rw [← hD, classSum_mk]⟩

theorem exists_torsion_classSum_eq {y : Additive (Point J k)} (hy : IsOfFinAddOrder y) :
    ∃ x : To k F, h.classSum x = y := by
  obtain ⟨D, hd, hs⟩ := h.jacobi y.toMul
  replace hs : h.classSum D = y := hs
  obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
  refine ⟨⟨D, isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, h.class_ext ?_ ?_⟩⟩, hs⟩
  · rw [map_nsmul, classDegree_mk, hd, map_zero, smul_zero]
  · rw [map_nsmul, hs, hny, map_zero]

theorem classSum_conjugate [IsAlgClosed k] (hF : Fn k F) {g : k ≃ₐ[K] k} {s : F ≃ₐ[K] F}
    (hs : ∀ c, s (algebraMap k F c) = algebraMap k F (g c)) (hα : mapPoint J s.toAlgHom α = α)
    (D : Pl k F →₀ ℤ) : (h.classSum (D.mapDomain (conjugatePlace hs) : Pl k F →₀ ℤ)).toMul =
      mapPoint J g.toAlgHom (h.classSum D).toMul := by
  have ha (V : Pl k F) : a (conjugatePlace hs V) = mapPoint J g.toAlgHom (a V) := by
    refine (h.value _).unique hF ?_
    rw [← hα]
    refine (h.value V).map hF hs (SetLike.ext fun z => ?_)
    change _ ↔ s.symm (s z) ∈ V.1
    rw [s.symm_apply_apply]
  rw [classSum_mk, classSum_mk, map_finsuppProd,
    Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) fun _ => zpow_add _]
  simp only [ha, map_zpow]

end IsJacobian

theorem torsionOfJacobian : TorsionOfJacobian := by
  intro K k F _ _ _ _ _ _ _ _ J α a hF h
  refine ⟨h.classSum.comp (AddSubgroup.subtype _), fun x y hxy => ?_, h.sumsTo_iff_classSum,
    fun _ => h.exists_torsion_classSum_eq, fun g s hs hα x x' => ?_⟩
  · exact Subtype.ext (h.class_ext (by rw [h.classDegree_torsion, h.classDegree_torsion]) hxy)
  change _ ↔ (h.classSum x').toMul = mapPoint J g.toAlgHom (h.classSum x).toMul
  constructor
  · rintro ⟨D, r, hr, hx, hx'⟩
    obtain rfl : r = conjugatePlace hs := funext fun V => Subtype.ext (hr V)
    rw [hx, hx', h.classSum_conjugate hF hs hα]
  · intro hx'
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
    refine ⟨D, conjugatePlace hs, fun _ => rfl, hD.symm,
      h.class_ext ?_ (Additive.toMul.injective ?_)⟩
    · rw [h.classDegree_mk, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
        ← h.classDegree_mk, hD, h.classDegree_torsion, h.classDegree_torsion]
    · rw [h.classSum_conjugate hF hs hα, hD, hx']

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
