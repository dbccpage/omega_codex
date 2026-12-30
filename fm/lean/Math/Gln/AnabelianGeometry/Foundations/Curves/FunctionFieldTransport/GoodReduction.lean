import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F F' : Type} [Field F] [Field F']
  [Algebra E F] [Algebra E F'] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem comap_symm_valuation_lt_one_iff {F F' : Type} [Field F] [Field F'] (e : F ≃+* F')
    (V : ValuationSubring F) (x : F) :
    (V.comap e.symm.toRingHom).valuation (e x) < 1 ↔ V.valuation x < 1 := by
  have h := comap_symm_valuation_lt_iff e V x 1
  rwa [map_one, map_one, map_one] at h

def TransportedRingToRing (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') :
    G.A.comap e.toRingEquiv.symm.toRingHom →+* G.A where
  toFun y := ⟨e.symm y, y.2⟩
  map_one' := Subtype.ext (map_one e.symm)
  map_mul' a b := Subtype.ext (map_mul e.symm (a : F') b)
  map_zero' := Subtype.ext (map_zero e.symm)
  map_add' a b := Subtype.ext (map_add e.symm (a : F') b)

theorem transportedRingToRing_apply (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F')
    (y : G.A.comap e.toRingEquiv.symm.toRingHom) :
    (TransportedRingToRing G e y : F) = e.symm y := rfl

def GoodReductionMapAlgEquiv (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') : GoodRed E O F' Fb where
  A := G.A.comap e.toRingEquiv.symm.toRingHom
  int_iff c := by
    rw [ValuationSubring.mem_comap]
    show e.symm (algebraMap E F' c) ∈ G.A ↔ _
    rw [AlgEquiv.commutes]; exact G.int_iff c
  val_surj a := by
    obtain ⟨c, hc⟩ := G.val_surj (e.symm a)
    refine ⟨c, ?_⟩
    have := (comap_symm_valuation_eq_iff e.toRingEquiv G.A (e.symm a) (algebraMap E F c)).2 hc
    simpa using this
  res := G.res.comp (TransportedRingToRing G e)
  res_surj b := by
    obtain ⟨a, rfl⟩ := G.res_surj b
    refine ⟨⟨e a, by
      show e.toRingEquiv.symm.toRingHom (e a) ∈ G.A
      simp⟩, ?_⟩
    show G.res (TransportedRingToRing G e _) = _
    congr 1
    apply Subtype.ext
    rw [transportedRingToRing_apply]
    simp
  res_eq_zero a := by
    show G.res (TransportedRingToRing G e a) = 0 ↔ _
    rw [G.res_eq_zero]
    have := comap_symm_valuation_lt_one_iff e.toRingEquiv G.A (e.symm a)
    simp only [AlgEquiv.coe_ringEquiv, AlgEquiv.apply_symm_apply] at this
    exact this.symm
  res_const c hc := by
    show G.res (TransportedRingToRing G e _) = _
    rw [← G.res_const c hc]
    congr 1
    apply Subtype.ext
    rw [transportedRingToRing_apply]
    simp
  genus := G.genus
  fun_F := isFunField_of_algEquiv e G.fun_F
  isFunField_reduction := G.isFunField_reduction
  genus_F := isGenus_of_algEquiv e G.genus_F
  isGenus_reduction := G.isGenus_reduction

theorem apply_mem_goodReductionMapAlgEquiv_iff (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (x : F) :
    e x ∈ (GoodReductionMapAlgEquiv G e).A ↔ x ∈ G.A := by
  show e.toRingEquiv.symm.toRingHom (e x) ∈ G.A ↔ _
  simp

theorem mem_goodReductionMapAlgEquiv_iff (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (y : F') :
    y ∈ (GoodReductionMapAlgEquiv G e).A ↔ e.symm y ∈ G.A := Iff.rfl

theorem goodReductionMapAlgEquiv_red (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (x : F) :
    (GoodReductionMapAlgEquiv G e).red (e x) = G.red x := by
  by_cases hx : x ∈ G.A
  · rw [Defs_red_mem _ ((apply_mem_goodReductionMapAlgEquiv_iff G e x).2 hx), Defs_red_mem _ hx]
    show G.res (TransportedRingToRing G e _) = _
    congr 1
    apply Subtype.ext
    show e.symm (e x) = x
    simp
  · unfold GoodRed.red
    rw [dif_neg hx, dif_neg (fun h => hx ((apply_mem_goodReductionMapAlgEquiv_iff G e x).1 h))]

theorem noDefect_goodReductionMapAlgEquiv (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (h : G.NoDefect) :
    (GoodReductionMapAlgEquiv G e).NoDefect := by
  obtain ⟨x, hx, ht, h0, h1⟩ := h
  refine ⟨e x, (apply_mem_goodReductionMapAlgEquiv_iff G e x).2 hx, ?_, ?_, ?_⟩
  · rw [goodReductionMapAlgEquiv_red]; exact ht
  · rw [← finrank_adjoin_simple_algEquiv]; exact h0
  · rw [← finrank_adjoin_simple_algEquiv, goodReductionMapAlgEquiv_red]; exact h1

end G
end PadicSections
