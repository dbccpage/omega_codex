import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.OperatorComparisonModel
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.LimitLemma
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RationalComparisonLimit
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem head : LeviComparisonOfFiniteModel := by
  intro hA hM h1 h2 h3 h4 B D c W0 C hN hS hC n χ f hfin hm hlev hev
  obtain ⟨a1, a2, I, aI, aF, aC⟩ := hA B D c n χ f hfin hm hlev hev
  obtain ⟨πU, hπ, c0, hmod⟩ := hM h1 h2 h3 h4 B D c W0 C hN hS hC n χ f hfin hm hlev hev a1 a2 I aI aF aC
  refine ⟨πU, hπ, c0, fun cc hcc o i => ?_⟩
  obtain ⟨rkZ, dZ, ι, κ, uZ, nZ, tZ, huZ, hnZ, htZ, fι, fκ, hdd, ⟨m0, hb⟩, hcomm, hlev', e, he⟩ := hmod cc hcc o
  obtain ⟨m1, hb1⟩ := C.bnd
  let tY : (PlaceOutsideLevel D n × Fin D.N) ⊕ (PlusOperatorIndex D n ⊕ MinusOperatorIndex D n) → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (chS f).range :=
    fun t i => (Sum.elim (fun a : PlaceOutsideLevel D n × Fin D.N => C.opT n (T D c n a.1 (a.2.val + 1)))
      (Sum.elim (fun p : PlusOperatorIndex D n => C.opL n p.1.1.1 true p.1.2) (fun p : MinusOperatorIndex D n => C.opL n p.1.1.1 false p.1.2))
      t i).map (chS f).rangeRestrict
  have htY : ∀ t, IsCM (fun i => (C.d n i).map (chS f).rangeRestrict) (fun i => (C.d n i).map (chS f).rangeRestrict)
      (tY t) := by
    intro t
    rcases t with a | p | p
    · exact IsCM.map (C.opT_isChain n _) _
    · exact IsCM.map (C.opLc n _ _ _) _
    · exact IsCM.map (C.opLc n _ _ _) _
  obtain ⟨g, hg0, hg1, hg2⟩ := ArtinGaloisProofs.LimitComplexComparison.limIsoH B (chS f).range I (C.rk n) rkZ
    (fun i => (C.d n i).map (chS f).rangeRestrict) dZ ι κ _
    uZ nZ tY tZ huZ hnZ htY htZ fι fκ
    (fun i => by rw [← Matrix.map_mul, C.dd, Matrix.map_zero _ (map_zero _)]) hdd
    ⟨max m0 m1, fun j hj => ⟨hb1 n j (lt_of_le_of_lt (le_max_right _ _) hj), hb j (lt_of_le_of_lt (le_max_left _ _) hj)⟩⟩
    a1 aI aF aC hcomm hlev' i
  have hcy : Cy (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i = baseChangeCycles C n (chS f) i := by
    simp only [ArtinGaloisProofs.LimitComplexComparison.matrix_map_rangeRestrict_map_subtype]; rfl
  have hbd : Bd (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i = baseChangedBoundaries C n (chS f) i := by
    simp only [ArtinGaloisProofs.LimitComplexComparison.matrix_map_rangeRestrict_map_subtype]; cases i <;> rfl
  rw [hcy] at hg0 hg1 hg2
  rw [hbd] at hg0
  obtain ⟨heP, heT, heLP, heLM⟩ := he i
  refine ⟨(e i).toLinearMap ∘ₗ g, fun x hx => ?_, ?_, fun w j x hx => ?_, fun w j hj x hx => ?_, fun w j hj x hx => ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact hg0 x hx
  · rw [Submodule.map_comp, hg1, heP]
  · have h := hg2 (Sum.inl (w, j)) x hx
    simp only [tY, Sum.elim_inl, ArtinGaloisProofs.LimitComplexComparison.matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heT]
  · have h := hg2 (Sum.inr (Sum.inl ⟨(w, j), hj⟩)) x hx
    simp only [tY, Sum.elim_inl, Sum.elim_inr, ArtinGaloisProofs.LimitComplexComparison.matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heLP ⟨(w, j), hj⟩]
  · have h := hg2 (Sum.inr (Sum.inr ⟨(w, j), hj⟩)) x hx
    simp only [tY, Sum.elim_inr, ArtinGaloisProofs.LimitComplexComparison.matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heLM ⟨(w, j), hj⟩]
end ArtinGaloisProofs.RationalComparisonLimit
