import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelGalois
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.LimitLemma
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisLimitComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGaloisProofs.LimitComplexComparison (matrix_map_rangeRestrict_map_subtype)

theorem operator_matrix_isChainMap {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ)
    (t : Tix D c W0 n) : IsCM (C.d n) (C.d n) (opY C n t) := by
  rcases t with (a | h) | γ
  · exact C.opT_isChain n _
  · exact C.opHc n h
  · exact C.opGc n γ.1

set_option maxHeartbeats 800000 in
theorem join : PadicGaloisComparisonOfFiniteModel := by
  intro hA hM hu hp h1 h2 h3 h4 B D c W0 C hN hS hC n χ f hfin hm hlev hev
  obtain ⟨a1, a2, I, aI, aF, aC⟩ := hA B D c n χ f hfin hm hlev hev
  obtain ⟨πU, hπ, c0, hmod⟩ := hM h1 h2 h3 h4 hu hp B D c W0 C hN hS hC n χ f hfin hm hlev hev a1 a2 I aI aF aC
  refine ⟨πU, hπ, c0, fun cc hcc o i => ?_⟩
  obtain ⟨rkZ, dZ, ι, κ, uZ, nZ, tZ, huZ, hnZ, htZ, fι, fκ, hdd, ⟨m0, hb⟩, hcomm, hlev', e, he⟩ := hmod cc hcc o
  obtain ⟨m1, hb1⟩ := C.bnd
  obtain ⟨g, hg0, hg1, hg2⟩ := ArtinGaloisProofs.LimitComplexComparison.limIsoH B (chS f).range I (C.rk n) rkZ (fun i => (C.d n i).map (chS f).rangeRestrict) dZ ι κ _
    uZ nZ (fun t i => (opY C n t i).map (chS f).rangeRestrict) tZ huZ hnZ
    (fun t => IsCM.map (operator_matrix_isChainMap C n t) _) htZ fι fκ
    (fun i => by rw [← Matrix.map_mul, C.dd, Matrix.map_zero _ (map_zero _)]) hdd
    ⟨max m0 m1, fun j hj => ⟨hb1 n j (lt_of_le_of_lt (le_max_right _ _) hj), hb j (lt_of_le_of_lt (le_max_left _ _) hj)⟩⟩
    a1 aI aF aC hcomm hlev' i
  have hcy : Cy (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i = baseChangeCycles C n (chS f) i := by
    simp only [matrix_map_rangeRestrict_map_subtype]; rfl
  have hbd : Bd (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i = baseChangedBoundaries C n (chS f) i := by
    simp only [matrix_map_rangeRestrict_map_subtype]; cases i <;> rfl
  rw [hcy] at hg0 hg1 hg2
  rw [hbd] at hg0
  obtain ⟨heP, heT, heH, heG⟩ := he i
  refine ⟨(e i).toLinearMap ∘ₗ g, fun x hx => ?_, ?_, fun w j x hx => ?_, fun hh ψ hψ x hx => ?_,
    fun γ hγ hγ' φ hφ x hx => ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact hg0 x hx
  · rw [Submodule.map_comp, hg1, heP]
  · have h := hg2 (Sum.inl (Sum.inl (w, j))) x hx
    simp only [opY, Sum.elim_inl, matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heT]
  · have h := hg2 (Sum.inl (Sum.inr hh)) x hx
    simp only [opY, Sum.elim_inl, Sum.elim_inr, matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heH hh ψ hψ]
  · have h := hg2 (Sum.inr ⟨γ, hγ, hγ'⟩) x hx
    simp only [opY, Sum.elim_inr, matrix_map_rangeRestrict_map_subtype] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, heG γ hγ hγ' φ hφ]
end ArtinGaloisProofs.GaloisLimitComparison
