import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.DegreeOne
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_E

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem fin_tower (e : L →ₐ[K] L) (x : L) :
    Module.finrank (IntermediateField.adjoin K {e x}) L =
      Module.finrank (IntermediateField.adjoin K {x}) L * Module.finrank e.fieldRange L := by
  have hAB : IntermediateField.adjoin K {e x} ≤ e.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨x, rfl⟩
  rw [← IntermediateField.relfinrank_mul_finrank_top hAB,
    ← IntermediateField.relfinrank_comap_comap_eq_relfinrank_of_le _ _ e le_rfl]
  have hB : e.fieldRange.comap e = ⊤ := by
    ext z; simp only [IntermediateField.mem_top, iff_true]; exact ⟨z, rfl⟩
  have hA : (IntermediateField.adjoin K {e x}).comap e = IntermediateField.adjoin K {x} := by
    have : IntermediateField.adjoin K {e x} = (IntermediateField.adjoin K {x}).map e := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
    rw [this]
    ext z
    change e z ∈ (IntermediateField.adjoin K {x}).map e ↔ _
    rw [IntermediateField.mem_map]
    constructor
    · rintro ⟨w, hw, hwz⟩; rw [← e.toRingHom.injective hwz]; exact hw
    · intro hz; exact ⟨z, hz, rfl⟩
  rw [hA, hB, IntermediateField.relfinrank_top_right]

section P
open PadicSections.B PadicSections.G.LocalCurveModels
variable [IsAlgClosed K]

theorem comap_place (hL : IsFunField K L) (e : L →ₐ[K] L) (Q' : HPlace K L) :
    ∃ Q : HPlace K L, Q'.1.comap e.toRingHom = Q.1 := by
  have hK : ∀ c, algebraMap K L c ∈ Q'.1.comap e.toRingHom := by
    intro c; show e (algebraMap K L c) ∈ Q'.1; rw [e.commutes]; exact Q'.2.1 c
  refine ⟨⟨Q'.1.comap e.toRingHom, hK, ?_⟩, rfl⟩
  intro hV
  have hmem : ∀ z, e z ∈ Q'.1 := fun z => by
    have : z ∈ Q'.1.comap e.toRingHom := by rw [hV]; exact ValuationSubring.mem_top z
    exact this
  let ψ : L →+* K := (LtL_E2_A.rs hL Q').comp (e.toRingHom.codRestrict Q'.1 hmem)
  have hψ : ∀ c, ψ (algebraMap K L c) = c := by
    intro c
    have : (e.toRingHom.codRestrict Q'.1 hmem) (algebraMap K L c) = ⟨algebraMap K L c, Q'.2.1 c⟩ :=
      Subtype.ext (e.commutes c)
    simp only [ψ, RingHom.comp_apply, this]
    exact LtL_E2_A.rs_algebraMap₂ hL Q' c
  obtain ⟨t, ht, -⟩ := hL.2.1
  have h0 : ψ (t - algebraMap K L (ψ t)) = 0 := by rw [map_sub, hψ, sub_self]
  have h1 : t = algebraMap K L (ψ t) := sub_eq_zero.mp ((map_eq_zero_iff ψ ψ.injective).mp h0)
  exact ht (h1 ▸ isAlgebraic_algebraMap (ψ t))

omit [IsAlgClosed K] in
theorem not_nonconstant_zero_point {b : K} : ¬ IsNonconstantPoint b (0 : PtL b L) := fun h => h ⟨0, ct_zero₂ (a := b)⟩

variable {b : K} {U0 : PtL b L}
variable (hE1 : E1) (hIz : H.PointMapFibreStatement) (hL : IsFunField K L) (hb : IsLegendreParameter b) (hv : Function.Bijective (vp b U0))
  (hU : ∀ v : PtL b L, IsNonconstantPoint b v → ∃ e : L →ₐ[K] L, H.mp b e U0 = v)
include hE1 hIz hL hb hv hU

theorem Wf_mul {δ δ' : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (h' : ∃ w : PtL b L, ∀ Q, vp b w Q = δ' (vp b U0 Q)) (hδ' : δ' ≠ 0) :
    ∃ e : L →ₐ[K] L, H.mp b e U0 = LtL_T2_D.PointOfEndomorphism b U0 δ' ∧
      LtL_T2_D.PointOfEndomorphism b U0 (δ * δ') = H.mp b e (LtL_T2_D.PointOfEndomorphism b U0 δ) := by
  obtain ⟨e, he⟩ := hU _ (LtL_T2_D.nc_wf_of_ne_zero hv h' hδ')
  refine ⟨e, he, LtL_T2_D.Wf_eq hE1 hIz hL hb hv (fun Q' => ?_)⟩
  obtain ⟨Q, hQ⟩ := comap_place hL e Q'
  rw [LegendreSpecialization.vp_mp_eq_of_comap_eq e hb _ Q Q' hQ, LtL_T2_D.Wf_spec h, ← LegendreSpecialization.vp_mp_eq_of_comap_eq e hb U0 Q Q' hQ, he,
    LtL_T2_D.Wf_spec h']
  rfl

theorem degree_pointOfEndomorphism_mul (hPG : H.DegreeParallelogramLaw) (h1 : H.dg b U0 = 1) {δ δ' : AddMonoid.End (Pt b)}
    (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (h' : ∃ w : PtL b L, ∀ Q, vp b w Q = δ' (vp b U0 Q)) (hδ : δ ≠ 0) (hδ' : δ' ≠ 0) :
    H.dg b (LtL_T2_D.PointOfEndomorphism b U0 (δ * δ')) = H.dg b (LtL_T2_D.PointOfEndomorphism b U0 δ) * H.dg b (LtL_T2_D.PointOfEndomorphism b U0 δ') := by
  obtain ⟨e, he, hm⟩ := Wf_mul hE1 hIz hL hb hv hU h h' hδ'
  have coords : ∀ u : PtL b L, IsNonconstantPoint b u → ∃ x y, HasAffineCoordinates₂ u x y := by
    intro u hu
    rcases LtL_TR_A.co_cases u with h0 | hxy
    · exact absurd (h0 ▸ hu) not_nonconstant_zero_point
    · exact hxy
  have hone : (1 : AddMonoid.End (Pt b)) ≠ 0 := by
    have := PadicSections.G.LtL_T2_C.pt_infinite hb
    obtain ⟨P, hP⟩ := exists_ne (0 : Pt b)
    intro h0; exact hP (by simpa using DFunLike.congr_fun h0 P)
  have hU0 : IsNonconstantPoint b U0 := by
    have := LtL_T2_D.nc_wf_of_ne_zero hv (δ := 1) ⟨U0, fun _ => rfl⟩ hone
    rwa [LtL_T2_D.Wf_one hE1 hIz hL hb hv] at this
  obtain ⟨x, y, hxy⟩ := coords _ (LtL_T2_D.nc_wf_of_ne_zero hv h hδ)
  obtain ⟨x0, y0, hxy0⟩ := coords _ hU0
  have p1 := (hPG K L b hL hb (H.mp b e (LtL_T2_D.PointOfEndomorphism b U0 δ)) 0).2.2 _ _ (LtL_TR_A.co_mp b e hxy)
  have p2 := (hPG K L b hL hb (LtL_T2_D.PointOfEndomorphism b U0 δ) 0).2.2 _ _ hxy
  have p3 := (hPG K L b hL hb (H.mp b e U0) 0).2.2 _ _ (LtL_TR_A.co_mp b e hxy0)
  have p4 := (hPG K L b hL hb U0 0).2.2 _ _ hxy0
  rw [fin_tower] at p1 p3
  rw [← hm] at p1
  rw [he] at p3
  rw [h1] at p4
  push_cast at p1 p3
  rw [← p2] at p1
  rw [← p4] at p3
  nlinarith

end P

end PadicSections.G.LtL_T2_E
