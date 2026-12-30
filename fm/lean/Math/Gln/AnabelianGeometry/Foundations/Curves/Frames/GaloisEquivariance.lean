import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Frames.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.Frames.ChangeOfFrame

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem frameGaloisEquivariance_of (hJh : PlaceDivisorSeventhStatement) (hQb : Qb) (hUq : PlaceDivisorEighthStatement) (hAc : PlaceDivisorThirdStatement) : J4 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d hd σ
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  obtain ⟨-, hz, hR⟩ := hJh p K k Ω hp hU C hC Φ d hd
  obtain ⟨-, -, hA⟩ := hAc p K k Ω hp hU C hC
  obtain ⟨hX, hV, -⟩ := hA σ
  let s := C.lift σ
  let P : C.CurvePlace₂ → C.CurvePlace₂ := B.HPlace.push s
  have hP : Function.Injective P := B.HPlace.push_injective s
  have hgs : ∀ X : C.Dv, C.gs σ X = Finsupp.mapDomain P X := fun X => rfl
  let Φ' := FramePullback₂.pull Φ P hP
  have hu : ∀ V, B.IsUnif (P V) (s.σ (Φ.t V)) := fun V => (hV V (Φ.t V) 0 0 (Φ.ht V)).1
  let w : C.CurvePlace₂ → Ωˣ := fun V =>
    Units.mk0 (σ.symm (C.cf (P V) (s.σ (Φ.t V)) 0 (Φ.t (P V) / s.σ (Φ.t V))))
      ((map_ne_zero _).2 (UnitConstantCoefficient.ne0 hc (hu V) (UniformizerChange.unif_ratio (hu V) (Φ.ht (P V)))))
  obtain ⟨Q, hQd, hQ⟩ := hQb C.CurvePlace₂ Ω (FrameChangeBilinear.bu Φ Φ' w) (FrameChangeBilinear.bu_comm Φ Φ' w)
  let e : C.Dv → Ω := fun D => σ.symm (d (C.gs σ D)) * (Q D : Ω)
  have hR' : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ e Z h := by
    intro Z hZ
    obtain ⟨h', hmem', hV'⟩ := hR (C.gs σ Z) (by rw [(hX Z).1]; exact hZ)
    let h : C.F := s.σ.symm h'
    have hsh : s.σ h = h' := s.σ.apply_symm_apply h'
    have hmem : h ∈ B.LSp Z := by rw [(hX Z).2.2 h]; rw [hsh]; exact hmem'
    refine ⟨(Q Z : Ω) • h, Submodule.smul_mem _ _ hmem, fun V => ?_⟩
    have hZV : C.gs σ Z (P V) = Z V := B.HDiv.push_apply s Z V
    have hin := (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hmem') (P V) (s.σ (Φ.t V)) (hu V)
    rw [hZV] at hin
    have hq' := congrArg Units.val (hQ Z V)
    rw [Units.val_mul, FrameChangeBilinear.coe_prod_bu_zpow] at hq'
    have hsm : C.cf V (Φ.t V) (Z V) ((Q Z : Ω) • h) = (Q Z : Ω) * C.cf V (Φ.t V) (Z V) h := by
      have h0 := (hc V _ (Φ.ht V)).2.1 (Z V) (-1) 0 0
      have h1 := (hc V _ (Φ.ht V)).2.1 (Z V) (Q Z : Ω) h 0
      simp only [smul_zero, add_zero, neg_mul, one_mul, neg_add_cancel] at h0
      rw [add_zero, h0, add_zero] at h1
      exact h1
    have hsub : C.gs σ (Z - C.pnt V) = C.gs σ Z - C.pnt (P V) := by
      have e1 : C.gs σ (Z - C.pnt V) = C.gs σ Z - C.gs σ (C.pnt V) :=
        map_sub (B.HDiv.push (C.lift σ)) Z (C.pnt V)
      rw [e1]
      congr 1
      exact Finsupp.mapDomain_single
    have hcfA : C.cf (P V) (s.σ (Φ.t V)) (Z V) (s.σ h) = σ (C.cf V (Φ.t V) (Z V) h) :=
      (hV V (Φ.t V) (Z V) h (Φ.ht V)).2
    have hch := UniformizerChange.change hc (hu V) (Φ.ht (P V)) hin
    have hfix : σ.symm (Cv.sg Φ' Z V) = Cv.sg Φ' Z V := by
      unfold Cv.sg
      rw [map_zpow₀, map_neg, map_one]
    have ep : C.pnt V = Finsupp.single V 1 := rfl
    show σ.symm (d (C.gs σ (Z - C.pnt V))) * (Q (Z - C.pnt V) : Ω) =
      Cv.sg Φ Z V * C.cf V (Φ.t V) (Z V) ((Q Z : Ω) • h)
    rw [hsub, hV' (P V), hZV, hch, ← hsh, hcfA, hgs Z, FramePullback₂.sg_mapDomain_eq_sg_pull Φ P hP, map_mul, map_mul,
      hfix, map_zpow₀, AlgEquiv.symm_apply_apply, FrameChangeBilinear.sg_change_of_frame Φ Φ' Z V, hsm, ep, ← hq']
    simp only [w, Units.val_mk0]
    ring
  have hUq' := hUq p K k Ω hp hU C hC Φ d hd e hR'
  have hD0 : d (C.gs σ Φ.D₀) ≠ 0 := fun h0 =>
    (hz (C.gs σ Φ.D₀) (by rw [(hX _).1]; exact Φ.hdeg)).1 h0 (by rw [(hX _).2.1]; exact Φ.hℓ)
  have he0 : e Φ.D₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hD0) (Units.ne_zero _)
  let c : Ωˣ := Units.mk0 (e Φ.D₀) he0
  refine ⟨fun D => Units.map (σ : Ω →* Ω) (c * (Q D)⁻¹),
    FramePullback₂.isQuadraticUnitsFunction_comp_monoidHom (qd_const_mul_inv hQd c) _, fun D hD => ?_⟩
  have h3 : σ.symm (d (C.gs σ D)) * (Q D : Ω) = e Φ.D₀ * d D := hUq' D hD
  have h4 := congrArg σ h3
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at h4
  have hq : σ (Q D : Ω) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_mul, map_inv₀, c]
  field_simp
  linear_combination h4

end PadicSections.G.ThetaVarieties
