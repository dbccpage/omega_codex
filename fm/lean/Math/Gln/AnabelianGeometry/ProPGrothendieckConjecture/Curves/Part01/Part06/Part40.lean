import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.CurveTowers.F (xa_appr xa_small xa_log)
open AbsoluteGrothendieck.L0 (Qb)

theorem xa_of (hL : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (hK : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) : ProPGrothendieck.CurveTowers.A.P.LeadingTermsFormGroup := by
  intro p _ Y T v D ζ t x hna hc hζ hR hi ht hx hD
  have hL := (hL p Y T v D ζ t x hna hc hζ hR hi ht hx hD).2
  have hK := hK p Y T v D ζ t x hna hc hζ hR hi ht hx hD
  have ad : ∀ a b : T.KK, v a < 1 → v b < 1 → v (a + b) < 1 := fun a b ha hb => (hna a b).trans_lt (max_lt ha hb)
  refine ⟨⟨by simp, ⊤, 1, fun _ _ => trivial, fun _ _ => rfl, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := (hL ⊤).1
    exact ((hK ⊤ 1 s 0 continuous_const hs).2 1).2 (fun _ _ => rfl) one_pos
  rintro ξ ⟨h1, O, e, hO, he, hce, hl⟩
  refine ⟨fun μ hμ => ⟨?_, O, e, hO, he, hce, hl.mono fun m hm y hy => ?_⟩, ?_⟩
  · have := hna (μ - ξ) ξ
    rw [sub_add_cancel] at this
    exact this.trans (max_le hμ.le h1)
  · have := ad _ _ (hm y hy) (show v (ξ - μ) < 1 by rwa [v.map_sub])
    rwa [sub_add_sub_cancel] at this
  rintro ξ' ⟨h1', O', e', hO', he', hce', hl'⟩
  let i : (O ⊓ O').toSubgroup →* O.toSubgroup := Subgroup.inclusion fun _ h => h.1
  let i' : (O ⊓ O').toSubgroup →* O'.toSubgroup := Subgroup.inclusion fun _ h => h.2
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have ci' : Continuous i' := continuous_subtype_val.subtype_mk _
  refine ⟨?_, O ⊓ O', e.comp i / e'.comp i', fun d h => ⟨hO h, hO' h⟩, fun d h => ?_, (hce.comp ci).div' (hce'.comp ci'), ?_⟩
  · have := hna ξ (-ξ')
    rw [v.map_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le h1 h1')
  · show e (i d) / e' (i' d) = 1
    rw [he (i d) h, he' (i' d) h, div_one]
  obtain ⟨s, hs⟩ := (hL O).1
  obtain ⟨s', hs'⟩ := (hL O').1
  obtain ⟨u, hu⟩ := (hL (O ⊓ O')).1
  filter_upwards [hl, hl', xa_small v hc (v (D u))] with m hm hm' hmu y hy
  obtain ⟨z, hz⟩ := (hK O e s m hce hs).1
  obtain ⟨z', hz'⟩ := (hK O' e' s' m hce' hs').1
  have y0 := hy.1
  have z0 := hz.1
  have z0' := hz'.1
  have hw : y * z' / z ∈ fx (Qb p) T.af (O ⊓ O').toSubgroup := by
    refine subset_adjoin _ _ fun d hd => ?_
    have a1 := hy.2 ⟨d, hd⟩
    have a2 := hz.2 (i ⟨d, hd⟩)
    have a3 := hz'.2 (i' ⟨d, hd⟩)
    have a4 := xa_appr (hζ m).1.pow_eq_one ((e.comp i / e'.comp i') ⟨d, hd⟩).toAdd (e' (i' ⟨d, hd⟩)).toAdd
    rw [show ((e.comp i / e'.comp i') ⟨d, hd⟩).toAdd + (e' (i' ⟨d, hd⟩)).toAdd = (e (i ⟨d, hd⟩)).toAdd from sub_add_cancel _ _] at a4
    have n0 : T.af d z ≠ 0 := (map_ne_zero _).2 z0
    rw [map_div₀, map_mul, div_eq_div_iff n0 z0]
    change T.af d y = _ at a1
    change T.af d z = _ at a2
    change T.af d z' = _ at a3
    rw [a1, a2, a3, a4]
    simp only [Algebra.smul_def, map_mul]
    ring
  have b1 := xa_log hu hw (div_ne_zero (mul_ne_zero y0 z0') z0) hmu
  have b2 := ad _ _ (ad _ _ b1 (hm z hz)) (show v (ξ' - p ^ m * D z' / z') < 1 by rw [v.map_sub]; exact hm' z' hz')
  convert b2 using 2
  rw [Derivation.leibniz_div, Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring
end ProPGrothendieck.CurveTowers.A.P
