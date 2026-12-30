import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)

theorem xa_appr {p : ℕ} [Fact p.Prime] {M : Type} [Monoid M] {z : M} {m : ℕ} (hz : z ^ p ^ m = 1) (a b : ℤ_[p]) :
    z ^ (a + b).appr m = z ^ a.appr m * z ^ b.appr m := by
  have h : ∀ c : ℤ_[p], ((c.appr m : ℕ) : ZMod (p ^ m)) = PadicInt.toZModPow m c := fun _ => rfl
  rw [← pow_add]
  refine pow_eq_pow_of_modEq ?_ hz
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, h, h, h, map_add]

theorem xa_small {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ)
    (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (C : ℝ) : ∀ᶠ m in atTop, v (p : F) ^ m * C < 1 := by
  have h1 : v (p : F) < 1 := by
    rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) h1).mul_const C
  rw [zero_mul] at this
  exact this.eventually (gt_mem_nhds one_pos)

theorem xa_log {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
    {L : IntermediateField (Qb p) F} {s w : F} (hs : IsSmoothWithCoordinate v D L s) (hw : w ∈ L) (h0 : w ≠ 0) {m : ℕ} (hm : v (p : F) ^ m * v (D s) < 1) :
    v (p ^ m * D w / w) < 1 := by
  have := (hs.2.2.2.2 w hw).2
  have hp := v.pos h0
  rw [map_div₀, map_mul, map_pow, mul_div_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (v.nonneg _) _)) hm
  rwa [div_le_iff₀' hp]

theorem xa_of (hL : AllLayersSmoothWithCoordinate) (hK : KummerFormExists) : LeadingTermsFormGroup₂ := by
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
end ProPGrothendieck.CurveTowers.F
