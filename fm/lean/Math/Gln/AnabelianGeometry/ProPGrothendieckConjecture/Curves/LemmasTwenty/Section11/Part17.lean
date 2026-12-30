import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem eventually_prime_pow_logDeriv_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
    {L : IntermediateField (Qb p) F} {s : F} (hs : IsSmoothWithCoordinate v D L s) {ρ : ℝ} (r : 0 < ρ) : ∀ᶠ m in atTop, ∀ w ∈ L, w ≠ 0 → v (p ^ m * D w / w) < ρ := (xa_small v hc (v (D s) / ρ)).mono fun m hm w hw h0 => by
  have := (hs.2.2.2.2 w hw).2
  rw [← mul_div_assoc, div_lt_one r] at hm
  rw [map_div₀, map_mul, map_pow, mul_div_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (v.nonneg _) _)) hm
  rwa [div_le_iff₀' (v.pos h0)]
theorem xa_of (lu : SmoothLayersFormModPower) : TowerAuxiliaryStatement := by
  rintro p _ Y T J _ v D ζ r N U s hζ nU - - hv K kN c c0 _ rfl
  have hL := fun j (O : OpenSubgroup Y.Q) o => ((lu p Y T (v j) D ζ U (s j) (hv j).1 (hv j).2.1 hζ (hv j).2.2.2.1).2.2.1 O o).1
  have hK := fun j (O : OpenSubgroup Y.Q) o e m c => ((lu p Y T (v j) D ζ O _ (hv j).1 (hv j).2.1 hζ (hL j O o).choose_spec).2.2.2 e m c).1
  have r0 := fun j => mul_pos c0 (hv j).2.2.1
  have ad : ∀ j (a b : T.KK), v j a < c * r j → v j b < c * r j → v j (a + b) < c * r j := fun j a b ha hb => ((hv j).1 a b).trans_lt (max_lt ha hb)
  refine ⟨⟨U, 1, nU, le_rfl, ⟨kN.trans nU, continuous_const, fun _ _ => rfl⟩, fun j => ⟨by simpa using (hv j).2.2.1.le, continuous_const,
    (eventually_prime_pow_logDeriv_lt (hv j).2.1 (hv j).2.2.2.1 (r0 j)).mono fun m hm y hy => ?_⟩⟩, ?_⟩
  · have a := xa_appr (hζ m).1.pow_eq_one (0 : ℤ_[p]) 0
    rw [add_zero, left_eq_mul₀ (pow_ne_zero _ ((hζ m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)))] at a
    rw [sub_zero]
    exact hm y (subset_adjoin _ _ fun d hd => (hy.2 ⟨d, hd⟩).trans ((congrArg (· • y) a).trans (one_smul _ _))) hy.1
  rintro ξ ⟨O, e, hO, oU, ⟨k1, hce, he⟩, hl⟩
  refine ⟨fun μ hμ => ⟨O, e, hO, oU, ⟨k1, hce, he⟩, fun j => ⟨(hμ j).1, hce, (hl j).2.2.mono fun m hm y hy => ?_⟩⟩, ?_⟩
  · have := ad j _ _ (hm y hy) (show v j (ξ - μ) < _ by rw [(v j).map_sub]; exact (hμ j).2)
    rwa [sub_add_sub_cancel] at this
  rintro ξ' ⟨O', e', hO', oU', ⟨k2, hce', he'⟩, hl'⟩
  let i : (O ⊓ O').toSubgroup →* O.toSubgroup := Subgroup.inclusion fun _ h => h.1
  let i' : (O ⊓ O').toSubgroup →* O'.toSubgroup := Subgroup.inclusion fun _ h => h.2
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have ci' : Continuous i' := continuous_subtype_val.subtype_mk _
  have cc := (hce.comp ci).div' (hce'.comp ci')
  refine ⟨O ⊓ O', e.comp i / e'.comp i', fun d h => ⟨hO h, hO' h⟩, fun d h => oU h.1, ⟨fun d h => ⟨k1 h, k2 h⟩, cc, fun d h => ?_⟩, fun j => ⟨?_, cc, ?_⟩⟩
  · show e (i d) / e' (i' d) = 1
    rw [he (i d) h, he' (i' d) h, div_one]
  · have := (hv j).1 ξ (-ξ')
    rw [(v j).map_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le (hl j).1 (hl' j).1)
  obtain ⟨u, hu⟩ := hL j (O ⊓ O') fun d h => oU h.1
  filter_upwards [(hl j).2.2, (hl' j).2.2, eventually_prime_pow_logDeriv_lt (hv j).2.1 hu (r0 j)] with m hm hm' hmu y hy
  obtain ⟨z, hz⟩ := hK j O oU e m hce
  obtain ⟨z', hz'⟩ := hK j O' oU' e' m hce'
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
  have b1 := hmu _ hw (div_ne_zero (mul_ne_zero y0 z0') z0)
  have b2 := ad j _ _ (ad j _ _ b1 (hm z hz)) (show v j (ξ' - p ^ m * D z' / z') < c * r j by rw [(v j).map_sub]; exact hm' z' hz')
  convert b2 using 2
  rw [Derivation.leibniz_div, Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring
end ProPGrothendieck.CurveTowers.T.K
