import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part41
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Multiplicative Topology Subgroup
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ exists_eq_algebraMap_add_mul_of_mem valuation_mul_lt_one_of_mem₃)
open ProPGrothendieck.CurveTowers.W hiding CuspidalCircleCondition CuspidalDiscCondition CuspidalLeadCondition CuspidalModelCondition CuspidalLeadingTermExists D0 ForAllCuspidalTowers ForAllSurfaceGroupEndomorphisms ForAllCuspidalDiscData CuspidalLayerLemma CuspidalConnectingLemma CuspidalOrbitLemma MembersOfGenusPredPrime ForAllCuspidalCurves FreeLayersOverBase
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s a : F}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s)
include vc dk
theorem norm_eq_one_of_valuation_algebraMap_eq_one {c : Qb p} (h : W.valuation (algebraMap _ F c) = 1) : ‖c‖ = 1 := (vc c ▸ dk.1.1 _ ((W.W.valuation_le_one_iff _).1 h.le)).eq_of_not_lt fun o => (valuation_lt_one_of_point_of_abv_lt_one dk.1 (vc c ▸ o)).ne h
theorem exists_eq_smul_principalUnit (m : a ∈ L) (h : W.valuation a = 1) : ∃ κ : Qb p, ‖κ‖ = 1 ∧ ∃ g ∈ L, W.valuation (g - 1) < 1 ∧ a = κ • g := by
  obtain ⟨b, i, j⟩ := (dk.2.2.2.2.1 a m).2 ((W.W.valuation_le_one_iff _).1 h.le)
  obtain ⟨κ, b, i', rfl⟩ := exists_eq_algebraMap_add_mul_of_mem ⟨dk, vc⟩ b i
  have k : W.valuation (a - algebraMap _ _ κ) < 1 := by simpa [sub_add_eq_sub_sub] using W.valuation.map_add_lt (valuation_lt_one_of_point_of_abv_lt_one dk.1 j) (valuation_mul_lt_one_of_mem₃ ⟨dk, vc⟩ i')
  have u := (W.valuation.map_eq_of_sub_lt (W.valuation.map_sub_swap _ _ ▸ h ▸ k)).trans h
  have κ0 : algebraMap _ F κ ≠ 0 := fun o => by simp [o] at u
  exact ⟨κ, norm_eq_one_of_valuation_algebraMap_eq_one vc dk u, _, div_mem m (L.algebraMap_mem κ), by rwa [div_sub_one κ0, map_div₀, u, div_one], by rw [Algebra.smul_def, mul_div_cancel₀ _ κ0]⟩
include na
theorem exists_eq_add_sq_mul_of_deriv_order_one (sm : IsSmoothWithCoordinate v D L s) (vs : v s = 1) (m : a ∈ L) (m' : a ∈ W.W) (h : W.valuation (D a / (s ^ 1 * D s)) = 1) : ∃ b c : Qb p, ‖b‖ ≤ 1 ∧ ‖c‖ = 1 ∧ ∃ z ∈ L, W.valuation z < 1 ∧ a = algebraMap _ _ b + s ^ 2 * (algebraMap _ _ c + z) := by
  have A := And.intro dk vc
  have s0 : s ≠ 0 := fun o => by simp [o] at vs
  have d0 := sm.2.2.2.1
  obtain ⟨g, i, j⟩ := (dk.2.2.2.2.1 a m).2 m'
  have j' : v (D (a - g) / D s) < 1 := by rw [map_div₀, div_lt_one (v.pos d0)]; exact (sm.2.2.2.2 _ (sub_mem m (dk.mL i))).2.trans_lt (mul_lt_of_lt_one_left (v.pos d0) j)
  obtain ⟨b, g, i₁, rfl⟩ := exists_eq_algebraMap_add_mul_of_mem A g i
  obtain ⟨b₁, g, i₂, rfl⟩ := exists_eq_algebraMap_add_mul_of_mem A g i₁
  obtain ⟨c, g, i₃, rfl⟩ := exists_eq_algebraMap_add_mul_of_mem A g i₂
  obtain ⟨g', i₄, e⟩ := dk.dA i₃
  have t := add_mem (mul_mem (ofNat_mem W.A 3) i₃) (mul_mem dk.sA i₄)
  generalize hu : D a / (s ^ 1 * D s) = u at h
  rw [show D _ / D s = s * (u - 2 * algebraMap _ _ c - s * (3 * g + s * g')) - algebraMap _ _ b₁ by simp only [← hu, map_sub, map_add, D.leibniz, D.map_algebraMap, ← e, smul_eq_mul]; field_simp; ring] at j'
  have le : ∀ {c : Qb p} {g}, g ∈ W.A → algebraMap _ F c + s * g ∈ W.A → W.valuation (algebraMap _ F c) ≤ 1 := fun i j => (W.W.valuation_le_one_iff _).2 (dk.2.2.2.1 _ ((add_mem_cancel_right (mul_mem dk.sA i)).1 j))
  have c2 : W.valuation (2 * algebraMap _ F c) ≤ W.valuation (algebraMap _ F c) := (map_mul _ _ _).trans_le (mul_le_of_le_one_left' ((W.W.valuation_le_one_iff _).2 (ofNat_mem _ 2)))
  have b1 : v (algebraMap _ F b₁) < 1 := vc b₁ ▸ norm_lt_one_of_valuation_const_lt_one dk.1 (by
    simpa using W.valuation.map_sub_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le dk.2.1.2.1 (W.valuation.map_sub_le (W.valuation.map_sub_le h.le (c2.trans (le i₃ i₂))) (valuation_mul_lt_one_of_mem₃ A t).le))) (valuation_lt_one_of_point_of_abv_lt_one dk.1 j'))
  have := et_alt na j' b1
  rw [sub_add_cancel, map_mul, vs, one_mul] at this
  refine ⟨b, c, vc b ▸ dk.1.1 _ ((W.W.valuation_le_one_iff _).1 (le i₁ i)), norm_eq_one_of_valuation_algebraMap_eq_one vc dk ((le i₃ i₂).eq_of_not_lt fun o => h.not_lt ?_), _, add_mem (div_mem (add_mem (sub_mem m (dk.mL i)) (mul_mem sm.1.1 (L.algebraMap_mem b₁))) (pow_mem sm.1.1 2)) (mul_mem sm.1.1 (dk.mL i₃)),
    W.valuation.map_add_lt (valuation_lt_one_of_point_of_abv_lt_one dk.1 (by rw [map_div₀, map_pow, vs, one_pow, div_one]; exact et_alt na j (abv_mul_lt_one_of_le_one_of_lt_one vs.le b1))) (valuation_mul_lt_one_of_mem₃ A i₃), by field_simp; ring⟩
  simpa using W.valuation.map_add_lt (W.valuation.map_add_lt (valuation_lt_one_of_point_of_abv_lt_one dk.1 this) (valuation_mul_lt_one_of_mem₃ A t)) (c2.trans_lt o)
end
theorem metabelianQuotients_of_ramifiedLayersLemma (fr : TowerFrameLemma) (zk : B.InertialCentralizerLemma) (c1 : C1) (ri : PassageToBoundary) (dm : RootsOnDisc) (gr : RamifiedLayersLemma) (d0 : D0) (tm : TM) (ot : TwoTowersLemma) (e2 : E2) (mx : NonvanishingLeadingTermConstant) : TwoTowerLeadingTermExists := by
  intro p hp Y T v D x fl na vc xL dx ζ a b t hζ sf fu gd or rt ke N W s H e θ θL md nu xN sN pt lr un we hθ tH ld
  have vi : ∀ d ∈ (⊤ : OpenSubgroup Y.Q).toSubgroup, ∀ a, v (T.af d a) = v a := fun d _ => (fr p ⟨Y.Q, Y.g, a, b, Y.odd, Y.pro, sf⟩ T v D x fu na vc xL dx ⟨gd, or⟩).1 d
  obtain ⟨W, rfl, dk, ur, r1, inv⟩ := d0 p Y T v D x fl na vc xL dx ζ a b t hζ sf fu gd or rt ke W s pt lr un
  obtain ⟨sm, ds, vs⟩ := Sm_disc_coordinate Y.odd na vc gd.1 dk
  rw [dx, v.map_one] at ds
  have s0 : s ≠ 0 := fun o => by simp [o] at vs
  have D0 := sm.2.2.2.1
  have DL := (sm.2.2.2.2 s sm.1.1).1
  obtain ⟨⟨U, K, τ, Nn, a₀, cl⟩, m, tb, kt, ⟨-, e₀, m', mL', ld', mW, dq, tw⟩, V, tv⟩ := ot p Y T v D x fl na vc xL dx ζ a b t hζ sf fu gd or rt ke W s dk ur we
  obtain ⟨rfl, rfl, mL, lτ, mu⟩ := id tb
  obtain ⟨κ, κ1, g, gL, gW, eg⟩ := exists_eq_smul_principalUnit vc dk (div_mem mL DL) mu
  rw [div_eq_iff D0] at eg
  have vm : v m = 1 := by rw [eg, map_mul, abv_smul_eq_norm_mul vc, κ1, (val_eq_one_and_mem_of_valuation_sub_one_lt pt gW).1, ds, mul_one, mul_one]
  obtain ⟨sj, κ, κ1, ro⟩ := dm p Y T v D ζ ⊤ s na vc hζ sm W dk vi τ m ds (fun V z d i o => bot_le (α := Subgroup Y.Q) (ur V z d i o)) lτ vm ⟨κ, g, gL, gW, by simp [eg, κ1]⟩
  obtain ⟨H', tH', gr⟩ := gr p Y a b t sf rt ⟨⊤, ⊥, τ, Nn, a₀, cl⟩ H rfl (fun o => (sj (ofAdd 1)).elim fun d i => one_ne_zero (α := ℤ_[p]) (i.symm.trans (DFunLike.congr_fun o d))) kt tH
  obtain ⟨ra, rb⟩ := ri p Y T v D ζ ⊤ s na vc hζ sm W dk vi
  obtain ⟨s', sm'⟩ := ((K.lu_holds₂ p Y T v D ζ ⊤ s na vc hζ sm).2.2.1 H' le_top).1
  have r2 := (rb H' le_top).1 (ke ▸ ker_retraction_transitive_of_range_le rt tH') s' sm' _ (lt_add_one _)
  obtain ⟨⟨ρ₁, a1, r3⟩, ⟨ρ₂, a2, r4⟩, ρ₃, a3, r5⟩ := And.intro ((rb H le_top).2 e θ 1 ld) (And.intro ((rb ⊤ le_top).2 τ m 1 lτ) ((rb ⊤ le_top).2 e₀ m' 1 ld'))
  obtain ⟨ρ, b0, b4⟩ := exists_between (max_lt one_pos (max_lt a1 (max_lt a2 a3)))
  obtain ⟨σ, b5, b6⟩ := exists_between b4
  simp only [max_lt_iff] at b0
  have r6 := (ra (D s)⁻¹).1 (σ / ρ) (by rw [map_inv₀, ds, inv_one]; exact (one_lt_div b0.1).2 b5)
  obtain ⟨l, l1, h, hL, hW, eh⟩ := exists_eq_smul_principalUnit vc dk (div_mem (div_mem θL DL) (pow_mem sm.1.1 (2 * Y.g - 2))) (by rw [map_div₀, map_pow]; exact (div_eq_one_iff_eq (pow_ne_zero _ ((map_ne_zero _).2 s0))).2 hθ)
  rw [div_eq_iff (pow_ne_zero _ s0), div_eq_iff D0] at eh
  obtain ⟨c₀, c₂, n0, n2, z, zL, zW, ez⟩ := exists_eq_add_sq_mul_of_deriv_order_one na vc dk sm vs (div_mem mL' mL) mW dq
  have N0 : 2 * Y.g - 2 ≠ 0 := by have := sf.1; omega
  obtain ⟨A, n, pn, eN⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0 p hp.1.ne_one
  rw [mul_comm (p ^ A)] at eN
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  have ev : ∀ (i : ℕ) {σ : ℝ}, σ < 1 → ∀ᶠ ρ in 𝓝[<] (1 : ℝ), σ < ρ ^ i := fun i σ o => eventually_nhdsWithin_of_eventually_nhds (((continuous_pow i).tendsto' 1 1 (one_pow i)).eventually_const_lt o)
  obtain ⟨k, k1, hR⟩ := ((eventually_ge_atTop 1).and (eventually_of_pow_mul_eq_one_nhdsLT_one (r1.and (r2.and (r3.and (r4.and (r5.and (r6.and (((ra _).2 (sub_mem hL (one_mem _)) hW).and (((ra z).2 zL zW).and ((ev (2 * Y.g - 2 + 3) b6).and
    ((ev (p ^ 3) (inv_lt_one_of_one_lt₀ p1)).and ((ev ((2 * Y.g - 2 + 1) * 8) (inv_lt_one_of_one_lt₀ p1)).and self_mem_nhdsWithin))))))))))) (mul_ne_zero N0 (Nat.sub_ne_zero_of_lt hp.1.one_lt)) hp.1.one_lt p1)).exists
  obtain ⟨f, ξ, f1, f2, f3⟩ := e2 p Y T v D x fl na vc xL dx ζ a b t hζ sf fu gd or rt ke W s dk ur _ m V tb tv (k + 1) (by omega)
  obtain ⟨μ, μ1, mx⟩ := mx p Y T v D x fl na vc xL dx ζ a b t hζ sf fu gd or rt ke W s dk ur _ m _ f ξ _ tb f1 f3
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (-μ / l) N0.bot_lt
  have nϖ : ‖ϖ‖ ^ (2 * Y.g - 2) = ‖μ‖ := by rw [← norm_pow, hϖ, norm_div, l1, norm_neg, div_one]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, ϖ1 : ‖ϖ‖ < 1⟩ := hR ‖ϖ‖ (norm_nonneg _) (by
    rw [mul_assoc, pow_mul, nϖ, μ1, f2, mul_comm (p - 1), ← Nat.totient_prime_pow_succ hp.1, norm_sub_rev, norm_one_sub_primitiveRoot_pow_totient (hζ _).1, ← vc, map_natCast, s0_nat vc, Padic.norm_p, inv_mul_cancel₀ (one_pos.trans p1).ne'])
  have ϖ0 : ϖ ≠ 0 := fun o => (r9.trans_eq (by simp [o])).not_gt (b0.1.trans b5)
  have ϖ2 := norm_pos_iff.2 ϖ0
  obtain ⟨⟨w, ck⟩, hc⟩ := c1 p Y T v D ζ ⊤ s na vc hζ sm W dk vi ϖ ϖ0 ϖ1
  obtain ⟨X, rfl⟩ : ∃ X, ϖ • X = s := ⟨_, smul_inv_smul₀ ϖ0 s⟩
  obtain ⟨sw, uq, W', dk', sz⟩ := hc w X _ ck rfl rfl
  have wc := fun c => (ck.2.1 c).1
  obtain ⟨⟨I, hI, cI, -⟩, -, ly, -⟩ := K.lu_holds₂ p Y T w _ ζ ⊤ X ck.1 wc hζ sw
  replace gr := gr I (fun y i => ke.ge (r1 ϖ w rfl ck (hI.le i))) cI (hI ▸ (r2 ϖ w rfl ck).1) (k + 1)
  obtain ⟨d, dI, hd⟩ := exists_mem_map_eq_ofAdd_one kt.2.1 sj cI gr.1
  obtain ⟨E, w', nc, hE⟩ := tw d hd trivial
  have DX : D X ≠ 0 := fun o => D0 (by simp [o])
  have XL := inv_mem (sm.2.2.2.2 X sw.1.1).1
  have wX := val_eq_one_of_Ck_of_smul_eq ϖ0 ck rfl
  have sc : ∀ {O : Subgroup Y.Q} {e : O →* _} {ξ ρ'}, ρ' < ρ → IsLeadApproximation T w D ζ e ξ ρ' → IsLeadApproximation T w ((D X)⁻¹ • D) ζ e ((D X)⁻¹ * ξ) (‖ϖ‖ * σ) := fun o i => lead_mono_radius (w_sc (lead_mono_radius i o.le) (inv_ne_zero DX)) (by
    have := r6 ϖ w rfl ck
    rw [D.map_smul, map_inv₀, abv_smul_eq_norm_mul wc, mul_inv, lt_div_iff₀ b0.1, mul_assoc, inv_mul_lt_iff₀ ϖ2, ← map_inv₀] at this
    exact this.le)
  have lt : ∀ i ≤ 2 * Y.g - 2 + 3, ‖ϖ‖ * σ < ‖ϖ‖ ^ (i + 1) := fun i o => pow_succ' ‖ϖ‖ i ▸ mul_lt_mul_of_pos_left (r9.trans_le (pow_le_pow_of_le_one ϖ2.le ϖ1.le o)) ϖ2
  choose q hq using fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have n1 : ‖q^[0] (κ * ϖ)‖ = ‖ϖ‖ := (norm_mul _ _).trans (by rw [κ1, one_mul])
  have n3 : ‖-μ * ϖ‖ = ‖ϖ‖ ^ (2 * Y.g - 2 + 1) := by rw [norm_mul, norm_neg, pow_succ, nϖ]
  have al : ∀ {c : Qb p}, 0 < ‖c‖ → algebraMap _ T.KK c ≠ 0 := fun o => (map_ne_zero _).2 (norm_pos_iff.1 o)
  have ⟨⟨_, _⟩, _, m0⟩ := And.intro (And.intro (al ϖ2) (al (κ1 ▸ one_pos))) (And.intro (al (l1 ▸ one_pos)) (v.pos_iff.1 (vm ▸ one_pos)))
  let O : OpenSubgroup Y.Q := ⟨_, B.isOpen_Lk kt.2.1 (k + 1)⟩
  obtain ⟨u, su⟩ := (ly (H ⊓ O) le_top).1
  refine ⟨H ⊓ O, inf_le_left, ⟨⊤, ⊥, τ, Nn, a₀, cl⟩, w, _, ζ, fun k => q^[k] (κ * ϖ), X, n, rfl, rfl, ck.1, wc, hζ, sw, pn, hI ▸ gr, ⟨by simp [DX], wX, n1 ▸ ϖ1, n1 ▸ r10.le, fun k => ⟨by beta_reduce; rw [Function.iterate_succ_apply', hq],
    (ro k).imp fun y o => ⟨o.1, n1 ▸ (congrArg (fun z => w (_ - z)) (mul_smul κ ϖ X)).trans_lt (o.2 _ w ϖ2 ϖ1 ck)⟩⟩, d, E, w', e₀, hI.le dI, hd, nc, hE, (κ * ϖ)⁻¹ • ((D X)⁻¹ * m), smul_mem _ (mul_mem XL mL), _, mul_mem XL mL', κ * ϖ * c₀, c₂ / κ ^ 2, _,
    (norm_mul _ _).trans_le (mul_le_one₀ (n1.trans_le ϖ1.le) (norm_nonneg _) n0), by simp [n2, κ1], n1 ▸ lt 3 (by omega), (smul_inv_smul₀ (norm_pos_iff.1 (n1 ▸ ϖ2)) ((D X)⁻¹ * m)).symm ▸ sc b0.2.2.1 (r4 ϖ w rfl ck), sc b0.2.2.2 (r5 ϖ w rfl ck), ?_⟩,
    ⟨W', ϖ, dk', fun V o => ur V ((sz V).1 o).1, ϖ0, tm p Y T v D x fl na vc xL dx ζ a b t hζ sf fu gd or rt ke N md nu xN n A k ϖ pn (by rw [← eN, nϖ, μ1, f2]), commuting_map_preserves_circle_and_disc zk md sN s0 vc dk (inv N md nu xN) ck rfl uq dk' sz⟩,
    e.comp (inclusion inf_le_left) * f.comp (inclusion inf_le_right), -μ * ϖ, h * X ^ (2 * Y.g - 2) - 1, A, n3 ▸ pow_le_one₀ ϖ2.le ϖ1.le, by rw [n3, ← pow_mul]; exact r11.le, ?_, ?_, eN.symm⟩
  · rw [n1, show _ - _ • X ^ 2 = (κ * ϖ ^ 3) • (X ^ 2 * z) by rw [(div_eq_iff m0).1 ez]; simp only [Function.iterate_zero, id, Algebra.smul_def, map_mul, map_pow, map_inv₀, map_div₀]; field_simp; ring,
      abv_smul_eq_norm_mul wc, norm_mul, κ1, one_mul, norm_pow, map_mul, map_pow, wX, one_pow, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos ϖ2 3) (r8 ϖ w rfl ck)
  · have := w_sc (mx ϖ w ϖ0 ϖ1 ck) (inv_ne_zero DX)
    rw [D.map_smul, abv_smul_eq_norm_mul wc, map_inv₀, ← mul_assoc ‖μ‖, mul_comm (w (D X))⁻¹, mul_inv_cancel_right₀ (w.pos DX).ne', ← nϖ, ← pow_succ] at this
    convert w_ad ck.1 wc hζ su (lead_comp_inclusion₂ ck.1 wc hζ inf_le_left su (lead_mono_radius (sc b0.2.1 (r3 ϖ w rfl ck)) (lt _ (by omega)).le)) (lead_comp_inclusion₂ (O := O) ck.1 wc hζ inf_le_right su this) using 1
    rw [eh, _root_.smul_pow, hϖ]
    simp only [D.map_smul]
    simp only [Algebra.smul_def, map_mul, map_neg, map_div₀]
    field_simp
    ring
  have := K.absoluteValue_sub_lt_of_lt₂ ck.1 (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 wX.le (n * p ^ A)) (r7 ϖ w rfl ck)) (abv_pow_sub_one_pow_prime_pow_sub_lt_one ck.1 Y.odd ((K.absoluteValue_prime_pos_le_half wc).2.trans_lt two_inv_lt_one) wX.le n A)
  rw [eN]
  convert this using 2
  ring
end ProPGrothendieck.CurveTowers.V
