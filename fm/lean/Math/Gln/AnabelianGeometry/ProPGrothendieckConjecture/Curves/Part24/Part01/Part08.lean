import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Multiplicative Topology Subgroup
open ProPGrothendieck.CurveTowers.W hiding CuspidalCircleCondition CuspidalDiscCondition CuspidalLeadCondition CuspidalModelCondition CuspidalLeadingTermExists D0 ForAllCuspidalTowers ForAllSurfaceGroupEndomorphisms ForAllCuspidalDiscData CuspidalLayerLemma CuspidalConnectingLemma CuspidalOrbitLemma MembersOfGenusPredPrime ForAllCuspidalCurves FreeLayersOverBase PassageToBoundary ClustersLemma
open ProPGrothendieck.CurveTowers.V (exists_eq_smul_principalUnit)
open AbsoluteGrothendieck.L0 (Qb)
theorem metabelianQuotients_of_complete_lemmas (zk : B.InertialCentralizerLemma) (ft : FT) (c1 : GeneralDiscFirstLemma) (dm : GeneralDiscSecondLemma) (bg : CompleteNormSupportLemma) (gr : CompleteLayerLemma) (ot : TwoTowersOverClassLemma) (tm : TM) (e2 : E2) (mx : CircleAuxiliaryStatement₂) (ri : CompleteCurveBoundary) : OneCircleForRamifiedLayers := by
  intro p hp Y T v D s fl na vc sL dx ζ a b W hζ sf fu sm dk N md pn ti kd lf
  have N2 : 2 ≤ 2 * Y.g - 2 := by have := sf.1; omega
  generalize hn : 2 * Y.g - 2 = n at pn ti lf N2
  have N0 : n ≠ 0 := by omega
  have pt := dk.1
  have ur : B.IsUnbranchedOverDisc T ⊥ ⊤ W := fun U z d _ o => fu.2 ⟨U, fun c => z.1.2 _ (isAlgebraic_algebraMap c), z.1.1⟩ d fun y => (o y).symm
  have s0 : s ≠ 0 := fun o => sm.2.2.2.1 (by rw [o, map_zero])
  obtain ⟨⟨U, K, τ, Nn, a₀, cl⟩, m, θ, V, m', tb, ⟨-, θL, -, e₀, ld, tw⟩, hθ, tv, dq⟩ := ot p Y T v D s fl na vc sL dx ζ a b W hζ sf fu sm dk N n md kd lf
  obtain ⟨rfl, rfl, mL, lτ, mu⟩ := id tb
  rw [dx, div_one] at mu
  obtain ⟨κ₀, κ2, g, gL, gW, rfl⟩ := exists_eq_smul_principalUnit vc dk mL mu
  obtain ⟨-, κ, κ1, ro⟩ := dm p Y T v D ζ ⊤ s na vc hζ sm W dk τ _ (by rw [dx, v.map_one]) (fun V z d i o => bot_le (α := Subgroup Y.Q) (ur V z d i o)) lτ (by rw [abv_smul_eq_norm_mul vc, κ2, (val_eq_one_and_mem_of_valuation_sub_one_lt pt gW).1, mul_one]) ⟨κ₀, g, gL, gW, by simp [dx, κ2]⟩
  replace ri := ri p Y T v D s fl na vc sL dx ζ a b W hζ sf fu sm dk
  obtain ⟨⟨ρ₁, a1, r3⟩, ρ₂, a2, r4⟩ := And.intro ((ri θ θL).2 e₀ ld) ((ri _ mL).2 τ lτ)
  obtain ⟨l, l1, h, hL, hW, eh⟩ := exists_eq_smul_principalUnit vc dk (div_mem θL (pow_mem sL n)) (by rw [map_div₀, map_pow]; exact (div_eq_one_iff_eq (pow_ne_zero _ ((map_ne_zero _).2 s0))).2 hθ)
  rw [div_eq_iff (pow_ne_zero _ s0)] at eh
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  have ev : ∀ (i : ℕ) {σ : ℝ}, σ < 1 → ∀ᶠ ρ in 𝓝[<] (1 : ℝ), σ < ρ ^ i := fun i σ o => eventually_nhdsWithin_of_eventually_nhds (((continuous_pow i).tendsto' 1 1 (one_pow i)).eventually_const_lt o)
  obtain ⟨k, k1, hR⟩ := ((eventually_ge_atTop 1).and (eventually_of_pow_mul_eq_one_nhdsLT_one (r3.and (r4.and (((ri _ (sub_mem hL (one_mem _))).1 hW).and (((ri _ (sub_mem gL (one_mem _))).1 gW).and ((ev n a1).and ((ev (p ^ 3 * (n + 1)) (inv_lt_one_of_one_lt₀ p1)).and
    ((ev ((n + 1) * 8) (inv_lt_one_of_one_lt₀ p1)).and ((ev (n + 1) (norm_sub_one_pos_and_lt_one (show IsPrimitiveRoot (ζ 1) p by simpa using (hζ 1).1)).2).and self_mem_nhdsWithin)))))))) (mul_ne_zero N0 (Nat.sub_ne_zero_of_lt hp.1.one_lt)) hp.1.one_lt p1)).exists
  obtain ⟨f, ξ, f1, f2, f3⟩ := e2 p Y T v D s fl na vc sL dx ζ a b W hζ sf fu sm dk _ _ V m' tb tv dq (k + 1) (by omega)
  obtain ⟨μ, μ1, mx⟩ := mx p Y T v D s fl na vc sL dx ζ a b W hζ sf fu sm dk _ _ _ f ξ _ tb f1 f3
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (-μ / l) N0.bot_lt
  have nϖ : ‖ϖ‖ ^ n = ‖μ‖ := by rw [← norm_pow, hϖ, norm_div, l1, norm_neg, div_one]
  obtain ⟨r3, r4, r7, r8, r9, r10, r11, r12, ϖ1 : ‖ϖ‖ < 1⟩ := hR ‖ϖ‖ (norm_nonneg _) (by
    rw [mul_assoc, pow_mul, nϖ, μ1, f2, mul_comm (p - 1), ← Nat.totient_prime_pow_succ hp.1, norm_sub_rev, norm_one_sub_primitiveRoot_pow_totient (hζ _).1, ← vc, map_natCast, s0_nat vc, Padic.norm_p, inv_mul_cancel₀ (one_pos.trans p1).ne'])
  have ϖ0 : ϖ ≠ 0 := fun o => (r12.trans_eq (by simp [o])).not_ge (norm_nonneg _)
  have ϖ2 := norm_pos_iff.2 ϖ0
  replace tm := tm p Y T v D s fl na vc sL dx ζ a b W hζ sf fu sm dk N n md kd pn (by omega) ti k ϖ (by rw [nϖ, μ1, f2])
  obtain ⟨⟨w, ck⟩, hc⟩ := c1 p Y T v D ζ ⊤ s na vc hζ sm W dk ϖ ϖ0 ϖ1
  obtain ⟨X, rfl⟩ : ∃ X, ϖ • X = s := ⟨_, smul_inv_smul₀ ϖ0 s⟩
  obtain ⟨sw, uq, W', dk', sz⟩ := hc w X _ ck rfl rfl
  have wc := fun c => (ck.2.1 c).1
  obtain ⟨⟨I, hI, cI, -⟩, -, ly, -⟩ := K.lu_holds₂ p Y T w _ ζ ⊤ X ck.1 wc hζ sw
  have eX : (D X)⁻¹ = algebraMap _ _ ϖ := inv_eq_of_mul_eq_one_left (by rw [← Algebra.smul_def, ← D.map_smul, dx])
  have DX : D X ≠ 0 := fun o => ϖ0 (by simpa [o] using eX.symm)
  have d1 : ((D X)⁻¹ • D) X = 1 := by simp [DX]
  have wX := val_eq_one_of_Ck_of_smul_eq ϖ0 ck rfl
  have sc : ∀ {O : Subgroup Y.Q} {e : O →* _} {ξ ρ}, IsLeadApproximation T w D ζ e ξ ρ → IsLeadApproximation T w ((D X)⁻¹ • D) ζ e (ϖ • ξ) (‖ϖ‖ * ρ) := fun i => by
    rw [Algebra.smul_def, ← wc, ← eX]; exact w_sc i (inv_ne_zero DX)
  generalize (D X)⁻¹ • D = D' at sw dk' ly d1 sc
  have w0 : w ((l * ϖ ^ (n + 1)) • X ^ n) = ‖ϖ‖ ^ (n + 1) := by simp [abv_smul_eq_norm_mul wc, l1, wX]
  have l0 : IsLeadApproximation T w D' ζ e₀ ((l * ϖ ^ (n + 1)) • X ^ n) (‖ϖ‖ ^ (n + 1)) := ⟨ld.1, (sc (r3 ϖ w rfl ck)).2.mono fun j o y i => by
    rw [← sub_add_sub_cancel _ (ϖ • θ), show ϖ • θ - _ = (l * ϖ ^ (n + 1)) • X ^ n * (h - 1) by simp only [eh, Algebra.smul_def, map_mul, map_pow]; ring]
    exact et_alt ck.1 ((o y i).trans (pow_succ' ‖ϖ‖ n ▸ mul_lt_mul_of_pos_left r9 ϖ2)) (by rw [map_mul, w0]; exact mul_lt_of_lt_one_right (pow_pos ϖ2 _) (r7 ϖ w rfl ck))⟩
  have lt : ‖ϖ‖ ^ (n + 1) < ‖ϖ‖ := pow_lt_self_of_lt_one₀ ϖ2 ϖ1 (by omega)
  have l1' : IsLeadApproximation T w D' ζ τ (ϖ • κ₀ • g) ‖ϖ‖ := lead_mono_radius (sc (r4 ϖ w rfl ck)) (mul_le_of_le_one_right ϖ2.le a2.le)
  have w1 : w (ϖ • κ₀ • g) = ‖ϖ‖ := by rw [abv_smul_eq_norm_mul wc, abv_smul_eq_norm_mul wc, κ2, g2_one ck.1 (r8 ϖ w rfl ck) w.map_one, mul_one, mul_one]
  obtain ⟨⟨d, dI, hd⟩, y, yI, y1, y2⟩ := x_in ft ck.1 wc hζ sw d1 l1' w1 l0 w0 lt r12 hI cI
  obtain ⟨E, w', nc, hE⟩ := tw d hd trivial
  let t : Y.Q →* Multiplicative ℤ_[p] := .mk' (fun y => τ ⟨y, trivial⟩) fun y z => map_mul τ ⟨y, trivial⟩ ⟨z, trivial⟩
  have Bg := bg p Y a b ⟨⊤, ⊥, τ, Nn, a₀, cl⟩ I t sf rfl (fun _ => rfl) d E w' dI hd nc ⟨y, yI, y1, by rwa [← hE]⟩
  refine ⟨I, _, Bg, fun H rd => ?_⟩
  choose q hq using fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have n1 : ‖q^[0] (κ * ϖ)‖ = ‖ϖ‖ := (norm_mul _ _).trans (by rw [κ1, one_mul])
  have n3 : ‖-μ * ϖ‖ = ‖ϖ‖ ^ (n + 1) := by rw [norm_mul, norm_neg, pow_succ, nϖ]
  have κ0 := norm_pos_iff.1 (κ1 ▸ one_pos)
  let O : OpenSubgroup Y.Q := ⟨_, B.isOpen_Lk lτ.1 (k + 1)⟩
  obtain ⟨s', su⟩ := (ly (H ⊓ O) le_top).1
  have G := gr p Y a b ⟨⊤, ⊥, τ, Nn, a₀, cl⟩ I t sf rfl (fun _ => rfl) cI Bg (H ⊓ O) fun i y => (rd (i + (k + 1)) y).imp fun _ o =>
      have := Ideal.mem_span_singleton.1 o.2.2; ⟨o.1, ⟨o.2.1, (B.mem_Lk_iff _ _ _).2 ⟨trivial, (pow_dvd_pow _ (Nat.le_add_left _ _)).trans this⟩⟩, Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans this)⟩
  rw [hI] at G
  refine ⟨H ⊓ O, inf_le_left, ⟨⊤, ⊥, τ, Nn, a₀, cl⟩, w, D', ζ, fun k => q^[k] (κ * ϖ), X, n, rfl, rfl, ck.1, wc, hζ, sw, pn, G,
    ⟨d1, wX, n1 ▸ ϖ1, n1 ▸ r10.le, fun k => ⟨by beta_reduce; rw [Function.iterate_succ_apply', hq], (ro k).imp fun y o => ⟨o.1, n1 ▸ (congrArg (fun z => w (_ - z)) (mul_smul κ ϖ X)).trans_lt (o.2 _ w ϖ2 ϖ1 ck)⟩⟩,
      d, E, w', e₀, l / κ ^ (n + 1), hI.le dI, hd, nc, hE, by simp [l1, κ1], ?_⟩,
    ⟨W', ϖ, dk', fun V o => ur V ((sz V).1 o).1, ϖ0, tm, commuting_map_preserves_circle_and_disc zk md kd.2.1 s0 vc dk (fun σ o => (kd.2.2 (.ofRingEquiv (f := σ) fun y => (_root_.mem_fixingSubgroup_iff _).1 o.2 y (.inl (.inl y.2)))).1) ck rfl uq dk' sz⟩,
    e₀.comp (inclusion le_top) * f.comp (inclusion inf_le_right), -μ * ϖ, X ^ n - 1, 0, n3 ▸ pow_le_one₀ ϖ2.le ϖ1.le, by rw [n3, ← pow_mul]; exact r11.le, ?_, by simp, by simp [hn]⟩
  · beta_reduce
    rwa [n1, Function.iterate_zero, id, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ κ0)]
  have := sc (mx ϖ w ϖ0 ϖ1 ck)
  rw [← nϖ, ← pow_succ'] at this
  convert w_ad ck.1 wc hζ su (lead_comp_inclusion₂ ck.1 wc hζ le_top su l0) (lead_comp_inclusion₂ (O := O) ck.1 wc hζ inf_le_right su this) using 1
  rw [pow_succ, hϖ, ← mul_assoc, mul_div_cancel₀ _ (norm_pos_iff.1 (l1 ▸ one_pos))]
  simp only [Algebra.smul_def, map_mul, map_neg]
  ring
end ProPGrothendieck.CurveTowers.X
