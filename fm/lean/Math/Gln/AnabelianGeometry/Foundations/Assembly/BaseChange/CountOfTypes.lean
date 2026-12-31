import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SpectralExpansion
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RationalSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem countOfTypes_of_cuspidalTypes : BaseChangeHypotheses₂ → MapsToCuspFormsBothSides → SatakeTypeRealization → SupercuspidalPointCountForAll := by
  intro hKt sc cs l _ ka K _ _ _ C _ S j sq ok hl hs k A hA
  obtain ⟨wd, h0, -, -, pt, we, wl, -, -, -, ir, s0, s1, tw, k1, k2, mp⟩ := id hKt
  have := ok.2.2.1
  have hF := ok.2.2.2.1
  have h1 := trivialExtension_ok hF
  have av := fun n (_ : 1 ≤ n) z => frobenius_mem_rationalChartPoints ok (n := n) (z := z)
  rw [← ok.2.1] at hs
  have q' : sq ≠ 0 := fun e => by
    rw [e, zero_pow two_ne_zero] at hs
    exact Nat.card_pos.ne' (Nat.cast_eq_zero.1 hs.symm)
  obtain ⟨s₀, hs₀⟩ := exists_ringHom_eq_of_isIntegral j (x := sq) (IsIntegral.of_pow two_pos (by rw [hs]; exact isIntegral_natCast _))
  have q : s₀ ≠ 0 := fun e => q' (by rw [← hs₀, e, map_zero])
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) ok.2.2.2.2.1
  obtain ⟨gen, K0, om, ψ, pi, f0, f1, un, hK⟩ := exists_compatible_globalCharacterFrames j wd hF T
  obtain ⟨φ, v₀, hv₀, g1, g2, ⟨N₀, g3, g4, g5⟩, g6⟩ := hA
  obtain ⟨M, m₀, v, ω, hM, hv, hω, hc⟩ := cs ka K _ gen K0 om _ k f1 pi T un hK sq A hs
    ⟨φ, v₀, ⟨v₀, (hT _).2 hv₀, rfl⟩, g1, g2, ⟨N₀, g3, g4, fun V hV => g5 V fun e => hV ⟨V, (hT _).2 e, rfl⟩⟩, g6⟩
  have : Finite (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) := Nat.finite_of_card_ne_zero (card_residueField_place ok v ▸ pow_ne_zero _ ok.1.ne_zero)
  obtain ⟨ω₀, hω₀, eω⟩ := exists_mulChar_lift_ne_one j hω
  obtain ⟨D, hD, rfl, hDM, ty⟩ := (we ka K _ gen K0 om ψ k f0 pi T un hK v hv M (m₀ + k + 2) hM (by omega)).2 ω₀ hω₀
  choose Φ hΦ using (wl ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _)).2
  obtain ⟨hD', mp⟩ := mp ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _) _ j (WeightDataMap j D) rfl
  have hΦ' := fun r => (mp r [] _ 0 (hΦ r)).1
  have ty' := simpleType_weightDataMap j ty eω hω
  have hb : 0 < D.b := period_pos₂ h1 (by omega) hD
  obtain ⟨t, ht⟩ : ∃ t, t = fun A => trc (one ka K) (HeckeEigenspace (one ka K) (WeightDataMap j D) D.N sq A) (Rop (one ka K) D.N (j ∘ Φ 0)) := ⟨_, rfl⟩
  obtain ⟨t0, t1⟩ : t A ≠ 0 ∧ ∀ A', IsIntegral ℤ (t A') ∧ (t A' ≠ 0 → ∀ e, (∀ V ∉ D.T, A' V = A'.tw e V) → e = 1) := ht ▸ hc _ (by omega) _ _ hD' rfl hDM ty' (hΦ' 0)
  obtain ⟨n, A1, cu, -, cl, sp⟩ := trace_kr_eq_spectral_sum s1 tw hF (by omega) hD' hT hs (hΦ' 0) t ht
  have tr : ∀ {B B' B'' : Sat ka K (PadicAlgCl l)}, B.IsUnramifiedTwist₂ S B' → B'.IsUnramifiedTwist₂ S B'' → B.IsUnramifiedTwist₂ S B'' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b * a, fun V hV => by
    rw [hb V hV, Sat.tw, ha V hV, ← Sat.tw, satake_twist_twist₂]⟩
  let R : Setoid {i // t (A1 i) ≠ 0} := ⟨fun i i' => (A1 i).IsUnramifiedTwist₂ S (A1 i'), fun i => ⟨1, fun V _ => by simp [Sat.tw]⟩, fun {i i'} ⟨a, ha⟩ => ⟨a⁻¹, fun V hV => by
    have a0 : a ≠ 0 := fun z => by
      have : a ^ D.b = 1 := ((cl _ i.2).2 _ a ha).1
      rw [z, zero_pow hb.ne'] at this; exact zero_ne_one this
    rw [Sat.tw, ha V hV, ← Sat.tw, satake_twist_twist₂, inv_mul_cancel₀ a0]; simp [Sat.tw]⟩, tr⟩
  obtain ⟨i₀, hi₀⟩ := (cl A t0).1 1 (one_pow _)
  let r₀ : {i // t (A1 i) ≠ 0} := ⟨i₀, ((cl A t0).2 _ _ hi₀).2.1 ▸ t0⟩
  have : Nonempty (Quotient R) := ⟨⟦r₀⟧⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (Quotient R) = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let E₀ := Fintype.equivFinOfCardEq hN
  let E := (Equiv.swap 0 (E₀ ⟦r₀⟧)).trans E₀.symm
  choose τ hτ using fun B => exists_ringHom_eq_of_isIntegral j (t1 B).1
  refine ⟨D.b, N, fun i => A1 (E i).out, fun i => (Finset.univ.filter fun a => ⟦a⟧ = E i).card * τ (A1 (E i).out), hb, ?_, fun i => ⟨cu _, mul_ne_zero ?_ fun z => (E i).out.2 ?_⟩,
    fun i i' e => E.injective (Quotient.out_equiv_out.1 e), fun i c e => (t1 _).2 (E i).out.2 c fun V hV => e V (by rwa [← hT]), fun s up ⟨r, hr⟩ => ?_⟩
  · exact tr ⟨1, hi₀⟩ (Quotient.exact (s := R) (a := r₀) (by simp [E]))
  · exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨(E i).out, by simp⟩).ne'
  · rw [← hτ, z, map_zero]
  obtain ⟨h, rp, H⟩ := twisted_trace_eq_sum_period_rotation (Om := PadicAlgCl l) hKt (constantExtensionRationalSums_of_premises h0 pt k1 k2) ok av (by omega) hD hT hr fun X V Φ hX lg b =>
    ir ka K _ gen K0 om ψ k f0 pi D.T un hK X _ D r _ Φ hX hD rfl lg b (Or.inr ⟨_, _, ty⟩)
  refine ⟨_, rp_mul_geometric ok (rationalPointSum_finset_sum ok (fun d : ℕ => rp d) D.b) (one_mem (Subring.closure _)) (inv_ne_zero (pow_ne_zero (k * s) q)), fun n hn z hz i => ?_, fun n hn z hz ap => ?_⟩
  · simp only [Finset.sum_apply]
    congr 1
    rw [← sum_range_shift_of_periodic₂ (f := fun d => h d n z) (fun d => ((H n hn z hz).1 d).1) (-if up i then 1 else -1)]
    exact Finset.sum_congr rfl fun d _ => by rw [← ((H n hn z hz).1 _).2 i, neg_add_cancel_right]
  · obtain ⟨-, p, e, hp, cn⟩ := H n hn _ hz
    have lg := lg_signedLegs (X := one ka K) (D := D) hr hn (fun i => (hp i).2.1) fun i x hx e => (hp i).1 ((show p i = x from Subtype.ext e) ▸ hx)
    replace cn := cn (fun a b u => by_contra fun w => (hp a).2.2.2.2 b (ap a b w) u) _ (hΦ _) (sum_trace_eq_cuspFormSpan_trace ir sc s0 f0 un hK hD ty _ h1 (pb_one_self _) lg (hΦ _)).1
    have u := (sum_trace_eq_cuspFormSpan_trace ir sc s0 f1 un hK hD' ty' _ h1 (pb_one_self _) lg (hΦ' _)).2.trans (sp _ _ _ lg (hΦ' _))
    rw [← Finset.sum_filter_of_ne (p := fun i => t (A1 i) ≠ 0) fun _ _ => left_ne_zero_of_mul, Finset.sum_subtype (p := fun i => t (A1 i) ≠ 0) _ (by simp),
      ← Finset.sum_fiberwise (g := Quotient.mk R), ← E.sum_comp] at u
    simp only [Finset.sum_apply]
    rw [cn, map_mul, map_sum, Finset.sum_congr rfl fun (d : ℕ) _ => (mp _ (SignedLegs up p e) _ d (hΦ (n * r))).2.symm]
    refine (congrArg _ u).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr (g := fun _ => t (A1 (E i).out) * ((SignedLegs up p e).map (ev (k + 1) sq (A1 (E i).out))).prod) rfl fun a ha => by
      obtain ⟨c, hc⟩ := Quotient.exact (s := R) ((E i).out_eq.trans (Finset.mem_filter.1 ha).2.symm)
      rw [((cl _ (E i).out.2).2 _ c hc).2.1, ((cl _ (E i).out.2).2 _ c hc).2.2 _ _ lg], Finset.sum_const, prod_map_ev_eq_pow_mul_prod_psm _ _ fun i => (hp i).2.1]
    simp only [fun i => (hp i).2.2.2.1, map_mul, map_pow, map_inv₀, map_natCast, map_one, hτ, hs₀, nsmul_eq_mul, inv_pow]
    field_simp
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
