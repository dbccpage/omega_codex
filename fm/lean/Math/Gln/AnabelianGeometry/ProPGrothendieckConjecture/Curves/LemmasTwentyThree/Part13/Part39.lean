import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part41
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
open ProPGrothendieck.CurveTowers.U (valuation_lt_one_iff_eq_zero_or_inv_notMem₈ isPlace_comap_ringEquiv place_constant_unique mem_place_of_valuation_sub_lt_one valuation_comap_lt_one_iff₇)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
theorem metabelianQuotients_of_two_mul_eq_pow_add_one : CuspidalFrameLemma → B.InertialCentralizerLemma → FreeLayersLemma → K1 → D0 → LeadingTermsAtGenericPoint → C1 → PassageToBoundary → RootsOnDisc → CuspidalCircleLeadLemma → CuspidalLeadingTermExists fun p g => ∃ u, 2 * g = p ^ u + 1 := by
  classical
  intro bf zk gq k1 d0 li c1 _ dm ml p hp Y T v D x fl na vc xL dx ζ γ r S V hζ mk ⟨u, hu⟩ N md
  obtain ⟨iv, ⟨t, re, kt⟩, gd, -⟩ := bf p Y T v D x fl na vc xL dx ζ γ r S V hζ mk
  obtain ⟨W, s, dk, -, sz0, invW, ⟨τ, m, kτ, cτ, ldτ, vm, mo⟩, ri1, u₀, ri2⟩ := d0 p Y T v D x fl na vc xL dx ζ γ r S V hζ mk t re kt _ rfl
  obtain ⟨sm, ds, vs⟩ := Sm_disc_coordinate Y.odd na vc (gd ⊤ (Set.subset_univ _)).1 dk
  rw [dx, map_one] at ds
  have s0 : s ≠ 0 := fun o => by simp [o] at vs
  have cu := mk.2.2.2.2.2.1
  have iv' : ∀ d ∈ (⊤ : OpenSubgroup Y.Q).toSubgroup, ∀ a, v (T.af d a) = v a := fun d _ a => iv d a
  have kk := hom_eq_one_on_cusps_and_markPowerSubgroup kτ.2.1 cτ
  obtain ⟨N', n1, n2, n3⟩ := U.exists_md_ge_containing_finset md {x, s} fun a m => by
    obtain rfl | rfl := by simpa using m
    exacts [xL, dk.2.1.1]
  have xN : x ∈ N' := n3 _ (by simp)
  have sN : s ∈ N' := n3 _ (by simp)
  obtain ⟨sj, κ, κ1, rt⟩ := dm p Y T v D ζ ⊤ s na vc hζ sm W dk iv' τ m ds (fun V' z d _ st => by
    by_cases d1 : d = 1
    · exact d1 ▸ one_mem _
    obtain ⟨i, q, y, e⟩ := exists_eq_conj_cusp_of_stabilizes_place cu z.1 d1 st
    exact ⟨⟨d, trivial⟩, kk.1 i q y _ e, rfl⟩) ldτ vm mo
  refine ⟨N', n1, n2, fun e e0 => ?_⟩
  refine (li p Y T v D x fl na vc xL dx ζ γ r S V hζ mk t re kt _ W s rfl dk sz0 _ (Nat.not_dvd_ordCompl hp.out (mul_ne_zero e0 (Nat.sub_ne_zero_of_lt hp.out.one_lt)))).mono fun a ⟨ha, h⟩ => ?_
  obtain ⟨n, j, hn, cpe, cp1, n0⟩ := exists_coprime_mul_prime_pow_eq hp.out (u := u) (r := r) e0 ha
  have cpn : n.Coprime p := cpe.coprime_dvd_right (dvd_mul_right p e)
  obtain ⟨c₀, c01, ml⟩ := ml p
  obtain ⟨ξ, C, j', hξ, v0, v2, v1c, v1p⟩ := h n n0 c₀ c01
  obtain ⟨O, KO, hO⟩ := gq p Y γ r S t re a
  have hl : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) τ := ⟨le_top, kτ.2.1, kk.2 a⟩
  obtain ⟨V₁, tV, hk1⟩ := k1 p Y γ r S t re (markedSurfaceLayer S a (n * p ^ j) τ hl) rfl (cuspidalMarkPowerSubgroup_le_zero S a) cτ kτ sj
  have hZ : ((n * p ^ j : ℕ) : ℤ) = p ^ a * (2 * γ - 1) + (p ^ a - 1) * r := by
    have : (p : ℤ) ^ u = 2 * γ - 1 := by have := congrArg (Nat.cast : ℕ → ℤ) hu; push_cast at this; linarith
    rw [← hn]; push_cast [Nat.cast_sub (Nat.one_le_pow a p hp.out.pos)]; rw [pow_add, this]
  have ρ1 : 1 < v (ξ 1) := by
    by_contra o
    have p3 : 2 ≤ p - 1 := by have := hp.out.two_le; have := Y.odd; omega
    have h2 : 2 ≤ (p - 1) * n := by simpa using Nat.mul_le_mul p3 (Nat.pos_of_ne_zero n0)
    exact absurd (v1p ▸ pow_le_one₀ (v.nonneg _) (not_lt.1 o)) (not_le.2 (one_lt_pow₀ (Nat.one_lt_cast.2 hp.out.one_lt) (by omega)))
  have M0 : p ^ C * (n * p ^ j) ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (mul_ne_zero n0 (pow_ne_zero _ hp.out.ne_zero))
  have hi : ∀ i : Fin 3, (if i = 2 then -((p ^ (a + C) : ℕ) : ℤ) else ((p ^ C * (n * p ^ j) : ℕ) : ℤ) - ((p ^ (a + C) : ℕ) : ℤ)) = if i = 2 then -(p : ℤ) ^ (a + C) else (p : ℤ) ^ C * ((p : ℤ) ^ a * (2 * γ - 2) + ((p : ℤ) ^ a - 1) * r) := fun i => by
    split_ifs
    · push_cast; rfl
    · push_cast at hZ ⊢; rw [hZ]; ring
  have ev := ml p Y T v D ζ ⊤ s na vc hζ sm W dk iv' rfl (CuspidalMarkPowerSubgroup S a ⊔ t.range) O ξ (a + C) (p ^ C * (n * p ^ j)) (p ^ (a + C)) (v (ξ 1)) ds le_top KO (fun H hH KH => ⟨kt ▸ ker_retraction_transitive_of_range_le re.2.1 (le_sup_right.trans KH), (hO H hH).1 KH⟩)
    (fun i => ⟨(hξ i).1, by rw [hi]; exact (hξ i).2⟩) (v2.trans v0.symm) (by rw [v0, mul_one]) ρ1 v1c M0
  have nn : n * p ^ j + p ^ a + r = p ^ a * (2 * γ + r) := by
    have : ((n * p ^ j + p ^ a + r : ℕ) : ℤ) = ((p ^ a * (2 * γ + r) : ℕ) : ℤ) := by push_cast at hZ ⊢; linear_combination hZ
    exact_mod_cast this
  have kτ' : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a ⊔ t.range) τ := Kl_sup₂ hl kτ
  have B1 : 1 < v (ξ 1) ^ p ^ (a + C) := one_lt_pow₀ ρ1 (pow_ne_zero _ hp.out.ne_zero)
  have rim := eventually_of_pow_mul_eq_one_nhdsLT_one ((((ri1.and (ri2 V₁ (kt ▸ tV))).and (eventually_inertia_trivial_near_rim cu dk.2.1.1)).and self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (((continuous_pow (p ^ 2)).tendsto (1 : ℝ)).eventually (lt_mem_nhds (by rw [one_pow]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt) : ((p : ℝ))⁻¹ < 1 ^ p ^ 2))))) M0 hp.out.one_lt B1
  obtain ⟨i, ⟨ϖ, c, e1, e2, hw⟩, hR⟩ := (ev.and rim).exists
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r5⟩, r4⟩ := hR ‖ϖ‖ (norm_nonneg _) e1
  have ϖ0 : ϖ ≠ 0 := fun o => by simp [o, M0, hp.out.ne_zero] at e1
  obtain ⟨⟨w, ck⟩, hc⟩ := c1 p Y T v D ζ ⊤ s na vc hζ sm W dk iv' ϖ ϖ0 r5
  have hX : ϖ • (ϖ⁻¹ • s) = s := smul_inv_smul₀ ϖ0 s
  generalize ϖ⁻¹ • s = X at hX
  obtain ⟨smw, uq, W', dk', sz'⟩ := hc w X _ ck hX rfl
  obtain ⟨H, HO, ε, μ, ke, on, lde, lead⟩ := hw w X ck hX
  have wc : ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ := fun c => (ck.2.1 c).1
  obtain ⟨⟨I, hI, clI, -⟩, -⟩ := K.lu_holds₂ p Y T w _ ζ ⊤ X ck.1 wc hζ smw
  have on' : ∀ b, SubgroupPairCondition₂ (I : Set Y.Q) (H.toSubgroup ⊓ B.CharacterLevelSubgroup₂ τ b) ⊤ := fun b => hI ▸ on τ kτ' b
  obtain ⟨P, rfl, gr⟩ := (hO H HO).2 (markedSurfaceLayer S a (n * p ^ j) τ hl) I rfl rfl rfl nn (le_sup_left.trans ke.1) sj clI on'
  have DX : D X ≠ 0 := fun o => smw.2.2.2.1 (by simp [o])
  have wX := val_eq_one_of_Ck_of_smul_eq ϖ0 ck hX
  obtain ⟨d, dI, hd⟩ := exists_mem_map_eq_ofAdd_one kτ.2.1 sj clI on'
  have IV : I ≤ V₁.toSubgroup := fun y m => tV (kt.ge (r1 ϖ w rfl ck (hI.le m)))
  obtain ⟨ϱ, mc⟩ := exists_cuspidalCircleCondition (Nn := n * p ^ j) hl ϖ0 ck hX DX r5 r4.le κ1 rt hI IV d dI hd (hk1 u₀ d hd (IV dI)) (r2 ϖ w rfl ck)
  obtain ⟨x', cx, ex⟩ := exists_isCoprime_pow_eq_zpow hp.out.one_lt cpn n0 rfl e1 v1p
  have c1' : ‖c‖ = 1 := by
    rw [v0, one_mul] at e2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (a + C) hp.out.ne_zero)).1 (mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 ϖ0)) (e2.trans (one_mul _).symm))
  exact ⟨_, P, mellinBound_dp S _ a rfl, w, _, ζ, ϱ, X, n, ck.1, wc, hζ, smw, cpe, by simpa [markedSurfaceLayer, hI] using gr, mc,
    Mq_markedSurfaceLayer hl zk n2 sN s0 vc dk (invW N' n2 xN) ck hX uq dk' sz' (r3) ((cpn.pow_right _).mul_right cp1) (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (Nat.sub_ne_zero_of_lt hp.out.one_lt)) cx ex,
    Ml_of_leading_term_lt_one ck.1 Y.odd ((K.absoluteValue_prime_pos_le_half wc).2.trans_lt (by norm_num)) wX ke c1' lde lead⟩
end ProPGrothendieck.CurveTowers.W
