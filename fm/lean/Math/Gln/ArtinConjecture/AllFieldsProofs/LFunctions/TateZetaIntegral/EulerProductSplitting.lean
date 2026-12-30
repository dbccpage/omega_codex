import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.LocalGammaFactor
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.IdeleCharacterData
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Euler
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K]

theorem local_out {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {V : Subgroup (w.adicCompletion K)ˣ}
    (hV : ∀ u, u ∈ V ↔ Valued.v (u : w.adicCompletion K) = 1) {c : (w.adicCompletion K)ˣ →* ℂˣ} (hc : ∀ u ∈ V, c u = 1)
    {ϖ : (w.adicCompletion K)ˣ} (hϖ : lv w ϖ = -1) {s : ℂ} (ht : ‖(c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s)‖ < 1)
    {ψ : (w.adicCompletion K)ˣ → ℂ} (hψ : ∀ x, ψ x = if lv w x ≤ 0 then (c x : ℂ) * localAbsCpow w s x else 0) :
    HasSum (fun q : (w.adicCompletion K)ˣ ⧸ V => ψ q.out) (1 - (c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s))⁻¹ ∧
    HasSum (fun q : (w.adicCompletion K)ˣ ⧸ V => ‖ψ q.out‖) (1 - ‖(c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s)‖)⁻¹ := by
  have hlv : ∀ i : ℕ, lv w (ϖ ^ i) = -i := fun i => logValuation_eq_of_valued_eq (by
    rw [Units.val_pow_eq_pow_val, map_pow, v_eq, hϖ, ← WithZero.coe_pow, ← ofAdd_nsmul]; simp)
  have hψn : ∀ (n : ℕ) (x : (w.adicCompletion K)ˣ), lv w x = -n → ψ x = ((c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s)) ^ n := by
    intro n x hx
    have hu : (ϖ ^ n)⁻¹ * x ∈ V := by
      have h0 : lv w ((ϖ ^ n)⁻¹ * x) = 0 := by
        have e := logValuation_mul₂ (ϖ ^ n) ((ϖ ^ n)⁻¹ * x)
        rw [mul_inv_cancel_left, hx, hlv] at e
        omega
      exact (hV _).2 (valuation_eq_one_iff_lv_eq_zero.2 h0)
    have hcx : c x = c ϖ ^ n := by
      have := hc _ hu
      rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at this
      exact this.symm
    have hn : ∀ i : ℕ, localAbsCpow w s (ϖ ^ i) = ((nrm K w : ℂ) ^ (-s)) ^ i := fun i => by
      induction i with
      | zero => rw [pow_zero, pow_zero]; simp [localAbsCpow]
      | succ i ih =>
        rw [pow_succ, localAbsCpow_mul, ih, pow_succ]
        congr 1
        rw [localAbsCpow, show la w ϖ = (nrm K w : ℝ) ^ lv w ϖ from rfl, hϖ, zpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]
    have hl : localAbsCpow w s x = localAbsCpow w s (ϖ ^ n) := by
      rw [localAbsCpow, localAbsCpow, show la w x = la w (ϖ ^ n) from congrArg ((nrm K w : ℝ) ^ ·) (hx.trans (hlv n).symm)]
    rw [hψ, if_pos (by omega), hcx, hl, hn, Units.val_pow_eq_pow_val, mul_pow]
  let j : ℕ → (w.adicCompletion K)ˣ ⧸ V := fun n => QuotientGroup.mk (ϖ ^ n)
  have hout : ∀ q : (w.adicCompletion K)ˣ ⧸ V, ∀ x, QuotientGroup.mk x = q → lv w q.out = lv w x := fun q x hx => by
    have hu : x⁻¹ * q.out ∈ V := QuotientGroup.eq.1 (hx.trans (QuotientGroup.out_eq' q).symm)
    have e := logValuation_mul₂ x (x⁻¹ * q.out)
    rw [mul_inv_cancel_left, valuation_eq_one_iff_lv_eq_zero.1 ((hV _).1 hu)] at e
    omega
  have hj : Function.Injective j := fun a b h => by
    have e := (hout _ _ h).symm.trans (hout _ _ rfl)
    rw [hlv, hlv] at e
    omega
  have hz : ∀ q ∉ Set.range j, ψ q.out = 0 := fun q hq => by
    rw [hψ]
    refine if_neg fun hle => hq ⟨(-lv w q.out).toNat, ?_⟩
    refine (QuotientGroup.eq.2 ((hV _).2 (valuation_eq_one_iff_lv_eq_zero.2 ?_))).trans (QuotientGroup.out_eq' q)
    have e := logValuation_mul₂ (ϖ ^ (-lv w q.out).toNat) ((ϖ ^ (-lv w q.out).toNat)⁻¹ * q.out)
    rw [mul_inv_cancel_left, hlv] at e
    omega
  have hv : ∀ n, ψ (j n).out = ((c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s)) ^ n := fun n =>
    hψn n _ (by rw [hout (j n) (ϖ ^ n) rfl, hlv])
  constructor
  · refine (hj.hasSum_iff hz).1 ?_
    rw [show (fun q : (w.adicCompletion K)ˣ ⧸ V => ψ q.out) ∘ j = fun n => ((c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s)) ^ n from funext hv]
    exact hasSum_geometric_of_norm_lt_one ht
  · refine (hj.hasSum_iff fun q hq => by rw [hz q hq, norm_zero]).1 ?_
    rw [show (fun q : (w.adicCompletion K)ˣ ⧸ V => ‖ψ q.out‖) ∘ j = fun n => ‖(c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s)‖ ^ n from
      funext fun n => (congrArg norm (hv n)).trans (norm_pow _ _)]
    exact hasSum_geometric_of_lt_one (norm_nonneg _) ht

variable {V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ}

theorem euler_global (hVo : ∀ w, IsOpen (V w : Set (w.adicCompletion K)ˣ)) {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (hS : S.Finite)
    (hout : ∀ w, w ∉ S → ∀ u : (w.adicCompletion K)ˣ, Valued.v (u : w.adicCompletion K) = 1 → u ∈ V w)
    (ψ : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (w.adicCompletion K)ˣ → ℂ) (hinv : ∀ w x, ∀ u ∈ V w, ψ w (x * u) = ψ w x)
    (h1 : ∀ w, w ∉ S → ψ w 1 = 1) (val : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℂ) (nv : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℝ)
    (hval : ∀ w, HasSum (fun q : (w.adicCompletion K)ˣ ⧸ V w => ψ w q.out) (val w))
    (hnv : ∀ w, HasSum (fun q : (w.adicCompletion K)ˣ ⧸ V w => ‖ψ w q.out‖) (nv w)) (hm : Multipliable nv) :
    ∃ L, HasSum (fun q : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ IdelesWithComponentsIn V => ∏ᶠ w, ψ w (loc w q.out)) L ∧ HasProd val L := by
  have hC := fun w => countable_quot (hVo w)
  choose f hf using fun w => @exists_injective_nat _ (hC w)
  let e : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (w.adicCompletion K)ˣ ⧸ V w → ℤ := fun w q => (f w q : ℤ) - f w 1
  have he : ∀ w, Function.Injective (e w) := fun w a b h => hf w (by simp only [e] at h; omega)
  have he1 : ∀ w, e w 1 = 0 := fun w => sub_self _
  have hψm : ∀ w x, ψ w (QuotientGroup.mk x : (w.adicCompletion K)ˣ ⧸ V w).out = ψ w x := fun w x => by
    have hu : x⁻¹ * (QuotientGroup.mk x : (w.adicCompletion K)ˣ ⧸ V w).out ∈ V w :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    conv_lhs => rw [← mul_inv_cancel_left x (QuotientGroup.mk x : (w.adicCompletion K)ˣ ⧸ V w).out]
    exact hinv w x _ hu
  let g : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℤ → ℂ := fun w => Function.extend (e w) (fun q => ψ w q.out) 0
  have hg : ∀ w q, g w (e w q) = ψ w q.out := fun w q => (he w).extend_apply _ _ q
  have hg0 : ∀ w, ∀ n ∉ Set.range (e w), g w n = 0 := fun w n hn => Function.extend_apply' _ _ _ hn
  have hgs : ∀ w, HasSum (g w) (val w) := fun w => by
    refine ((he w).hasSum_iff (hg0 w)).1 ?_
    rw [show g w ∘ e w = fun q => ψ w q.out from funext (hg w)]
    exact hval w
  have hgn : ∀ w, HasSum (fun n => ‖g w n‖) (nv w) := fun w => by
    refine ((he w).hasSum_iff fun n hn => by rw [hg0 w n hn, norm_zero]).1 ?_
    rw [show (fun n => ‖g w n‖) ∘ e w = fun q => ‖ψ w q.out‖ from funext fun q => congrArg norm (hg w q)]
    exact hnv w
  have hone : ∀ w, w ∉ hS.toFinset → g w 0 = 1 := fun w hw => by
    rw [← he1 w, hg, show (1 : (w.adicCompletion K)ˣ ⧸ V w) = QuotientGroup.mk 1 from rfl, hψm,
      h1 w (mt hS.mem_toFinset.2 hw)]
  obtain ⟨L, hL, hP⟩ := ArtinSoluble.C.Zeta.HeckeSeries₂.euler g (fun w => (hgs w).summable) hS.toFinset hone
    (by rw [show (fun w => ∑' n, ‖g w n‖) = nv from funext fun w => (hgn w).tsum_eq]; exact hm)
  refine ⟨L, ?_, by rwa [show val = fun w => ∑' n, g w n from funext fun w => (hgs w).tsum_eq.symm]⟩
  let cl : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ → ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (w.adicCompletion K)ˣ ⧸ V w := fun y w => QuotientGroup.mk (loc w y)
  have hfin : ∀ y, (Function.support fun w => e w (cl y w)).Finite := fun y =>
    (hS.union (finite_nonunit y)).subset fun w hw => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hw (show e w (cl y w) = 0 from ?_)
      rw [show cl y w = 1 from (QuotientGroup.eq_one_iff _).2 (hout w h.1 _ h.2), he1]
  let Φ : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ IdelesWithComponentsIn V → (ArtinAllFieldsProofs.Z.FinitePlaceType K →₀ ℤ) := fun q => Finsupp.ofSupportFinite _ (hfin q.out)
  have hΦ : Function.Injective Φ := fun q r h => by
    have h' : ∀ w, cl q.out w = cl r.out w := fun w => he w (congrArg (fun D : ArtinAllFieldsProofs.Z.FinitePlaceType K →₀ ℤ => D w) h)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
    exact QuotientGroup.eq.2 (mem_idelesWithComponentsIn.2 fun w => by rw [map_mul, map_inv]; exact QuotientGroup.eq.1 (h' w))
  have hterm : ∀ q, ∏ᶠ w, g w (Φ q w) = ∏ᶠ w, ψ w (loc w q.out) := fun q => finprod_congr fun w =>
    (hg w (cl q.out w)).trans (hψm w _)
  rw [← show (fun D : ArtinAllFieldsProofs.Z.FinitePlaceType K →₀ ℤ => ∏ᶠ w, g w (D w)) ∘ Φ = _ from funext hterm]
  refine (hΦ.hasSum_iff fun D hD => ?_).2 hL
  by_contra hne
  refine hD ?_
  have hr : ∀ w, D w ∈ Set.range (e w) := fun w => by
    by_contra hw
    refine hne ?_
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := D.support ∪ hS.toFinset ∪ {w}) fun v hv => by
      by_contra hv'
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
        Set.mem_singleton_iff, not_or, not_not] at hv'
      exact hv (show g v (D v) = 1 by rw [hv'.1.1]; exact hone v hv'.1.2)]
    exact Finset.prod_eq_zero (Finset.mem_union_right _ (Finset.mem_singleton_self w)) (hg0 w _ hw)
  choose x hx using hr
  refine ⟨QuotientGroup.mk (∏ v ∈ D.support, localIdeleHom₂ v (x v).out), Finsupp.ext fun w => ?_⟩
  let y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := ∏ v ∈ D.support, localIdeleHom₂ v (x v).out
  have hu : y⁻¹ * (QuotientGroup.mk y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ IdelesWithComponentsIn V).out ∈ IdelesWithComponentsIn V :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have hcl : cl (QuotientGroup.mk y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ IdelesWithComponentsIn V).out w = cl y w := by
    refine (QuotientGroup.eq.2 ?_).symm
    rw [← map_inv, ← map_mul]
    exact mem_idelesWithComponentsIn.1 hu w
  refine (congrArg (e w) hcl).trans ?_
  by_cases hw : w ∈ D.support
  · rw [show cl y w = x w from (congrArg QuotientGroup.mk (by
      rw [map_prod, Finset.prod_eq_single w (fun b _ hb => localComponent_localIdele_of_ne hb.symm _) (fun h => absurd hw h), localComponent_localIdele_self])).trans
      (QuotientGroup.out_eq' _), hx]
  · rw [show cl y w = 1 from (congrArg QuotientGroup.mk (by
      rw [map_prod, Finset.prod_eq_one fun b hb => localComponent_localIdele_of_ne (fun h => hw (by rw [h]; exact hb)) _])).trans
      (QuotientGroup.mk_one _), he1, Finsupp.notMem_support_iff.1 hw]

theorem summable_nrm {σ : ℝ} (hσ : 1 < σ) : Summable fun w : ArtinAllFieldsProofs.Z.FinitePlaceType K => ((nrm K w : ℝ) ^ σ)⁻¹ :=
  (ArtinSoluble.C.Zeta.HeckeSeries₂.summable_ideal K hσ).comp_injective (i := fun w : ArtinAllFieldsProofs.Z.FinitePlaceType K => w.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h

theorem prod_split {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (hS : S.Finite) {τ : ℝ} (hτ : 1 < τ) (t : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℂ)
    (ht : ∀ w, w ∉ S → ‖t w‖ = ((nrm K w : ℝ) ^ τ)⁻¹) :
    (∀ nv : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℝ, (∀ w, w ∉ S → nv w = (1 - ‖t w‖)⁻¹) → Multipliable nv) ∧
    ∀ val : ArtinAllFieldsProofs.Z.FinitePlaceType K → ℂ, (∀ w, w ∉ S → val w = (1 - t w)⁻¹) →
      HasProd val ((∏ w ∈ hS.toFinset, val w) * ∏' w : {w // w ∉ S}, (1 - t w.1)⁻¹) := by
  have hsm := (summable_nrm (K := K) hτ).mul_left 2
  have hev : ∀ᶠ w : ArtinAllFieldsProofs.Z.FinitePlaceType K in cofinite, w ∉ S := hS.eventually_cofinite_notMem
  have hhalf : ∀ᶠ w : ArtinAllFieldsProofs.Z.FinitePlaceType K in cofinite, ((nrm K w : ℝ) ^ τ)⁻¹ ≤ 1 / 2 :=
    (summable_nrm (K := K) hτ).tendsto_cofinite_zero.eventually_le_const one_half_pos
  constructor
  · intro nv hnv
    have h : Summable fun w => nv w - 1 := by
      refine hsm.of_norm_bounded_eventually ?_
      filter_upwards [hev, hhalf] with w hw h2
      rw [hnv w hw]
      rw [← ht w hw] at h2 ⊢
      have h0 : 0 < 1 - ‖t w‖ := by linarith
      rw [show (1 - ‖t w‖)⁻¹ - 1 = ‖t w‖ / (1 - ‖t w‖) by field_simp; ring, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_le_iff₀ h0]
      nlinarith [norm_nonneg (t w)]
    have := Real.multipliable_one_add_of_summable h
    simpa using this
  · intro val hval
    have h : Summable fun w : {w // w ∉ S} => (1 - t w.1)⁻¹ - 1 := by
      refine (hsm.subtype _).of_norm_bounded_eventually ?_
      filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually hhalf] with w h2
      show _ ≤ 2 * _
      rw [← ht w.1 w.2] at h2 ⊢
      have h3 : 1 / 2 ≤ ‖1 - t w.1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (t w.1)
        rw [norm_one] at this
        linarith
      have hne : 1 - t w.1 ≠ 0 := fun e => by rw [e, norm_zero] at h3; linarith
      rw [show (1 - t w.1)⁻¹ - 1 = t w.1 / (1 - t w.1) by field_simp; ring, norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (t w.1)]
    have hm := Complex.multipliable_one_add_of_summable h
    simp only [add_sub_cancel] at hm
    have h2 : HasProd ((fun w => val w) ∘ ((↑) : {w : ArtinAllFieldsProofs.Z.FinitePlaceType K // w ∈ Sᶜ} → ArtinAllFieldsProofs.Z.FinitePlaceType K))
        (∏' w : {w // w ∉ S}, (1 - t w.1)⁻¹) := by
      rw [show (fun w => val w) ∘ ((↑) : {w : ArtinAllFieldsProofs.Z.FinitePlaceType K // w ∈ Sᶜ} → ArtinAllFieldsProofs.Z.FinitePlaceType K) = fun w : {w // w ∉ S} => (1 - t w.1)⁻¹ from
        funext fun w => hval w.1 w.2]
      exact hm.hasProd
    have h1 : HasProd ((fun w => val w) ∘ ((↑) : S → ArtinAllFieldsProofs.Z.FinitePlaceType K)) (∏ w ∈ hS.toFinset, val w) := by
      have := hS.toFinset.hasProd val
      rwa [Set.Finite.coe_toFinset] at this
    exact h1.mul_compl h2

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
