import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.ChangeOfVariable
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LocalTateIntegrals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K ArtinAllFieldsLemmas.SchwartzMeanExistence

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

def localAbsCpow (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (s : ℂ) (x : (w.adicCompletion K)ˣ) : ℂ := ((la w x : ℝ) : ℂ) ^ s

theorem localAbsCpow_mul (s : ℂ) (x y : (w.adicCompletion K)ˣ) : localAbsCpow w s (x * y) = localAbsCpow w s x * localAbsCpow w s y := by
  simp only [localAbsCpow, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (localAbs_pos x).le (localAbs_pos y).le]

theorem localAbsCpow_eq_one_of_unit (s : ℂ) {x : (w.adicCompletion K)ˣ} (h : Valued.v (x : w.adicCompletion K) = 1) : localAbsCpow w s x = 1 := by
  simp [localAbsCpow, localAbs_eq_one_of_unit h]

theorem norm_localAbsCpow (s : ℂ) (x : (w.adicCompletion K)ˣ) : ‖localAbsCpow w s x‖ = la w x ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (localAbs_pos x) s

theorem localAbsCpow_eq_cpow (s : ℂ) (x : (w.adicCompletion K)ˣ) : localAbsCpow w s x = (nrm K w : ℂ) ^ ((lv w x : ℂ) * s) := by
  rw [Complex.cpow_int_mul', localAbsCpow]
  · show (((nrm K w : ℝ) ^ lv w x : ℝ) : ℂ) ^ s = _
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
  all_goals
    rw [Complex.natCast_arg, mul_zero]
    first | exact neg_lt_zero.2 Real.pi_pos | exact Real.pi_pos.le

theorem shell_iff {x : w.adicCompletion K} {n : ℤ} :
    x ∈ shell w n ↔ ∃ h : x ≠ 0, lv w (Units.mk0 x h) = -n := by
  constructor
  · intro hx
    have h : x ≠ 0 := fun h => by
      simp only [shell, Set.mem_ofPred_eq, h, map_zero] at hx
      exact WithZero.coe_ne_zero hx.symm
    exact ⟨h, logValuation_eq_of_valued_eq hx⟩
  · rintro ⟨h, e⟩
    show Valued.v x = _
    rw [← Units.val_mk0 h, v_eq, e]

theorem isCompact_shell (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (n : ℤ) : IsCompact (shell w n) := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif w
  have h0 : IsCompact {y : w.adicCompletion K | ‖y‖ = 1} := (isCompact_O w).of_isClosed_subset
    (isClosed_eq continuous_norm continuous_const)
    fun y hy => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (v_le_one_iff.2 (le_of_eq hy))
  convert h0.image (continuous_const_mul ((ϖ ^ n : (w.adicCompletion K)ˣ) : w.adicCompletion K)) using 1
  have hn : Valued.v ((ϖ ^ n : (w.adicCompletion K)ˣ) : w.adicCompletion K) =
      ((Multiplicative.ofAdd (-n) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, v_eq, hϖ, ← WithZero.coe_zpow, ← ofAdd_zsmul]; simp
  have h1 : ∀ y : w.adicCompletion K, ‖y‖ = 1 ↔ Valued.v y = 1 := fun y => by
    refine ⟨fun h => le_antisymm (v_le_one_iff.2 h.le) (not_lt.1 fun k => (Valued.toNormedField.norm_lt_one_iff.2 k).ne h),
      fun h => le_antisymm (v_le_one_iff.1 h.le) (not_lt.1 fun k => (Valued.toNormedField.norm_lt_one_iff.1 k).ne h)⟩
  ext x
  constructor
  · intro hx
    refine ⟨((ϖ ^ n)⁻¹ : (w.adicCompletion K)ˣ) * x, (h1 _).2 ?_, Units.mul_inv_cancel_left _ _⟩
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hn, show Valued.v x = _ from hx, inv_mul_cancel₀ WithZero.coe_ne_zero]
  · rintro ⟨y, hy, rfl⟩
    show Valued.v _ = _
    rw [map_mul, hn, (h1 y).1 hy, mul_one]

variable {V : Subgroup (w.adicCompletion K)ˣ}

theorem lv_quotient_out (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) (x : (w.adicCompletion K)ˣ) :
    lv w (QuotientGroup.mk x : (w.adicCompletion K)ˣ ⧸ V).out = lv w x := by
  obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul V x
  rw [e, logValuation_mul₂, valuation_eq_one_iff_lv_eq_zero.1 (hV u hu), add_zero]

def ShellClasses (V : Subgroup (w.adicCompletion K)ˣ) (n : ℤ) : Set ((w.adicCompletion K)ˣ ⧸ V) := {q | lv w q.out = -n}

theorem finite_shellClasses (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (n : ℤ) : (ShellClasses V n).Finite := by
  have := QuotientGroup.discreteTopology hVo
  obtain ⟨t, ht⟩ := (isCompact_shell w n).elim_finite_subcover
    (fun q : (w.adicCompletion K)ˣ ⧸ V => Units.val '' (QuotientGroup.mk ⁻¹' {q}))
    (fun q => Units.isOpenEmbedding_val.isOpenMap _ ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk))
    fun y hy => Set.mem_iUnion.2 ⟨QuotientGroup.mk (Units.mk0 y (shell_iff.1 hy).1), _, rfl, rfl⟩
  refine t.finite_toSet.subset fun q hq => ?_
  have hs : (q.out : w.adicCompletion K) ∈ shell w n := shell_iff.2 ⟨q.out.ne_zero, by rw [Units.mk0_val]; exact hq⟩
  obtain ⟨q', hq', z, hz, e⟩ := Set.mem_iUnion₂.1 (ht hs)
  rw [Units.val_injective e, Set.mem_preimage, QuotientGroup.out_eq', Set.mem_singleton_iff] at hz
  exact hz ▸ hq'

theorem card_shellClasses_eq_card_shellClasses_zero (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) (n : ℤ) :
    Nat.card (ShellClasses V n) = Nat.card (ShellClasses V 0) := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif w
  have hz : ∀ m : ℤ, lv w (ϖ ^ m) = -m := fun m => logValuation_eq_of_valued_eq (by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, v_eq, hϖ, ← WithZero.coe_zpow, ← ofAdd_zsmul]; simp)
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft (QuotientGroup.mk (ϖ ^ (-n)) : (w.adicCompletion K)ˣ ⧸ V)) fun q => ?_)
  show lv w q.out = -n ↔ lv w ((QuotientGroup.mk (ϖ ^ (-n)) : (w.adicCompletion K)ˣ ⧸ V) * q).out = -0
  conv_rhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.mk_mul, lv_quotient_out hV, logValuation_mul₂, hz]
  omega

theorem summable_classes (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (g : (w.adicCompletion K)ˣ → ℂ) {B r N : ℝ} (hB : ∀ x, ‖g x‖ ≤ B * la w x ^ r) (hN : ∀ x, g x ≠ 0 → la w x ≤ N)
    {s : ℂ} (hs : 0 < r + s.re) :
    Summable fun q : (w.adicCompletion K)ˣ ⧸ V => g q.out * localAbsCpow w s q.out := by
  have hq : (1 : ℝ) < nrm K w := by exact_mod_cast one_lt_nrm w
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt N hq
  set x : ℝ := ((nrm K w : ℝ) ^ (r + s.re))⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 (Real.rpow_pos_of_pos (nrm_pos w) _)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq hs)
  let b : ℤ → ℝ := fun n => if -(m : ℤ) ≤ n then |B| * x ^ n else 0
  have hb : Summable b := by
    have hi : Function.Injective fun j : ℕ => (j : ℤ) - m := fun a c e => by simpa using e
    refine (hi.summable_iff fun n hn => if_neg fun h => hn ⟨(n + m).toNat, by simp only; omega⟩).1 ?_
    refine ((summable_geometric_of_lt_one hx0.le hx1).mul_left (|B| * x ^ (-(m : ℤ)))).congr fun j => ?_
    simp only [Function.comp_apply, b]
    rw [if_pos (by omega), sub_eq_add_neg, zpow_add₀ hx0.ne', zpow_natCast]
    ring
  refine Summable.of_norm_bounded (g := fun q : (w.adicCompletion K)ˣ ⧸ V => b (-lv w q.out)) ?_ fun q => ?_
  · rw [← (Equiv.sigmaFiberEquiv fun q : (w.adicCompletion K)ˣ ⧸ V => -lv w q.out).summable_iff,
      summable_sigma_of_nonneg fun y => by simp only [Function.comp_apply, b]; split_ifs <;> positivity]
    have hfin : ∀ n : ℤ, Finite {q : (w.adicCompletion K)ˣ ⧸ V // -lv w q.out = n} := fun n =>
      ((finite_shellClasses hVo hV n).subset fun q (hq : -lv w q.out = n) => (show lv w q.out = -n by omega)).to_subtype
    refine ⟨fun n => have := hfin n; .of_finite, (hb.mul_left (Nat.card (ShellClasses V 0) : ℝ)).congr fun n => ?_⟩
    rw [tsum_congr (g := fun _ => b n) fun q => by rw [Function.comp_apply]; exact congrArg b q.2, tsum_const, nsmul_eq_mul,
      ← card_shellClasses_eq_card_shellClasses_zero hV n]
    congr 2
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q => ⟨fun (h : lv w q.out = -n) => by omega, fun h => show lv w q.out = -n by omega⟩)
  · by_cases h : g q.out = 0
    · rw [h, zero_mul, norm_zero]; simp only [b]; split_ifs <;> positivity
    · have hle : lv w q.out ≤ m := by
        have h2 : (nrm K w : ℝ) ^ lv w q.out < (nrm K w : ℝ) ^ (m : ℤ) := by
          rw [zpow_natCast]; exact (hN _ h).trans_lt hm
        exact ((zpow_lt_zpow_iff_right₀ hq).1 h2).le
      simp only [b]
      rw [if_pos (by omega), norm_mul, norm_localAbsCpow, hx, zpow_neg, ← inv_zpow, inv_inv]
      refine (mul_le_mul_of_nonneg_right ((hB _).trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        (Real.rpow_nonneg (localAbs_pos _).le _))) (Real.rpow_nonneg (localAbs_pos _).le _)).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.rpow_add (localAbs_pos _)]
      congr 1
      show ((nrm K w : ℝ) ^ lv w q.out) ^ (r + s.re) = _
      rw [← Real.rpow_intCast, ← Real.rpow_mul (nrm_pos w).le, ← Real.rpow_intCast, ← Real.rpow_mul (nrm_pos w).le]
      congr 1; ring

def ind (V : Subgroup (w.adicCompletion K)ˣ) : w.adicCompletion K → ℂ :=
  (Units.val '' (V : Set (w.adicCompletion K)ˣ)).indicator 1

theorem ind_eq (V : Subgroup (w.adicCompletion K)ˣ) : ind V = ArtinAllFieldsProofs.Z.X.unitSubgroupIndicator V := rfl

theorem zeta_classes (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (φ C : w.adicCompletion K → ℂ) (hinv : ∀ x : (w.adicCompletion K)ˣ, ∀ u ∈ V,
      φ ((x * u : (w.adicCompletion K)ˣ) : w.adicCompletion K) * C ((x * u : (w.adicCompletion K)ˣ) : w.adicCompletion K) =
        φ (x : w.adicCompletion K) * C (x : w.adicCompletion K))
    (hU : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (ind V))
    (hmean : ∀ (F : Finset ((w.adicCompletion K)ˣ ⧸ V)) (a : ((w.adicCompletion K)ˣ ⧸ V) → ℂ),
      mean w (fun x => ∑ q ∈ F, a q * ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) =
        ∑ q ∈ F, a q * mean w (fun x => ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)))
    {s : ℂ} (hsum : Summable fun q : (w.adicCompletion K)ˣ ⧸ V => φ q.out * C q.out * localAbsCpow w s q.out) :
    zeta w φ C s = mean w (ind V) * ∑' q : (w.adicCompletion K)ˣ ⧸ V, φ q.out * C q.out * localAbsCpow w s q.out := by
  have hterm : ∀ n : ℤ, (nrm K w : ℂ) ^ (-(n : ℂ) * (s - 1)) * mean w ((shell w n).indicator fun x => φ x * C x) =
      mean w (ind V) * ∑ q ∈ (finite_shellClasses hVo hV n).toFinset, φ q.out * C q.out * localAbsCpow w s q.out := by
    intro n
    have he : ((shell w n).indicator fun x => φ x * C x) = fun x => ∑ q ∈ (finite_shellClasses hVo hV n).toFinset,
        φ q.out * C q.out * ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x) := by
      funext x
      rcases eq_or_ne x 0 with rfl | h
      · rw [Set.indicator_of_notMem (fun hh => (shell_iff.1 hh).1 rfl)]
        refine (Finset.sum_eq_zero fun q _ => ?_).symm
        rw [mul_zero, ind, Set.indicator_of_notMem (s := Units.val '' (V : Set (w.adicCompletion K)ˣ)) (fun ⟨u, _, e⟩ => u.ne_zero e), mul_zero]
      · obtain ⟨x, rfl⟩ : ∃ u : (w.adicCompletion K)ˣ, (u : w.adicCompletion K) = x := ⟨Units.mk0 x h, rfl⟩
        have hi : ∀ q : (w.adicCompletion K)ˣ ⧸ V, ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x) =
            if QuotientGroup.mk x = q then 1 else 0 := by
          intro q
          rw [← Units.val_mul, ind]
          have hi' : ((q.out⁻¹ * x : (w.adicCompletion K)ˣ) : w.adicCompletion K) ∈ Units.val '' (V : Set (w.adicCompletion K)ˣ) ↔ QuotientGroup.mk x = q := by
            rw [Units.val_injective.mem_set_image, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
          by_cases hh : QuotientGroup.mk x = q
          · rw [if_pos hh, Set.indicator_of_mem (hi'.2 hh)]; rfl
          · rw [if_neg hh, Set.indicator_of_notMem (fun k => hh (hi'.1 k))]
        simp only [hi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
        have hS : (QuotientGroup.mk x : (w.adicCompletion K)ˣ ⧸ V) ∈ ShellClasses V n ↔ (x : w.adicCompletion K) ∈ shell w n := by
          show lv w _ = -n ↔ _
          rw [lv_quotient_out hV, shell_iff]
          simp
        obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul V x
        by_cases hh : (x : w.adicCompletion K) ∈ shell w n
        · rw [if_pos (hS.2 hh), Set.indicator_of_mem hh, e, hinv x u hu]
        · rw [if_neg (fun k => hh (hS.1 k)), Set.indicator_of_notMem hh]
    rw [he, hmean, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hl : lv w q.out = -n := (finite_shellClasses hVo hV n).mem_toFinset.1 hq
    rw [mean_comp q.out hU]
    have h1 : (la w q.out : ℂ) = localAbsCpow w 1 q.out := (Complex.cpow_one _).symm
    rw [h1, localAbsCpow_eq_cpow, localAbsCpow_eq_cpow, hl, show ((nrm K w : ℂ) ^ (((-n : ℤ) : ℂ) * s)) =
      (nrm K w : ℂ) ^ (-(n : ℂ) * (s - 1)) * (nrm K w : ℂ) ^ (((-n : ℤ) : ℂ) * 1) by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by have := one_lt_nrm w; omega))]; push_cast; ring_nf]
    ring
  rw [zeta, tsum_congr hterm, tsum_mul_left, ← (Equiv.sigmaFiberEquiv fun q : (w.adicCompletion K)ˣ ⧸ V => -lv w q.out).tsum_eq]
  have hs' := (Equiv.sigmaFiberEquiv fun q : (w.adicCompletion K)ˣ ⧸ V => -lv w q.out).summable_iff.2 hsum
  refine congrArg _ (Eq.symm ((Summable.tsum_sigma hs').trans (tsum_congr fun n => ?_)))
  rw [← Finset.tsum_subtype (finite_shellClasses hVo hV n).toFinset fun q => φ q.out * C q.out * localAbsCpow w s q.out]
  refine Eq.trans ?_ ((Equiv.subtypeEquivRight (p := fun q : (w.adicCompletion K)ˣ ⧸ V => -lv w q.out = n) fun q => by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => show lv w q.out = -n by omega, fun (h : lv w q.out = -n) => by omega⟩).tsum_eq _)
  rfl

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
