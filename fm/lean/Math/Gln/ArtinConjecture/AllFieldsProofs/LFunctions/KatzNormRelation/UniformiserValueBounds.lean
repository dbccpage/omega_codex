import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.PartialIdeles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.SmallGenerators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzNormEulerProduct

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem inv_apply_iota (ι : ℂ →+* ℂ_[p]) (x : ℂ) : ArtinAllFieldsProofs.Z.inv ι (ι x) = x :=
  ι.injective (Classical.epsilon_spec (p := fun z : ℂ => ι z = ι x) ⟨x, rfl⟩)

theorem mem_range_of_pow (ι : ℂ →+* ℂ_[p]) {z : ℂ_[p]} {n : ℕ} (hn : n ≠ 0) {c : ℂ} (h : z ^ n = ι c) :
    z ∈ Set.range ι := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero] at h
    exact ⟨0, by rw [map_zero, (pow_eq_zero_iff hn).1 h]⟩
  have x0 : ι x ≠ 0 := (map_ne_zero ι).2 fun e => c0 (by rw [← hx, e, zero_pow hn])
  have hζ := (Complex.isPrimitiveRoot_exp n hn).map_of_injective ι.injective
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := z / ι x) (by
    rw [div_pow, h, ← map_pow, hx, div_self ((map_ne_zero ι).2 c0)])
  exact ⟨Complex.exp (2 * Real.pi * Complex.I / n) ^ i * x, by rw [map_mul, map_pow, hi, div_mul_cancel₀ _ x0]⟩

theorem exists_pow_sub_one_valuation_le {w : FinitePlaceType K} {m : ℕ} (hm : m ≠ 0) : ∃ M : ℕ, M ≠ 0 ∧ ∀ a : 𝓞 K, a ∉ w.asIdeal →
    w.valuation K ((a : K) ^ M - 1) ≤ w.valuation K (m : K) := by
  have m0 : w.intValuation (m : 𝓞 K) ≠ 0 := w.intValuation_ne_zero _ (Nat.cast_ne_zero.2 hm)
  obtain ⟨e, he⟩ := exists_pow_lt₀ (a := (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ))) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num) (Units.mk0 _ m0)
  set J := w.asIdeal ^ e with hJ
  have : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J (pow_ne_zero _ w.ne_bot)
  refine ⟨Nat.card (𝓞 K ⧸ J)ˣ, Nat.card_pos.ne', fun a ha => ?_⟩
  have top : Ideal.span {a} ⊔ J = ⊤ := Ideal.sup_pow_eq_top (w.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_right fun e =>
    ha (e ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))))
  have hu : IsUnit (Ideal.Quotient.mk J a) := by
    obtain ⟨r, hr, s, hs, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 top)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk J c) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, ← e]
    simpa using hs
  have h1 : a ^ Nat.card (𝓞 K ⧸ J)ˣ - 1 ∈ J := by
    rw [← Ideal.Quotient.eq, map_pow, map_one, ← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  rw [show (a : K) ^ Nat.card (𝓞 K ⧸ J)ˣ - 1 = ((a ^ Nat.card (𝓞 K ⧸ J)ˣ - 1 : 𝓞 K) : K) by simp,
    ← map_natCast (algebraMap (𝓞 K) K) m, w.valuation_of_algebraMap, w.valuation_of_algebraMap]
  refine ((w.intValuation_le_pow_iff_mem _ e).2 h1).trans ?_
  refine le_of_eq_of_le ?_ he.le
  rw [← WithZero.exp_nsmul]; simp

theorem exists_uniform_exponent {S : Set (FinitePlaceType K)} (hS : S.Finite) {m : ℕ} (hm : m ≠ 0) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ w ∈ S, ∀ a : 𝓞 K, a ∉ w.asIdeal →
      w.valuation K ((a : K) ^ M - 1) ≤ w.valuation K (m : K) := by
  choose M M0 hM using fun w : FinitePlaceType K => exists_pow_sub_one_valuation_le (w := w) hm
  refine ⟨∏ w ∈ hS.toFinset, M w, Finset.prod_ne_zero_iff.2 fun w _ => M0 w, fun w hw a ha => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem M (hS.mem_toFinset.2 hw)
  rw [hr, pow_mul]
  refine (v_pow_sub_one (w.valuation K) ?_ r).trans (hM w a ha)
  refine (hM w a ha).trans ?_
  simpa using w.valuation_le_one (K := K) (m : 𝓞 K)

theorem exists_value_bound (ι : ℂ →+* ℂ_[p]) {S : Set (FinitePlaceType K)} (hfin : S.Finite)
    (hp : ∀ w : FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S)
    {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ} (hc : Cont χ) (ha : IsAlg ι χ k) :
    ∃ (D : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ v ∉ S, ∀ y : (FiniteAdeles₆ K)ˣ, IsUnif K v y →
      (χ (cls K S y) : ℂ_[p]) ∈ Set.range ι ∧
      ‖ArtinAllFieldsProofs.Z.inv ι (χ (cls K S y) : ℂ_[p])‖ ≤ C * (nrm K v : ℝ) ^ D := by
  obtain ⟨m, m0, key⟩ := exists_key ι hfin hp hc ha
  obtain ⟨M, M0, hM⟩ := exists_uniform_exponent hfin m0
  obtain ⟨h, C, h1, C1, gen⟩ := exists_gen K
  set d := Fintype.card (K →+* ℂ) with hd
  set t := ∑ σ, d * (k σ).natAbs with ht
  refine ⟨h * t, C ^ t, one_le_pow₀ C1, fun v hv y hy => ?_⟩
  obtain ⟨α, α0, hspan, hB⟩ := gen v
  have αK : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 α0
  have vα (w : FinitePlaceType K) (ne : w ≠ v) : α ∉ w.asIdeal := fun q => by
    have le : v.asIdeal ^ h ≤ w.asIdeal := by rw [← hspan, Ideal.span_singleton_le_iff_mem]; exact q
    exact ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le le))).symm
  have val_one (w : FinitePlaceType K) (ne : w ≠ v) : w.valuation K (α : K) = 1 :=
    (w.valuation_le_one α).eq_of_not_lt fun lt => vα w ne ((w.valuation_lt_one_iff_mem α).1 lt)
  have val_v : v.valuation K (α : K) = WithZero.exp (-(h : ℤ)) := by
    rw [show (α : K) = algebraMap (𝓞 K) K α from rfl, v.valuation_of_algebraMap, v.intValuation_if_neg α0]
    congr 2
    rw [hspan, Associates.mk_pow, Associates.count_pow (by simpa using v.ne_bot) v.associates_irreducible,
      Associates.count_self v.associates_irreducible, mul_one]
  let A := principalFiniteIdele₂ (Units.mk0 (α : K) αK)
  let z := A * (y ^ h)⁻¹
  have zw (w : FinitePlaceType K) (m : w ∈ S) : z.val w = algebraMap K (w.adicCompletion K) α := by
    have ne : w ≠ v := fun e => hv (e ▸ m)
    rw [mul_apply', inv_apply, pow_apply', hy.2 w ne, one_pow, inv_one, mul_one]; rfl
  have vz (w : FinitePlaceType K) (m : w ∉ S) : Valued.v (z.val w) = 1 := by
    rw [mul_apply', inv_apply, pow_apply', map_mul, map_inv₀, map_pow, isUnif_val hy]
    show Valued.v (algebraMap K (w.adicCompletion K) (α : K)) * _ = 1
    rw [ArtinSoluble.Z.K.Ad.v_alg]
    split_ifs with e
    · subst e
      rw [val_v]
      show WithZero.exp (-(h : ℤ)) * (WithZero.exp (-1 : ℤ) ^ h)⁻¹ = 1
      rw [← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero]; congr 1; simp
    · rw [val_one w e, one_pow, inv_one, one_mul]
  have kz := key (z ^ M) (fun w m => by
    rw [pow_apply', zw w m, ← map_pow, ← map_one (algebraMap K (w.adicCompletion K)), ← map_sub, ArtinSoluble.Z.K.Ad.v_alg]
    exact hM w m α (vα w fun e => hv (e ▸ m))) (fun w m => by rw [pow_apply', map_pow, vz w m, one_pow])
  have emb (σ : K →+* ℂ) : ArtinSoluble.Z.K.padicEmb ι σ (z ^ M).val = ι (σ α) ^ M := by
    obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces (k := K) ι σ
    obtain ⟨f, -, hf1, -, hf⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
    rw [hf, pow_apply', zw w (hp w ((ArtinSoluble.Z.K.exists_induces ι w).1 ⟨σ, hw⟩)), map_pow, hf1]
  have cz : cls K S (z ^ M) = (cls K S y ^ h)⁻¹ ^ M := by
    show (cls K S A * (cls K S y ^ h)⁻¹) ^ M = _
    rw [cls_principal_eq_one, one_mul]
  let c : ℂ := (∏ σ : K →+* ℂ, σ (α : K) ^ k σ) ^ M
  have hc' : ((χ (cls K S y) : ℂ_[p]) ^ (h * M))⁻¹ = ι c := by
    rw [cz, map_pow, map_inv, map_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      inv_pow, ← pow_mul] at kz
    rw [kz, map_pow, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [emb, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hpow : (χ (cls K S y) : ℂ_[p]) ^ (h * M) = ι c⁻¹ := by rw [map_inv₀, ← hc', inv_inv]
  have hM0 : h * M ≠ 0 := mul_ne_zero (by omega) M0
  obtain ⟨x, hx⟩ := mem_range_of_pow ι hM0 hpow
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [← hx, inv_apply_iota]
  rw [← hx, ← map_pow] at hpow
  have xe := congrArg (fun z : ℂ => ‖z‖) (ι.injective hpow)
  set B := C * (nrm K v : ℝ) ^ h with hBdef
  have N1 : (1 : ℝ) ≤ nrm K v := by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ N1)
  have d1 : 1 ≤ d := by rw [hd, Embeddings.card]; exact Module.finrank_pos
  have key2 : ∀ σ : K →+* ℂ, (‖σ (α : K)‖ ^ k σ)⁻¹ ≤ B ^ (d * (k σ).natAbs) := fun σ => by
    have inv := (inv_le_pow α α0 hB σ).trans (pow_le_pow_right₀ B1 (Nat.sub_le d 1))
    rw [pow_mul]
    rcases Int.natAbs_eq (k σ) with e | e
    · conv_lhs => rw [e, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) inv _
    · conv_lhs => rw [e, zpow_neg, inv_inv, zpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hB σ).trans (le_self_pow₀ B1 (by omega))) _
  have le : (∏ σ : K →+* ℂ, (‖σ (α : K)‖ ^ k σ)⁻¹) ≤ B ^ t := by
    rw [ht, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun σ _ => inv_nonneg.2 (zpow_nonneg (norm_nonneg _) _)) fun σ _ => key2 σ
  have fin : ‖x‖ ≤ B ^ t := by
    by_contra q
    have q := lt_of_not_ge q
    have x1 : 1 ≤ ‖x‖ := (one_le_pow₀ B1).trans q.le
    have : ‖x‖ ^ M ≤ ‖x‖ ^ (h * M) := pow_le_pow_right₀ x1 (Nat.le_mul_of_pos_left M h1)
    have lt : (B ^ t) ^ M < ‖x‖ ^ M := pow_lt_pow_left₀ q (by positivity) M0
    have e : ‖x‖ ^ (h * M) = (∏ σ : K →+* ℂ, (‖σ (α : K)‖ ^ k σ)⁻¹) ^ M := by
      rw [← norm_pow, xe, norm_inv, norm_pow, norm_prod, Finset.prod_inv_distrib, inv_pow]
      congr 2
      exact Finset.prod_congr rfl fun σ _ => norm_zpow _ _
    have := e ▸ this
    exact (lt.trans_le (this.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun σ _ => inv_nonneg.2 (zpow_nonneg (norm_nonneg _) _)) le M))).false
  refine fin.trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul]

end ArtinAllFieldsLemmas.KatzNormEulerProduct
