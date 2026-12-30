import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.DevissageModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.PowerResidueSymbolLogarithm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.BasicTestFiniteness.DevissageTorus
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]


theorem open_pows (Q : ℕ) (hQ : 0 < Q) (v : Pl K) : ∃ γ : WithZero (Multiplicative ℤ), γ ≠ 0 ∧
    ∀ x : (v.adicCompletion K)ˣ, Valued.v (x.1 - 1) < γ → ∃ w, w ^ Q = x := by
  have ho := PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll.pow_open v hQ
  have hm : (((powMonoidHom Q).range : Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ) ∈
      nhds (1 : (v.adicCompletion K)ˣ) := ho.mem_nhds (one_mem _)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at hm
  obtain ⟨t, ht, hts⟩ := hm
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 ht
  refine ⟨_, MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ, fun x hx => ?_⟩
  have key : Valued.v.restrict (x.1 - (1 : (v.adicCompletion K)ˣ).1) < γ := by
    rw [← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono).lt_iff_lt]
    convert hx using 1
    simp only [Units.val_one]
    exact MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ _
  obtain ⟨w, hw⟩ := hts (hγ key)
  exact ⟨w, hw⟩

theorem contract {F : Type} [Field F] [Valued F (WithZero (Multiplicative ℤ))] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (pl : ℓ.Prime)
    {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1) (hℓv : Valued.v (ℓ : F) ≤ c) {y : F} (hy : Valued.v y ≤ c) :
    Valued.v ((y + 1) ^ ℓ - 1) ≤ c * Valued.v y := by
  rw [add_pow, Finset.sum_range_succ', pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    add_sub_cancel_right]
  refine Valuation.map_sum_le _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [one_pow, mul_one, map_mul, map_pow]
  by_cases hm' : m + 1 < ℓ
  · obtain ⟨k, hk⟩ := pl.dvd_choose_self (Nat.succ_ne_zero m) hm'
    rw [hk, Nat.cast_mul, map_mul]
    have h1 : Valued.v ((k : ℕ) : F) ≤ 1 := by
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ]
        exact (Valuation.map_add _ _ _).trans (max_le ih (by rw [map_one]))
    have h2 : Valued.v y ^ (m + 1) ≤ Valued.v y := by
      rw [pow_succ']
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le' (hy.trans hc))
    calc Valued.v y ^ (m + 1) * (Valued.v (ℓ : F) * Valued.v (k : F)) ≤ Valued.v y * (c * 1) := by
          gcongr
      _ = c * Valued.v y := by rw [mul_one, mul_comm]
  · have e : m + 1 = ℓ := by omega
    rw [e, Nat.choose_self, Nat.cast_one, map_one, mul_one]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hℓ
    rw [hj, pow_add, pow_two, mul_comm c]
    calc Valued.v y * Valued.v y * Valued.v y ^ j ≤ Valued.v y * c * 1 := by
          gcongr
          exact pow_le_one₀ zero_le' (hy.trans hc)
      _ = Valued.v y * c := mul_one _

theorem withZero_exists_pow_succ_lt {c γ : WithZero (Multiplicative ℤ)} (hc : c < 1) (hγ : γ ≠ 0) : ∃ j : ℕ, c ^ (j + 1) < γ := by
  by_cases c0 : c = 0
  · exact ⟨0, by rw [c0, zero_pow (Nat.succ_ne_zero 0)]; exact zero_lt_iff.2 hγ⟩
  obtain ⟨a, rfl⟩ : ∃ a, WithZero.exp a = c := ⟨_, WithZero.exp_log c0⟩
  obtain ⟨g, rfl⟩ : ∃ g, WithZero.exp g = γ := ⟨_, WithZero.exp_log hγ⟩
  have ha : a < 0 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hc
    exact hc
  refine ⟨(-g).toNat, ?_⟩
  rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp, nsmul_eq_mul]
  have : ((-g).toNat : ℤ) ≥ -g := Int.self_le_toNat _
  push_cast
  nlinarith

open ArtinAllFields.EF.Sh.Meta.Tm in
theorem tame_pows (Q : ℕ) (hQ : ∃ e, Q = p ^ (e + 1)) {v : Pl K} (hv : v ∉ wild p K) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v (x.1 - 1) < 1) : ∃ w, w ^ Q = x := by
  obtain ⟨e, rfl⟩ := hQ
  have hp : p.Prime := Fact.out
  obtain ⟨γ, hγ0, hγ⟩ := open_pows _ (pow_pos hp.pos (e + 1)) v
  have hℓp : (ringChar (kv v)).Prime := CharP.char_is_prime (kv v) _
  set ℓ := ringChar (kv v) with hℓdef
  have hℓv : Valued.v (ℓ : v.adicCompletion K) < 1 := by
    have : IsLocalRing.residue (v.adicCompletionIntegers K) (ℓ : v.adicCompletionIntegers K) = 0 := by
      rw [map_natCast]
      exact ringChar.Nat.cast_ringChar
    simpa using res_zero.1 this
  have hpv : Valued.v (p : v.adicCompletion K) = 1 := by
    have := Lc.valuation_tame (p := p) hv
    rw [← val_alg] at this
    simpa using this
  have hne : ℓ ≠ p := by
    intro h
    rw [h, hpv] at hℓv
    exact lt_irrefl _ hℓv
  set c := max (Valued.v (ℓ : v.adicCompletion K)) (Valued.v (x.1 - 1)) with hcdef
  have hc : c < 1 := max_lt hℓv hx
  have it : ∀ j : ℕ, Valued.v ((x ^ ℓ ^ j).1 - 1) ≤ c ^ (j + 1) := by
    intro j
    induction j with
    | zero => simpa [hcdef] using le_max_right (Valued.v (ℓ : v.adicCompletion K)) (Valued.v (x.1 - 1))
    | succ j ih =>
      have e1 : (x ^ ℓ ^ (j + 1)).1 - 1 = (((x ^ ℓ ^ j).1 - 1) + 1) ^ ℓ - 1 := by
        rw [sub_add_cancel, pow_succ, pow_mul, Units.val_pow_eq_pow_val]
      rw [e1]
      calc _ ≤ c * Valued.v ((x ^ ℓ ^ j).1 - 1) :=
            contract ℓ hℓp.two_le hℓp hc.le (le_max_left _ _) (ih.trans (pow_le_of_le_one zero_le' hc.le (Nat.succ_ne_zero j)))
        _ ≤ c * c ^ (j + 1) := by gcongr
        _ = c ^ (j + 1 + 1) := (pow_succ' c (j + 1)).symm
  obtain ⟨j, hj⟩ := withZero_exists_pow_succ_lt hc hγ0
  obtain ⟨w, hw⟩ := hγ (x ^ ℓ ^ j) ((it j).trans_lt hj)
  have hcop : Nat.Coprime (ℓ ^ j) (p ^ (e + 1)) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hℓp hp).2 hne)
  have hb := Nat.gcd_eq_gcd_ab (ℓ ^ j) (p ^ (e + 1))
  rw [hcop, Nat.cast_one] at hb
  refine ⟨w ^ Nat.gcdA (ℓ ^ j) (p ^ (e + 1)) * x ^ Nat.gcdB (ℓ ^ j) (p ^ (e + 1)), ?_⟩
  calc (w ^ Nat.gcdA (ℓ ^ j) (p ^ (e + 1)) * x ^ Nat.gcdB (ℓ ^ j) (p ^ (e + 1))) ^ (p ^ (e + 1))
      = (w ^ (p ^ (e + 1))) ^ Nat.gcdA (ℓ ^ j) (p ^ (e + 1)) * x ^ ((p ^ (e + 1) : ℕ) * Nat.gcdB (ℓ ^ j) (p ^ (e + 1)) : ℤ) := by
        rw [mul_pow]
        group
    _ = x ^ (((ℓ ^ j : ℕ) : ℤ) * Nat.gcdA (ℓ ^ j) (p ^ (e + 1)) + ((p ^ (e + 1) : ℕ) : ℤ) * Nat.gcdB (ℓ ^ j) (p ^ (e + 1))) := by
        rw [hw, zpow_add, ← zpow_natCast, ← zpow_mul]
    _ = x := by rw [← hb, zpow_one]

open ArtinAllFields.EF.Sh.Meta.Tm in
theorem tame_gens (Q : ℕ) (hQ : ∃ e, Q = p ^ (e + 1)) {v : Pl K} (hv : v ∉ wild p K) :
    ∃ h : Fin 2 → (v.adicCompletion K)ˣ, ∀ z : (v.adicCompletion K)ˣ, ∃ (e : Fin 2 → ℤ) (w : (v.adicCompletion K)ˣ),
      z = (∏ k, h k ^ e k) * w ^ Q := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (kv v)ˣ)
  obtain ⟨τ₀, hτ₀⟩ := IsLocalRing.residue_surjective (g₀ : kv v)
  have hτr : IsLocalRing.residue _ τ₀ ≠ 0 := by rw [hτ₀]; exact g₀.ne_zero
  have hτv0 : Valued.v (τ₀ : v.adicCompletion K) = 1 :=
    le_antisymm τ₀.2 (not_lt.1 fun h => hτr (res_zero.2 h))
  have hτ0 : (τ₀ : v.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at hτv0; exact zero_ne_one hτv0
  let τ : (v.adicCompletion K)ˣ := Units.mk0 _ hτ0
  have hτv (n : ℤ) : Valued.v ((τ ^ n : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, hτv0, one_zpow]
  refine ⟨![ϖ, τ], fun z => ?_⟩
  set u := z * ϖ ^ (-ord z) with hudef
  have hu1 : Valued.v (u : v.adicCompletion K) = 1 := ord_zero.1 (by
    rw [hudef, ord_mul, hom_zpow ord_mul, hϖ]
    simp)
  let uO : v.adicCompletionIntegers K := ⟨u.1, hu1.le⟩
  have hres : IsLocalRing.residue _ uO ≠ 0 := by
    rw [Ne, res_zero]
    exact fun h => (lt_irrefl _ (hu1 ▸ h))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g₀ ^ k = Units.mk0 _ hres := by
    have := hg₀ (Units.mk0 _ hres)
    rw [← mem_powers_iff_mem_zpowers] at this
    exact this
  have hclose : Valued.v ((u * τ ^ (-(k : ℤ)) : (v.adicCompletion K)ˣ).1 - 1) < 1 := by
    have e1 : ((u * τ ^ (-(k : ℤ)) : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
        ((u : v.adicCompletion K) - (τ₀ : v.adicCompletion K) ^ k) * ((τ ^ (-(k : ℤ)) : (v.adicCompletion K)ˣ) : v.adicCompletion K) := by
      rw [sub_mul, Units.val_mul]
      congr 1
      rw [← Units.val_mk0 hτ0, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp
    rw [e1, map_mul, hτv, mul_one]
    have : IsLocalRing.residue _ uO = IsLocalRing.residue _ (τ₀ ^ k) := by
      rw [map_pow, hτ₀]
      exact (congrArg Units.val hk).symm.trans (by simp)
    simpa [uO] using res_eq.1 this
  obtain ⟨w, hw⟩ := tame_pows Q hQ hv _ hclose
  refine ⟨![ord z, k], w, ?_⟩
  rw [Fin.prod_univ_two, hw]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hudef]
  rw [show ϖ ^ ord z * τ ^ (k : ℤ) * (z * ϖ ^ (-ord z) * τ ^ (-(k : ℤ))) =
    z * (ϖ ^ ord z * ϖ ^ (-ord z)) * (τ ^ (k : ℤ) * τ ^ (-(k : ℤ))) by ac_rfl]
  simp [← zpow_add]

open ArtinAllFields.EF.Sh.Meta.Tm NumberField in
theorem approx (v : Pl K) (N : ℕ) (x : v.adicCompletion K) (hx : Valued.v x ≤ 1) :
    ∃ a : 𝓞 K, Valued.v (x - algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) ≤ WithZero.exp (-(N : ℤ)) := by
  have hN1 : WithZero.exp (-(N : ℤ)) ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  have hπ : Valued.v ((ϖ : v.adicCompletion K) ^ N) = WithZero.exp (-(N : ℤ)) := by
    rw [map_pow, val_eq, hϖ, ← WithZero.exp_nsmul]; simp
  have hopen : IsOpen {y : v.adicCompletion K | Valued.v (y - x) < WithZero.exp (-(N : ℤ))} := by
    have := (Valued.isOpen_ball (v.adicCompletion K) (Valued.v.restrict ((ϖ : v.adicCompletion K) ^ N))).preimage
      (continuous_id.sub (continuous_const (y := x)))
    have key (a b : v.adicCompletion K) : Valued.v.restrict a < Valued.v.restrict b ↔ Valued.v a < Valued.v b := by
      rw [← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono).lt_iff_lt]
      exact Iff.of_eq (congrArg₂ (· < ·) (MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ a)
        (MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ b))
    convert this using 1
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Pi.sub_apply, id_eq]
    rw [key, hπ]
  obtain ⟨k, hk⟩ := (v.denseRange_algebraMap K).exists_mem_open hopen ⟨x, by simp⟩
  have hkle : v.valuation K k ≤ 1 := by
    rw [← val_alg]
    calc Valued.v (algebraMap K (v.adicCompletion K) k) = Valued.v ((algebraMap K _ k - x) + x) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap K _ k - x)) (Valued.v x) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (le_of_lt (lt_of_lt_of_le hk hN1)) hx
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hkle (Units.mk0 (WithZero.exp (-(N : ℤ))) (by simp))
  refine ⟨a, ?_⟩
  have h1 : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - algebraMap K _ k) < WithZero.exp (-(N : ℤ)) := by
    rw [← map_sub, val_alg]
    exact ha
  calc Valued.v (x - algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a))
      = Valued.v (-((algebraMap K _ k - x) + (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - algebraMap K _ k))) := by
        congr 1; ring
    _ ≤ max (Valued.v (algebraMap K _ k - x)) (Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - algebraMap K _ k)) := by
        rw [Valuation.map_neg]; exact Valuation.map_add _ _ _
    _ ≤ WithZero.exp (-(N : ℤ)) := max_le hk.le h1.le

open ArtinAllFields.EF.Sh.Meta.Tm NumberField in
theorem fin_gens (Q : ℕ) (hQ : ∃ e, Q = p ^ (e + 1)) (v : Pl K) :
    ∃ (m : ℕ) (h : Fin m → (v.adicCompletion K)ˣ), ∀ z : (v.adicCompletion K)ˣ,
      ∃ (e : Fin m → ℤ) (w : (v.adicCompletion K)ˣ), z = (∏ k, h k ^ e k) * w ^ Q := by
  classical
  obtain ⟨e0, he0⟩ := hQ
  have hQ0 : 0 < Q := by rw [he0]; exact pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨γ, hγ0, hγ⟩ := open_pows Q hQ0 v
  obtain ⟨g, rfl⟩ : ∃ g, WithZero.exp g = γ := ⟨_, WithZero.exp_log hγ0⟩
  set N : ℕ := (1 - g).toNat + 1 with hN
  have hNg : WithZero.exp (-(N : ℤ)) < WithZero.exp g := by
    rw [WithZero.exp_lt_exp]
    have := Int.self_le_toNat (1 - g)
    omega
  let I : Ideal (𝓞 K) := v.asIdeal ^ N
  have hI : I ≠ ⊥ := pow_ne_zero _ v.ne_bot
  haveI : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  letI : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  let ra (c : 𝓞 K ⧸ I) : v.adicCompletion K := algebraMap K _ (algebraMap (𝓞 K) K (Quotient.out c))
  let uo (c : 𝓞 K ⧸ I) : (v.adicCompletion K)ˣ := if hc : ra c = 0 then 1 else Units.mk0 (ra c) hc
  let H : Option (𝓞 K ⧸ I) → (v.adicCompletion K)ˣ := fun o => o.elim ϖ uo
  let eqv := Fintype.equivFin (Option (𝓞 K ⧸ I))
  refine ⟨Fintype.card (Option (𝓞 K ⧸ I)), fun k => H (eqv.symm k), fun z => ?_⟩
  set u := z * ϖ ^ (-ord z) with hudef
  have hu1 : Valued.v (u : v.adicCompletion K) = 1 := ord_zero.1 (by
    rw [hudef, ord_mul, hom_zpow ord_mul, hϖ]
    simp)
  obtain ⟨a, ha⟩ := approx v N (u : v.adicCompletion K) hu1.le
  set c : 𝓞 K ⧸ I := Ideal.Quotient.mk I a with hcdef
  have hc : Valued.v ((u : v.adicCompletion K) - ra c) ≤ WithZero.exp (-(N : ℤ)) := by
    have hmem : Quotient.out c - a ∈ I := Ideal.Quotient.eq.1 (by rw [← hcdef]; exact Quotient.out_eq c)
    have h2 : Valued.v (ra c - algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) ≤ WithZero.exp (-(N : ℤ)) := by
      rw [← map_sub, ← map_sub, val_alg, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact hmem
    calc Valued.v ((u : v.adicCompletion K) - ra c)
        = Valued.v (((u : v.adicCompletion K) - algebraMap K _ (algebraMap (𝓞 K) K a)) +
            -(ra c - algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a))) := by congr 1; ring
      _ ≤ max (Valued.v ((u : v.adicCompletion K) - algebraMap K _ (algebraMap (𝓞 K) K a)))
            (Valued.v (-(ra c - algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)))) := Valuation.map_add _ _ _
      _ ≤ WithZero.exp (-(N : ℤ)) := max_le ha (by rw [Valuation.map_neg]; exact h2)
  have hN1 : WithZero.exp (-(N : ℤ)) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hrav : Valued.v (ra c) = 1 := by
    have := Valuation.map_eq_of_sub_lt Valued.v (show Valued.v (ra c - (u : v.adicCompletion K)) < Valued.v (u : v.adicCompletion K) by
      rw [← Valuation.map_neg, neg_sub, hu1]; exact lt_of_le_of_lt hc hN1)
    rw [this, hu1]
  have hra : ra c ≠ 0 := fun h => by rw [h, map_zero] at hrav; exact zero_ne_one hrav
  have huo : uo c = Units.mk0 (ra c) hra := dif_neg hra
  obtain ⟨w, hw⟩ := hγ (u * (uo c)⁻¹) (by
    rw [huo]
    have e1 : ((u * (Units.mk0 (ra c) hra)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
        ((u : v.adicCompletion K) - ra c) * (ra c)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, sub_mul, mul_inv_cancel₀ hra]
    rw [e1, map_mul, map_inv₀, hrav, inv_one, mul_one]
    exact lt_of_le_of_lt hc hNg)
  refine ⟨fun k => Option.elim (eqv.symm k) (ord z) (fun c' => if c' = c then 1 else 0), w, ?_⟩
  have hprod : (∏ k, H (eqv.symm k) ^ (Option.elim (eqv.symm k) (ord z) (fun c' => if c' = c then 1 else 0) : ℤ)) =
      ϖ ^ ord z * uo c := by
    rw [Equiv.prod_comp eqv.symm (fun o => H o ^ (Option.elim o (ord z) (fun c' => if c' = c then 1 else 0) : ℤ)),
      Fintype.prod_option]
    congr 1
    simp only [Option.elim_some, H]
    rw [Finset.prod_eq_single c]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hprod, hw]
  rw [show ϖ ^ ord z * uo c * (u * (uo c)⁻¹) = u * ϖ ^ ord z * (uo c * (uo c)⁻¹) by ac_rfl, mul_inv_cancel, mul_one, hudef,
    mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

theorem loc_gens (Q : ℕ) (hQ : ∃ e, Q = p ^ (e + 1)) (v : Pl K) :
    ∃ (m : ℕ) (h : Fin m → (v.adicCompletion K)ˣ), (v ∉ wild p K → m ≤ 2) ∧
      ∀ z : (v.adicCompletion K)ˣ, ∃ (e : Fin m → ℤ) (w : (v.adicCompletion K)ˣ), z = (∏ k, h k ^ e k) * w ^ Q := by
  by_cases hv : v ∈ wild p K
  · obtain ⟨m, h, hh⟩ := fin_gens Q hQ v
    exact ⟨m, h, fun hn => absurd hv hn, hh⟩
  · obtain ⟨h, hh⟩ := tame_gens Q hQ hv
    exact ⟨2, h, fun _ => le_rfl, hh⟩

theorem place_gens (Q : ℕ) (hQ : ∃ e, Q = p ^ (e + 1)) (v : Pl K) :
    ∃ (m : ℕ) (g : Fin m → (Af K)ˣ), (v ∉ wild p K → m ≤ 2) ∧ (∀ k, part {v} (g k) = g k) ∧
      ∀ x : (Af K)ˣ, ∃ (e : Fin m → ℤ) (y : (Af K)ˣ), part {v} x = (∏ k, g k ^ e k) * y ^ Q := by
  classical
  obtain ⟨m, h, hm, hd⟩ := loc_gens (p := p) Q hQ v
  choose a ha using fun k => ArtinAllFields.StageFunctoriality.evalUnits_surjective v (h k)
  have pv (b : (Af K)ˣ) : part {v} (part {v} b) = part {v} b := by rw [part_part, Set.inter_self]
  refine ⟨m, fun k => part {v} (a k), hm, fun k => pv _, fun x => ?_⟩
  obtain ⟨e, w, hw⟩ := hd (Lc.evU v x)
  obtain ⟨b, hb⟩ := ArtinAllFields.StageFunctoriality.evalUnits_surjective v w
  refine ⟨e, part {v} b, Lc.idele_ext fun u => ?_⟩
  by_cases hu : u = v
  · subst hu
    simp only [map_mul, map_prod, map_zpow, map_pow, Lc.evalUnits_part, Set.mem_singleton_iff, if_true, ha, hb]
    exact hw
  · simp [map_mul, map_prod, map_zpow, map_pow, Lc.evalUnits_part, Set.mem_singleton_iff, hu]

theorem set_gens (Q : ℕ) (hQ : ∃ e, Q = p ^ (e + 1)) : ∃ C : ℕ, ∀ (T : Set (Pl K)) (fin : T.Finite),
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → (Af K)ˣ), Fintype.card ι ≤ C * fin.toFinset.card ∧
      (∀ k, part T (g k) = g k) ∧ ∀ x : (Af K)ˣ, ∃ (e : ι → ℤ) (y : (Af K)ˣ), part T x = (∏ k, g k ^ e k) * y ^ Q := by
  classical
  choose m g hm hg hd using fun v : Pl K => place_gens (p := p) (K := K) Q hQ v
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨2 + ∑ w ∈ (Lc.finite_wild p K).toFinset, m w, fun T fin => ?_⟩
  have hC (v : Pl K) : m v ≤ 2 + ∑ w ∈ (Lc.finite_wild p K).toFinset, m w := by
    by_cases hv : v ∈ wild p K
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((Lc.finite_wild p K).mem_toFinset.2 hv)).trans
        (Nat.le_add_left _ _)
    · exact (hm v hv).trans (Nat.le_add_right _ _)
  refine ⟨Σ v : fin.toFinset, Fin (m v), inferInstance, fun j => g j.1 j.2, ?_, fun j => ?_, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc ∑ v : fin.toFinset, m v ≤ ∑ _v : fin.toFinset, (2 + ∑ w ∈ (Lc.finite_wild p K).toFinset, m w) :=
          Finset.sum_le_sum fun v _ => hC v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  · obtain ⟨⟨v, hv⟩, k⟩ := j
    show part T (g v k) = g v k
    rw [← hg v k, part_part]
    congr 2
    ext w
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ fin.mem_toFinset.1 hv, h⟩⟩
  · choose e y hy using fun v : Pl K => hd v x
    refine ⟨fun j => e j.1 j.2, ∏ v : fin.toFinset, y v, ?_⟩
    rw [← FixedFieldPlaces.prod_part x fin, ← Finset.prod_coe_sort, Fintype.prod_sigma, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => hy v

theorem torus_bound {n M : ℕ} {B : Blk n M K} (𝔫 : NeatLevel p B) (s : ℕ) :
    ∃ N : ℕ, ∀ S : Set (Pl K), IsLev p S → S.ncard ≤ s → Finite (DevissageModule.AdditiveTorusQuotient S 𝔫) ∧ Nat.card (DevissageModule.AdditiveTorusQuotient S 𝔫) ≤ N := by
  classical
  obtain ⟨C, hC⟩ := set_gens (p := p) (K := K) 𝔫.Q 𝔫.pow
  obtain ⟨e0, he0⟩ := 𝔫.pow
  have hQ0 : 𝔫.Q ≠ 0 := by rw [he0]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  haveI : NeZero 𝔫.Q := ⟨hQ0⟩
  refine ⟨𝔫.Q ^ (n * (C * s)), fun S hS hs => ?_⟩
  have finS : S.Finite := hS.finite
  have fin' (i : Fin n) : ({v ∈ S | ¬ B.Has v i} : Set (Pl K)).Finite := finS.subset fun v hv => hv.1
  choose ι hι g hcard hg hdec using fun i : Fin n => hC {v ∈ S | ¬ B.Has v i} (fin' i)
  let a : (Σ i : Fin n, ι i) → DevissageModule.AdditiveTorusQuotient S 𝔫 := fun j => DevissageModule.mkA S 𝔫 (Pi.mulSingle j.1 (g j.1 j.2))
  have hdec' : ∀ x : DevissageModule.AdditiveTorusQuotient S 𝔫, ∃ c : (Σ i : Fin n, ι i) → ℤ, x = ∑ j, c j • a j := by
    intro x
    obtain ⟨t, rfl⟩ : ∃ t, DevissageModule.mkA S 𝔫 t = x := ⟨_, DevissageModule.torusQuotientMk_rep S 𝔫 x⟩
    choose e y hy using fun i => hdec i (t i)
    refine ⟨fun j => e j.1 j.2, ?_⟩
    have hsum : ∑ j, e j.1 j.2 • a j =
        DevissageModule.mkA S 𝔫 (∏ j : (Σ i : Fin n, ι i), Pi.mulSingle j.1 (g j.1 j.2) ^ e j.1 j.2) := by
      rw [DevissageModule.mkA, ← QuotientGroup.mk'_apply, map_prod, ofMul_prod]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zpow, ofMul_zpow]
      rfl
    rw [hsum, DevissageModule.torusQuotientMk_eq_iff]
    refine ⟨fun i => (y i)⁻¹, funext fun i => ?_⟩
    have hP : ((∏ j : (Σ i : Fin n, ι i), Pi.mulSingle j.1 (g j.1 j.2) ^ e j.1 j.2 : Fin n → (Af K)ˣ)) i =
        ∏ k, g i k ^ e i k := by
      rw [Finset.prod_apply, Fintype.prod_sigma, Finset.prod_eq_single i]
      · refine Finset.prod_congr rfl fun k _ => ?_
        show (Pi.mulSingle i (g i k) : Fin n → (Af K)ˣ) i ^ e i k = g i k ^ e i k
        rw [Pi.mulSingle_eq_same]
      · intro i' _ hi'
        refine Finset.prod_eq_one fun k _ => ?_
        show (Pi.mulSingle i' (g i' k) : Fin n → (Af K)ˣ) i ^ e i' k = 1
        rw [Pi.mulSingle_apply, if_neg (Ne.symm hi'), one_zpow]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
    rw [hP, map_mul, map_inv, map_prod]
    simp only [map_zpow, hg]
    rw [hy i, mul_inv_rev, inv_mul_cancel_right, inv_pow]
  let ψ : ((Σ i : Fin n, ι i) → ZMod 𝔫.Q) → DevissageModule.AdditiveTorusQuotient S 𝔫 := fun z => ∑ j, (z j).val • a j
  have hψ : Function.Surjective ψ := by
    intro x
    obtain ⟨c, rfl⟩ := hdec' x
    refine ⟨fun j => (c j : ZMod 𝔫.Q), Finset.sum_congr rfl fun j _ => ?_⟩
    have hQa : (𝔫.Q : ℤ) • a j = 0 := by rw [natCast_zsmul]; exact DevissageModule.smul_torusQuotientMk_eq_zero S 𝔫 _
    rw [← natCast_zsmul, ZMod.val_intCast]
    conv_rhs => rw [← Int.emod_add_mul_ediv (c j) 𝔫.Q]
    rw [add_smul, mul_comm, mul_smul, hQa, smul_zero, add_zero]
  refine ⟨Finite.of_surjective ψ hψ, (Nat.card_le_card_of_surjective ψ hψ).trans ?_⟩
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Nat.pow_le_pow_right (Nat.pos_of_ne_zero hQ0) ?_
  calc ∑ i, Fintype.card (ι i) ≤ ∑ _i : Fin n, C * s := Finset.sum_le_sum fun i _ => (hcard i).trans
        (Nat.mul_le_mul_left _ ((Set.ncard_eq_toFinset_card _ (fin' i)).symm.le.trans
          ((Set.ncard_le_ncard (fun v hv => hv.1) finS).trans hs)))
    _ = n * (C * s) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ArtinAllFieldsProofs.BasicTestFiniteness.DevissageTorus
