import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial ProPGrothendieck.CurveTowers.U.N

theorem pow_card_le_multiset_prod (s : Multiset ℝ) (m : ℝ) (hm : 0 ≤ m) (h : ∀ x ∈ s, m ≤ x) : m ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    have h1 := h a (Multiset.mem_cons_self _ _)
    exact mul_le_mul h1 (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (pow_nonneg hm _) (hm.trans h1)

theorem exists_root_abs_sub_pow_natDegree_le {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (v : AbsoluteValue Ω ℝ)
    (Q : k[X]) (hQ : Q.Monic) (hd : Q.natDegree ≠ 0) (y : Ω) :
    ∃ t, Q.eval t = 0 ∧ v (y - algebraMap k Ω t) ^ Q.natDegree ≤ v (aeval y Q) := by
  classical
  have hs : Q.Splits := IsAlgClosed.splits Q
  have hc := hs.natDegree_eq_card_roots
  have hne : Q.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    rw [h] at hc
    exact hd hc
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _ (fun t => v (y - algebraMap k Ω t)) hne
  refine ⟨t, (mem_roots hQ.ne_zero).1 (Multiset.mem_toFinset.1 ht), ?_⟩
  have e : v (aeval y Q) = (Q.roots.map fun t => v (y - algebraMap k Ω t)).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hQ]
    rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp
  have := pow_card_le_multiset_prod (Q.roots.map fun t => v (y - algebraMap k Ω t)) _ (v.nonneg (y - algebraMap k Ω t)) (by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
    exact hmin u (Multiset.mem_toFinset.2 hu))
  rw [Multiset.card_map] at this
  rw [e, hc]
  exact this

variable {p : ℕ} [Fact p.Prime]

theorem padicAlgCl_norm_prime₂ : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

theorem padicAlgCl_exists_norm_eq_rpow_rat (x : PadicAlgCl p) (hx : x ≠ 0) : ∃ α : ℚ, ‖x‖ = (p : ℝ) ^ (α : ℝ) := by
  have h := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := PadicAlgCl p) x
  rw [PadicAlgCl.spectralNorm_eq] at h
  have h0 : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx
  rw [Padic.norm_eq_zpow_neg_valuation h0, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg p)] at h
  refine ⟨((-((minpoly ℚ_[p] x).coeff 0).valuation : ℤ) : ℚ) * (1 / ((minpoly ℚ_[p] x).natDegree : ℚ)), ?_⟩
  rw [h]
  congr 1
  push_cast
  rfl

theorem padicAlgCl_norm_add_le {x y : PadicAlgCl p} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem padicAlgCl_norm_sub_le {x y : PadicAlgCl p} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact padicAlgCl_norm_add_le hx (by rwa [norm_neg])

theorem padicAlgCl_norm_pow_le {x : PadicAlgCl p} {c : ℝ} (hx : ‖x‖ ≤ c) (hc : c ≤ 1) {n : ℕ} (hn : n ≠ 0) : ‖x ^ n‖ ≤ c := by
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hx.trans hc) hn).trans hx

theorem frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖(x + y) ^ p ^ m - x ^ p ^ m - y ^ p ^ m‖ ≤ (p : ℝ)⁻¹ := by
  let O : Subring (PadicAlgCl p) :=
    { carrier := {z | ‖z‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        show ‖a * b‖ ≤ 1
        rw [norm_mul]
        exact mul_le_one₀ ha (norm_nonneg _) hb
      one_mem' := by simp
      add_mem' := fun ha hb => padicAlgCl_norm_add_le ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        show ‖-a‖ ≤ 1
        rw [norm_neg]
        exact ha }
  obtain ⟨r, hr⟩ : ∃ r : O, ((⟨x, hx⟩ : O) + ⟨y, hy⟩) ^ p ^ m = ⟨x, hx⟩ ^ p ^ m + ⟨y, hy⟩ ^ p ^ m + p * r := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨x, hx⟩ : O) ⟨y, hy⟩ m
    first
      | exact ⟨r, hr⟩
      | exact ⟨_, by rw [hr, mul_assoc, mul_assoc]⟩
  have h2 : (x + y) ^ p ^ m = x ^ p ^ m + y ^ p ^ m + p * (r : PadicAlgCl p) := by
    simpa using congrArg Subtype.val hr
  have : (x + y) ^ p ^ m - x ^ p ^ m - y ^ p ^ m = p * (r : PadicAlgCl p) := by rw [h2]; ring
  rw [this, norm_mul, padicAlgCl_norm_prime₂]
  exact mul_le_of_le_one_right (by positivity) r.2

theorem norm_pow_stable_of_pow_sub_le (a : ℕ → PadicAlgCl p) (c : ℝ) (hc : c < 1) (n : ℕ)
    (h : ∀ m ≥ n, ‖a (m + 1) ^ p - a m‖ ≤ c) (hn : c < ‖a n‖) :
    ∀ m ≥ n, c < ‖a m‖ ∧ ‖a m‖ ^ p ^ m = ‖a n‖ ^ p ^ n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hn, rfl⟩
  | succ m hm ih =>
    have h1 := h m hm
    have h2 : ‖a (m + 1) ^ p‖ = ‖a m‖ := by
      have e : a (m + 1) ^ p = (a (m + 1) ^ p - a m) + a m := by ring
      have hl : ‖a (m + 1) ^ p - a m‖ < ‖a m‖ := h1.trans_lt ih.1
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne, max_eq_right hl.le]
    refine ⟨?_, ?_⟩
    · by_contra hle
      have := padicAlgCl_norm_pow_le (not_lt.1 hle) hc.le (Fact.out : p.Prime).ne_zero
      linarith [ih.1]
    · rw [← ih.2, pow_succ', pow_mul, ← norm_pow, h2]

theorem norm_pow_sub_self_pow_sub_le {a b : PadicAlgCl p} {c : ℝ} (hp : (p : ℝ)⁻¹ ≤ c) (hc : c < 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖b ^ p - a‖ ≤ c) (m : ℕ) : ‖(b ^ p ^ m - b) ^ p - (a ^ p ^ m - a)‖ ≤ c := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have g1 := (frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le (padicAlgCl_norm_sub_le (padicAlgCl_norm_pow_le hb le_rfl hq) hb) hb 1).trans hp
  have g2 := (frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le ha (h.trans hc.le) m).trans hp
  have g3 := padicAlgCl_norm_pow_le h hc.le hq
  rw [sub_add_cancel, pow_one] at g1
  rw [add_sub_cancel] at g2
  have := padicAlgCl_norm_sub_le (padicAlgCl_norm_sub_le (padicAlgCl_norm_add_le g3 g2) h) g1
  convert this using 2
  rw [← pow_mul b p, ← pow_mul b (p ^ m), mul_comm p]
  ring

theorem exists_pow_prime_pow_eq_self_norm_sub_le {a : PadicAlgCl p} {c : ℝ} (hp : (p : ℝ)⁻¹ ≤ c) (hc : c < 1) (ha : ‖a‖ ≤ 1) {m : ℕ} (hm : m ≠ 0)
    (h : ‖a ^ p ^ m - a‖ ≤ c) : ∃ t : PadicAlgCl p, t ^ p ^ m = t ∧ ‖a - t‖ ≤ c := by
  have hq : 1 < p ^ m := Nat.one_lt_pow hm (Fact.out : p.Prime).one_lt
  have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq (PadicAlgCl p) hq
  have hmon : (X ^ p ^ m - X : (PadicAlgCl p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  obtain ⟨t, ht, hv⟩ := exists_root_abs_sub_pow_natDegree_le (IsAbsoluteValue.toAbsoluteValue (norm : PadicAlgCl p → ℝ)) _ hmon (by omega) a
  rw [hdeg] at hv
  have hv' : ‖a - t‖ ^ p ^ m ≤ ‖a ^ p ^ m - a‖ := by simpa using hv
  have ht' : t ^ p ^ m = t := by simpa [sub_eq_zero] using ht
  refine ⟨t, ht', ?_⟩
  have h1 : ‖a - t‖ < 1 := by
    by_contra hh
    have := one_le_pow₀ (not_lt.1 hh) (n := p ^ m)
    linarith
  have h2 : ‖t‖ ≤ 1 := by simpa using padicAlgCl_norm_sub_le ha h1.le
  have g := (frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le h1.le h2 m).trans hp
  rw [sub_add_cancel, ht'] at g
  have g3 : ‖(a - t) ^ p ^ m‖ ≤ c := by rw [norm_pow]; exact hv'.trans h
  have := padicAlgCl_norm_sub_le (padicAlgCl_norm_add_le g g3) h
  convert this using 2
  ring

theorem exists_pow_prime_pow_eq_of_isAlgebraic_bot {K : Type} [Field K] [CharP K p] (k : K) (h : IsAlgebraic (⊥ : Subfield K) k) :
    ∃ m ≠ 0, k ^ p ^ m = k := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (⊥ : Subfield K) := by
    have : ((⊥ : Subfield K) : Set K) ⊆ Set.range (ZMod.castHom (dvd_refl p) K) :=
      fun x hx => (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) K).fieldRange) hx
    exact ((Set.finite_range _).subset this).to_subtype
  let E := IntermediateField.adjoin (⊥ : Subfield K) {k}
  have : FiniteDimensional (⊥ : Subfield K) E := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have : Finite E := Module.finite_of_finite (⊥ : Subfield K)
  let _ := Fintype.ofFinite E
  have : CharP E p := (algebraMap E K).charP (algebraMap E K).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card E p
  refine ⟨n, n.ne_zero, ?_⟩
  have := FiniteField.pow_card (⟨k, IntermediateField.mem_adjoin_simple_self _ k⟩ : E)
  rw [hn] at this
  simpa using congrArg Subtype.val this

theorem tendsto_pow_prime_pow_atTop_zero {c : ℝ} (h0 : 0 ≤ c) (hc : c < 1) : Tendsto (fun n : ℕ => c ^ p ^ n) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hc).comp (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)

end ProPGrothendieck.CurveTowers.U
