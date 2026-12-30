import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Zeros
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace V] [TopologicalSpace V'] {D : Disc p ι X} {P f : ι → X → ℂ_[p]} {v : V → X}
  {Ψ Ψ' : V → ℂ_[p]} {e e' g u u' w w' : X → ℂ_[p]} {α : M p ι}

namespace ReciprocityFractions
variable {ρ ε δ : ℝ}

theorem dense (p : ℕ) [Fact p.Prime] {a b : ℝ} (h0 : 0 ≤ a) (h : a < b) : ∃ c : ℂ_[p], a < ‖c‖ ∧ ‖c‖ < b := by
  have b0 := h0.trans_lt h
  have p0 := norm_pos_iff.2 (p_ne (p := p))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one p0 ((div_lt_one b0).2 h)
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hn; exact hn.asymm p_lt
  rw [div_pow, div_lt_iff₀' (by positivity)] at hn
  obtain ⟨m, h1, h2⟩ := exists_zpow_btwn_of_lt_mul hn (by positivity) p0 p_lt
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ m) n0
  rw [← norm_zpow, ← hc, norm_pow] at h1 h2
  exact ⟨c, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) h1, lt_of_pow_lt_pow_left₀ n b0.le h2⟩

theorem exists_exponent_eq_add_nat (a : PInvertedNaturals p) (n : ℕ) (h : (n : ℝ) ≤ (a : ℚ)) : ∃ b, a = b + n := by
  obtain ⟨k, m, e⟩ := a.2
  have h : (n : ℚ) ≤ a := by exact_mod_cast h
  have : n * p ^ k ≤ m := by rw [← Nat.cast_le (α := ℚ), ← e]; push_cast; gcongr
  exact ⟨⟨a - n, k, m - n * p ^ k, by push_cast [this]; linarith⟩, Subtype.ext (sub_add_cancel _ _).symm⟩

theorem halves (B : ℝ) : Tendsto (fun k : ℕ => B / 2 ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

variable (D) in
def co (i : ι) (x : X) : ℂ_[p] := D.T x i 1

theorem co_mem (i : ι) : co D i ∈ D.hol := T_mem i 1
theorem T_nat (x : X) (i : ι) (n : ℕ) : D.T x i n = co D i x ^ n := by
  rw [co, ← AddChar.map_nsmul_eq_pow, nsmul_one]

variable (D) in
structure Bd (ρ ε : ℝ) (g : X → ℂ_[p]) : Prop where
  mem : g ∈ D.hol
  le : ∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε

namespace Bd
theorem zero (h : 0 ≤ ε) : Bd D ρ ε 0 := ⟨zero_mem _, by simp [h]⟩
theorem const (c : ℂ_[p]) : Bd D ρ ‖c‖ fun _ => c := ⟨cmem c, by simp⟩
theorem mono (h : Bd D ρ ε g) (k : ε ≤ δ) : Bd D ρ δ g := ⟨h.1, fun x hx => (h.2 x hx).trans k⟩
theorem ofEq (h : Bd D ρ ε g) (k : u = g) : Bd D ρ ε u := k ▸ h
theorem all (h : Bd D 1 ε g) (x : X) : ‖g x‖ ≤ ε := h.2 x (D.rad_lt x).le
theorem res (h : Bd D 1 ε g) : Bd D ρ ε g := ⟨h.1, fun x _ => h.all x⟩
theorem add (h : Bd D ρ ε g) (k : Bd D ρ ε u) : Bd D ρ ε (g + u) :=
  ⟨add_mem h.1 k.1, fun x hx => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.2 x hx) (k.2 x hx))⟩
theorem sub (h : Bd D ρ ε g) (k : Bd D ρ ε u) : Bd D ρ ε (g - u) :=
  (h.add ⟨neg_mem k.1, by simpa using k.2⟩).ofEq (sub_eq_add_neg _ _)
theorem mul (h : Bd D ρ ε g) (k : Bd D ρ δ u) : Bd D ρ (ε * δ) (g * u) :=
  ⟨mul_mem h.1 k.1, fun x hx => norm_mul_le_of_le (h.2 x hx) (k.2 x hx)⟩
theorem mul_int (h : Bd D ρ ε g) (k : u ∈ D.int) : Bd D ρ ε (g * u) :=
  (h.mul ⟨mem_hol k, fun x _ => (mem_int.1 k).2 x⟩).mono (mul_one _).le
theorem pow (h : Bd D ρ ε g) (n : ℕ) : Bd D ρ (ε ^ n) (g ^ n) :=
  ⟨pow_mem h.1 n, fun x hx => by simpa using pow_le_pow_left₀ (norm_nonneg _) (h.2 x hx) n⟩
theorem sum {σ : Type} {F : σ → X → ℂ_[p]} (s : Finset σ) (h0 : 0 ≤ ε) (h : ∀ i, Bd D ρ ε (F i)) :
    Bd D ρ ε (∑ i ∈ s, F i) := Finset.sum_induction _ _ (fun _ _ => add) (zero h0) fun i _ => h i
theorem mon (h0 : 0 < ρ) (a : ι → PInvertedNaturals p) : Bd D ρ (ρ ^ deg a) (D.mon a) := ⟨mon_mem a, fun x hx => by
  rw [Disc.mon, norm_prod, deg, Real.rpow_sum_of_pos h0]
  gcongr with i
  rw [norm_addChar]
  exact Real.rpow_le_rpow (norm_nonneg _) ((le_rad x i).trans hx) (by exact_mod_cast PInvertedNaturals.nonneg _)⟩
end Bd

theorem tail {σ : Type} {c : σ → ℂ_[p]} {t : ℂ_[p]} (h : HasSum c t) (s : Finset σ) (h0 : 0 ≤ ε) (hs : ∀ a ∉ s, ‖c a‖ ≤ ε) :
    ‖t - ∑ a ∈ s, c a‖ ≤ ε := by
  rw [← (s.hasSum_iff_compl.1 h).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 fun a => hs a a.2

theorem series {s : ℕ → X → ℂ_[p]} (h0 : 0 ≤ ε) (h : ∀ k, Bd D 1 (ε / 2 ^ k) (s k)) :
    ∃ t, Bd D 1 ε t ∧ ∀ K, Bd D 1 (ε / 2 ^ K) (t - ∑ k ∈ .range K, s k) := by
  have (x : X) : Summable (s · x) := .of_norm_bounded (summable_geometric_two' (ε * 2)) fun k => by simpa using (h k).all x
  choose t ht using this
  have b K x : ‖t x - (∑ k ∈ .range K, s k) x‖ ≤ ε / 2 ^ K := by
    rw [Finset.sum_apply]
    exact tail (ht x) _ (by positivity) fun k hk => ((h k).all x).trans (by gcongr; exacts [one_le_two, by simpa using hk])
  have m K : ∑ k ∈ .range K, s k ∈ D.hol := sum_mem fun k _ => (h k).1
  have th : t ∈ D.hol := Approx.mem fun _ _ δ hδ =>
    let ⟨K, hK⟩ := ((halves ε).eventually (ge_mem_nhds hδ)).exists; ⟨_, m K, fun x _ => (b K x).trans hK⟩
  exact ⟨t, ⟨th, fun x _ => by simpa using b 0 x⟩, fun K => ⟨sub_mem th (m K), fun x _ => b K x⟩⟩

variable (D) in
def Within (ρ : ℝ) (f : ι → X → ℂ_[p]) (g : X → ℂ_[p]) : Prop :=
  ∃ B > 0, ∃ q : ℕ → ι → X → ℂ_[p], (∀ k i, Bd D ρ (B / 2 ^ k) (q k i)) ∧
    ∀ K, Bd D ρ (B / 2 ^ K) (g - ∑ k ∈ .range K, ∑ i, q k i * f i)

section
variable {n : ι → ℕ} (h0 : 0 < ρ) (h1 : ρ < 1) (hf : ∀ i, Bd D ρ (ρ ^ n i / 2) (co D i ^ n i - f i))
include h0 h1 hf

theorem div_mon (hε : 0 < ε) {c : ℂ_[p]} {a : ι → PInvertedNaturals p} (h : ‖c‖ * ρ ^ deg a ≤ ε) : ∃ (q : ι → X → ℂ_[p]) (s : X → ℂ_[p]),
    (∀ i, Bd D ρ (ε / ρ ^ ∑ i, n i) (q i)) ∧ Bd D 1 (ε / ρ ^ ∑ i, n i) s ∧
      Bd D ρ (ε / 2) ((fun _ => c) * D.mon a - ∑ i, q i * f i - s) := by
  by_cases! H : ∃ i, (n i : ℝ) ≤ (a i : ℚ)
  · obtain ⟨i, hi⟩ := H
    obtain ⟨b, rfl⟩ : ∃ b : ι → PInvertedNaturals p, a = b + Pi.single i (n i : PInvertedNaturals p) := by
      obtain ⟨b, hb⟩ := exists_exponent_eq_add_nat _ _ hi
      exact ⟨Function.update a i b, funext fun j => by by_cases h : j = i <;> simp [h, hb]⟩
    have d : deg (b + Pi.single i (n i : PInvertedNaturals p)) = deg b + n i := by
      simp only [deg, Pi.add_apply, Subsemiring.coe_add, Rat.cast_add, Finset.sum_add_distrib, add_right_inj]
      rw [Fintype.sum_eq_single i fun j h => by simp [h], Pi.single_eq_same]; exact Rat.cast_natCast (n i)
    have m : D.mon (b + Pi.single i (n i : PInvertedNaturals p)) = D.mon b * co D i ^ n i := by
      ext x
      simp only [mon, Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib, Pi.mul_apply]
      congr 1
      rw [Fintype.prod_eq_single i fun j h => by simp [h]]; simp [T_nat]
    rw [d, Real.rpow_add h0, Real.rpow_natCast] at h
    have B := (Bd.const (D := D) c).mul (.mon h0 b)
    refine ⟨fun j => if j = i then (fun _ => c) * D.mon b else 0, 0, fun j => ?_, .zero (by positivity),
      ((B.mul (hf i)).mono (by linarith)).ofEq (by simp [m]; ring)⟩
    dsimp only; split_ifs
    · refine B.mono ((le_div_iff₀ (by positivity)).2 (le_trans ?_ h))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le (Finset.single_le_sum (by simp) (by simp))) (by positivity)
    · exact .zero (by positivity)
  · refine ⟨0, _, fun _ => .zero (by positivity), ((Bd.const c).mul_int (mon_mem a)).mono ?_,
      (Bd.zero (by positivity)).ofEq (by simp)⟩
    refine (le_div_iff₀ (by positivity)).2 (le_trans ?_ h)
    gcongr
    rw [← Real.rpow_natCast, Nat.cast_sum]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (Finset.sum_le_sum fun i _ => (H i).le)

theorem div_step (ε : ℝ) (g : X → ℂ_[p]) (hε : 0 < ε) (h : Bd D ρ ε g) : ∃ (q : ι → X → ℂ_[p]) (s : X → ℂ_[p]),
    (∀ i, Bd D ρ (ε / ρ ^ ∑ i, n i) (q i)) ∧ Bd D 1 (ε / ρ ^ ∑ i, n i) s ∧ Bd D ρ (ε / 2) (g - ∑ i, q i * f i - s) := by
  choose q s hq hs hr using fun a => div_mon h0 h1 hf hε ((norm_le_iff_on h.1 h0 h1).1 h.2 a)
  have e2 := half_pos hε
  have S := isSeries_coeff h.1
  have F := eventually_cofinite.1 ((S.conv ρ h0 h1).eventually (ge_mem_nhds e2))
  have B a := (Bd.const (D := D) (D.coeff g a)).mul (.mon h0 a)
  have : Bd D ρ (ε / 2) (g - ∑ a ∈ F.toFinset, (fun _ => D.coeff g a) * D.mon a) :=
    ⟨sub_mem h.1 (sum_mem fun a _ => (B a).1), fun x hx => by
      rw [Pi.sub_apply, Finset.sum_apply]
      exact tail (S.sum x) _ e2.le fun a ha => ((B a).2 x hx).trans (by simpa using ha)⟩
  refine ⟨fun i => ∑ a ∈ F.toFinset, q a i, _, fun i => .sum _ (by positivity) (hq · i), .sum F.toFinset (by positivity) hs,
    (this.add (.sum F.toFinset e2.le hr)).ofEq ?_⟩
  simp only [Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]; ring

theorem divide (hε : 0 < ε) (h : Bd D ρ ε g) : ∃ s, Bd D 1 (ε / ρ ^ ∑ i, n i) s ∧ Within D ρ f (g - s) := by
  choose! q s hq hs hr using div_step h0 h1 hf
  obtain ⟨G, G0, G1⟩ : ∃ G : ℕ → X → ℂ_[p], G 0 = g ∧
      ∀ k, G (k + 1) = G k - ∑ i, q (ε / 2 ^ k) (G k) i * f i - s (ε / 2 ^ k) (G k) :=
    ⟨Nat.rec g fun k g => g - ∑ i, q (ε / 2 ^ k) g i * f i - s (ε / 2 ^ k) g, rfl, fun _ => rfl⟩
  have hG k : Bd D ρ (ε / 2 ^ k) (G k) := by
    induction k with
    | zero => simpa [G0]
    | succ k ih => rw [G1, pow_succ, ← div_div]; exact hr _ _ (by positivity) ih
  have B0 : 0 < ε / ρ ^ ∑ i, n i := by positivity
  obtain ⟨t, t0, ht⟩ := series B0.le fun k => (hs _ _ (by positivity) (hG k)).mono (div_right_comm _ _ _).le
  refine ⟨t, t0, _, B0, _, fun k i => (hq _ _ (by positivity) (hG k) i).mono (div_right_comm _ _ _).le,
    fun K => (((hG K).mono ?_).sub (ht K).res).ofEq ?_⟩
  · gcongr; exact le_div_self hε.le (by positivity) (pow_le_one₀ h0.le h1.le)
  · induction K with
    | zero => simp [G0]
    | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, G1]; linear_combination ih
end

theorem norm_of_bd (hP : D.IsSys P) (h : Bd D 1 ε u) (e : g - u ∈ D.ideal P) : ‖D.mul g (D.inv P)‖ ≤ ε := by
  have h0 := (norm_nonneg _).trans (h.all D.nonempty.some)
  by_contra! H
  obtain ⟨c, c0, c1⟩ := dense p h0 H
  have c2 := h0.trans_lt c0
  refine c1.not_ge ((hP.norm_le_iff (by simpa using add_mem (toHol e fun i => mem_hol (hP.1 i)) h.1) c).2
    ⟨c⁻¹ • u, mem_int.2 ⟨smul_mem_hol _ h.1, fun x => ?_⟩, by rwa [smul_inv_smul₀ (norm_pos_iff.1 c2)]⟩)
  rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ c2]; exact (h.all x).trans c0.le

variable (D) in
def Inside (ρ : ℝ) (P : ι → X → ℂ_[p]) : Prop :=
  ∃ C > 0, ∀ ε g, 0 < ε → Bd D ρ ε g → ∃ t, Bd D 1 (C * ε) t ∧ g - t ∈ D.ideal P

theorem inside_of_mon (h0 : 0 < ρ) (h1 : ρ < 1) (hP : D.IsSys P) {C : ℝ} (C0 : 0 < C)
    (h : ∀ b, ∃ t, Bd D 1 (C * ρ ^ deg b) t ∧ D.mon b - t ∈ D.ideal P) : Inside D ρ P := by
  have k (a : Pole p ι) b : ‖D.inv P (a.add b)‖ ≤ C * ρ ^ deg b := by
    obtain ⟨t, ht, e⟩ := h b
    have := M.norm_le_iff.1 (norm_of_bd hP ht e) a
    rw [(hasSum_mul (mon_mem b) _ a).unique (hasSum_single b fun c hc => by simp [coeff_mon, hc])] at this
    simpa [coeff_mon] using this
  refine ⟨2 * C, by positivity, fun ε g hε hg => ?_⟩
  have e0 := mul_pos C0 hε
  have : ‖D.mul g (D.inv P)‖ ≤ C * ε := M.norm_le_iff.2 fun a => by
    unfold Disc.mul M.ofFun
    split_ifs
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg e0.le fun b => (norm_mul_le_of_le le_rfl (k a b)).trans ?_
      rw [mul_left_comm]; gcongr; exact (norm_le_iff_on hg.1 h0 h1).1 hg.2 b
    · simpa using e0.le
  obtain ⟨c, c0, c1⟩ := dense p e0.le (b := 2 * C * ε) (by linarith)
  obtain ⟨r, hr, e⟩ := (hP.norm_le_iff hg.1 c).1 (this.trans c0.le)
  exact ⟨_, ((Bd.const c).mul_int hr).mono c1.le, e⟩

theorem inside_sq (h0 : 0 < ρ) (h1 : ρ < 1) (hP : D.IsSys P) {m : ι → ℕ} (m0 : ∀ i, 0 < m i)
    (h : ∀ i, Bd D 1 (ρ ^ m i) (co D i ^ m i - P i)) : Inside D ρ fun i => P i ^ 2 := by
  have (i : ι) (b : PInvertedNaturals p) : ∃ t : D.hol, Bd D 1 (ρ ^ (-2 * m i : ℝ) * ρ ^ ((b : ℚ) : ℝ)) t ∧
      D.var ⊤ i b - t ∈ holomorphicIdeal (D.ideal fun i => P i ^ 2) := by
    have m0 : (0 : ℝ) < m i := by exact_mod_cast m0 i
    have b0 : (0 : ℝ) ≤ (b : ℚ) := by exact_mod_cast PInvertedNaturals.nonneg b
    obtain ⟨k, k0, k1⟩ : ∃ k : ℕ, (k * m i : ℝ) ≤ (b : ℚ) ∧ (b : ℚ) < ((k + 1) * m i : ℝ) :=
      ⟨_, (le_div_iff₀ m0).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ m0).1 (Nat.lt_floor_add_one _)⟩
    obtain ⟨c, hc⟩ := exists_exponent_eq_add_nat b (k * m i) (by simpa using k0)
    have B j (hj : k ≤ j + 1) : Bd D 1 (ρ ^ (-2 * m i : ℝ) * ρ ^ ((b : ℚ) : ℝ)) ((co D i ^ m i - P i) ^ j) :=
      ((h i).pow j).mono (by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add h0]
        refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le ?_
        have : (k : ℝ) ≤ j + 1 := by exact_mod_cast hj
        push_cast; nlinarith)
    have B := ((((B (k - 1) (by omega)).mul_int (hP.1 i)).mul_int (natCast_mem _ k)).add (B k (by omega))).mul_int (T_mem i c)
    have := (holomorphicIdeal (D.ideal fun i => P i ^ 2)).mem_of_dvd
      (sq_dvd_add_pow_sub_sub (⟨_, mem_hol (hP.1 i)⟩ : D.hol) ⟨_, (h i).1⟩ k) (gen (F := fun i => P i ^ 2) i)
    refine ⟨⟨_, B.1⟩, B, mem_holomorphicIdeal.2 (ofEq (lmul (T_mem i c) (mem_holomorphicIdeal.1 this)) ?_)⟩
    ext x
    have : D.T x i b = D.T x i c * (co D i x ^ m i) ^ k := by rw [hc, AddChar.map_add_eq_mul, T_nat, pow_mul']
    simp [var, this]; ring
  choose t ht e using this
  refine inside_of_mon h0 h1 (hP.pow fun _ => 2) (C := ∏ i, ρ ^ (-2 * m i : ℝ)) (by positivity)
    fun b => ⟨(∏ i, t i (b i) : D.hol), ⟨Subtype.prop _, fun x _ => ?_⟩, ?_⟩
  · rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply, norm_prod, deg, Real.rpow_sum_of_pos h0, ← Finset.prod_mul_distrib]
    gcongr with i; exact (ht _ _).all x
  · refine ofEq (mem_holomorphicIdeal.1 (SModEq.sub_mem.1 (SModEq.prod (s := .univ) fun i _ => SModEq.sub_mem.2 (e i (b i))))) ?_
    ext x; simp [mon, var]

theorem Within.mem (h : Within D ρ f g) (hf : ∀ i, Bd D ρ 1 (f i)) (hP : D.IsSys P) (hI : Inside D ρ P) :
    g ∈ D.ideal f ⊔ D.ideal P := by
  obtain ⟨B, B0, q, hq, hg⟩ := h
  obtain ⟨C, C0, hC⟩ := hI
  choose r hr e using fun k i => hC _ _ (by positivity) (hq k i)
  have CB := mul_pos C0 B0
  choose t t0 ht using fun i => series CB.le fun k => (hr k i).mono (mul_div_assoc _ _ _).ge
  have tf : ∑ i, t i * f i ∈ D.ideal f := sum_mem fun i _ => lmul (t0 i).1 (gen i)
  refine Submodule.mem_sup.2 ⟨_, tf, g - ∑ i, t i * f i, ?_, by ring⟩
  obtain ⟨_, -, h⟩ := (hP.norm_le_iff (g := g - ∑ i, t i * f i)
    (sub_mem (by simpa using (hg 0).1) (toHol tf fun i => (hf i).1)) 0).1 (by
      rw [norm_zero]
      refine ge_of_tendsto' (halves (C * (B + C * B))) fun K => ?_
      obtain ⟨y, hy, ey⟩ := hC ((B + C * B) / 2 ^ K) _ (by positivity) (((hg K).mono (by gcongr; linarith)).sub
        (.sum .univ (by positivity) fun i => ((ht i K).res.mul (hf i)).mono (by rw [mul_one]; gcongr; linarith)))
      rw [mul_div_assoc]
      refine norm_of_bd hP hy (ofEq (add_mem ey (sum_mem (t := .range K) fun k _ => sum_mem (t := .univ) fun i _ =>
        ofEq (lmul (hf i).1 (e k i)) (mul_comm _ _))) ?_)
      simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := (.univ : Finset ι))]; ring)
  simpa using h

theorem Within.vanish (h : Within D ρ f g) {x : X} (hx : D.rad x ≤ ρ) (hf : ∀ i, f i x = 0) : g x = 0 := by
  obtain ⟨B, -, q, -, hg⟩ := h
  exact norm_le_zero_iff.1 (ge_of_tendsto' (halves B) fun K => by simpa [hf] using (hg K).2 x hx)

theorem prepare {n : ι → ℕ} (h0 : 0 < ρ) (h1 : ρ < 1) (n0 : ∀ i, 0 < n i)
    (hf : ∀ i, Bd D ρ (ρ ^ n i / 2) (co D i ^ n i - f i)) : ∃ P, D.IsSys P ∧
    (∀ i, P i ∈ D.ideal f ⊔ D.ideal fun i => P i ^ 2) ∧ ∀ x, D.rad x ≤ ρ → (∀ i, f i x = 0) → ∀ i, P i x = 0 := by
  obtain ⟨l, l0, hl⟩ := ((eventually_gt_atTop 0).and ((halves 1).eventually (ge_mem_nhds (pow_pos h0 (∑ i, n i))))).exists
  choose s hs hw using fun i => divide h0 h1 hf (by positivity) ((hf i).pow l)
  have m0 i := Nat.mul_pos (n0 i) l0
  replace hs i : Bd D 1 (ρ ^ (n i * l)) (s i) := (hs i).mono (by
    rw [div_le_iff₀ (by positivity), div_pow, pow_mul, ← mul_one_div]; gcongr)
  have s1 i := (hs i).mono (pow_le_of_le_one h0.le h1.le (m0 i).ne')
  have ci i (k : ℕ) : co D i ^ k ∈ D.int := pow_mem (T_mem i 1) k
  have hP : D.IsSys fun i => co D i ^ (n i * l) - s i := by
    refine ⟨fun i => sub_mem (ci _ _) (mem_int.2 ⟨(hs i).1, ((s1 i).mono h1.le).all⟩), ρ, h1,
      ⟨fun i => (n i * l : ℕ), fun i => Nat.cast_pos.2 (m0 i)⟩, 1, h0.le, fun i j => ?_, fun i x => ?_⟩
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · simp only [pows, T_nat]; simpa using (s1 i).all x
  have d i : co D i ^ (n i * l) - (co D i ^ n i - f i) ^ l ∈ D.ideal f := by
    rw [pow_mul]
    exact (holomorphicIdeal (D.ideal f)).mem_of_dvd (sub_dvd_pow_sub_pow (⟨_, mem_hol (ci i (n i))⟩ : D.hol) ⟨_, (hf i).1⟩ l)
      (mem_holomorphicIdeal.2 (ofEq (gen i) (sub_sub_cancel _ _)))
  have f1 i : Bd D ρ 1 (f i) := (Bd.sub ⟨mem_hol (ci i (n i)), fun x _ => (mem_int.1 (ci _ _)).2 x⟩
    ((hf i).mono (by linarith [pow_le_one₀ (n := n i) h0.le h1.le]))).ofEq (by ring)
  refine ⟨_, hP, fun i => ofEq (add_mem (Submodule.mem_sup_left (d i))
    ((hw i).mem f1 (hP.pow fun _ => 2) (inside_sq h0 h1 hP m0 (by simpa using hs)))) (by ring), fun x hx z i => ?_⟩
  exact sub_eq_zero.2 ((sub_eq_zero.1 (vanish (d i) z)).trans (sub_eq_zero.1 ((hw i).vanish hx z)))

theorem gap (hv : D.IsZeros f v) {S : Set V} (hS : IsCompact S) : ∃ ρ ρ' : ℝ, 0 < ρ ∧ ρ < ρ' ∧ ρ' < 1 ∧
    (∀ a ∈ S, D.rad (v a) ≤ ρ) ∧ ∀ a, D.rad (v a) ≤ ρ' → D.rad (v a) ≤ ρ := by
  have c := continuous_pi fun i => hv.cont i 1
  obtain ⟨r, r1, hr⟩ : ∃ r < 1, ∀ a ∈ S, D.rad (v a) ≤ r :=
    hS.exists_forall_le' (α := ℝᵒᵈ) c.norm.continuousOn fun a _ => D.rad_lt (v a)
  obtain ⟨ρ, h, h1⟩ := exists_between (max_lt r1 one_pos)
  rw [max_lt_iff] at h
  obtain ⟨r', h2, h3⟩ := exists_between h1
  obtain ⟨b, b0, hb⟩ := ((hv.proper r' h3).diff ((IsUltrametricDist.isOpen_closedBall 0 h.2.ne').preimage c)).exists_forall_le'
    c.norm.continuousOn (a := ρ) fun a ha => not_le.1 fun h => ha.2 (mem_closedBall_zero_iff.2 h)
  obtain ⟨ρ', h4, h5⟩ := exists_between (lt_min h2 b0)
  rw [lt_min_iff] at h5
  refine ⟨ρ, ρ', h.2, h4, h5.1.trans h3, fun a ha => (hr a ha).trans h.1.le, fun a ha => ?_⟩
  by_contra H
  exact h5.2.not_ge ((hb a ⟨ha.trans h5.1.le, fun h => H (mem_closedBall_zero_iff.1 h)⟩).trans ha)

theorem nakayama {A W : Type} [CommRing A] [AddCommGroup W] {_ : Module A W} (N : Submodule A W) (I : Ideal A)
    (P : ι → W) (a : ι → A) (ha : ∀ i, a i ∈ I) (h : ∀ i, P i ∈ N ⊔ .span A (.range fun i => a i • P i)) :
    ∃ r, r - 1 ∈ I ∧ ∀ i, r • P i ∈ N := by
  have m i : P i ∈ Submodule.span A (.range P) := Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨r, r1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := N)
    (Submodule.fg_span (Set.finite_range P)) le_rfl (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      sup_le_sup_left (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.smul_mem_smul (ha j) (m j))) N (h i)))
  exact ⟨r, r1, fun i => hr (Submodule.smul_mem_pointwise_smul _ r _ (m i))⟩

theorem cut (hv : D.IsZeros f v) {S : Set V} (hS : IsCompact S) : ∃ P h, D.IsSys P ∧ h - 1 ∈ D.ideal P ∧
    (∀ i, h * P i ∈ D.ideal f) ∧ ∀ a ∈ S, ∀ i, P i (v a) = 0 := by
  obtain ⟨ρ, ρ', h0, h, h1, hS, hg⟩ := gap hv hS
  obtain ⟨c, c1, c2⟩ := dense p h0.le h
  have c0 := h0.trans c1
  have (i : ι) : ∃ n > 0, ∃ u ∈ D.ideal f, Bd D ‖c‖ (‖c‖ ^ n / 2) (co D i ^ n - u) := by
    obtain ⟨n, u, hu, -, H⟩ := pow_near hv hv.mem (smul_mem_hol c⁻¹ (co_mem i)) c2 h1 (half_pos c0) fun a ha _ => by
      rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_lt_one₀ c0]
      exact ((le_rad _ i).trans (hg a ha)).trans_lt c1
    rw [sup_idem] at hu
    have B : Bd D ‖c‖ (‖c‖ / 2) ((c⁻¹ • co D i) ^ n - u) := ⟨sub_mem (pow_mem (smul_mem_hol _ (co_mem i)) n) (toHol hu hv.mem), H⟩
    refine ⟨n + 1, n.succ_pos, _, lmul (co_mem i) (lmul (cmem (c ^ n)) hu),
      ((((Bd.const (c ^ n)).mul B).mul_int (u := co D i) (T_mem i 1)).mono (by rw [norm_pow, pow_succ, mul_div_assoc])).ofEq ?_⟩
    have := norm_pos_iff.1 c0
    ext x; simp [mul_pow]; field_simp; ring
  choose n n0 u hu hb using this
  obtain ⟨P, hP, hm, hz⟩ := prepare c0 (c2.trans h1) n0 hb
  simp only [sq] at hm
  obtain ⟨r, r1, hr⟩ := nakayama (D.ideal u) (holomorphicIdeal (D.ideal P)) P (fun i => ⟨_, mem_hol (hP.1 i)⟩) (fun i => mem_holomorphicIdeal.2 (gen i)) hm
  exact ⟨P, r, hP, r1, fun i => incl (hr i) hu,
    fun a ha => hz _ ((hS a ha).trans c1.le) fun i => vanish (hu i) (hv.zero · a)⟩

end ReciprocityFractions
end ArtinSoluble.C.Rec.Disc
