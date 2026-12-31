import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.CyclotomicCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

open PadicHodge PadicHodge.G SemistableCompatibility.PXiAdicSmallness SemistableCompatibility.CyclotomicTwistedAction₂ Filter

noncomputable section
namespace ArtinAllFieldsProofs.BdRAlmostInvariants

variable {p : ℕ} [Fact p.Prime]

def ip (p : ℕ) [Fact p.Prime] : BdRPlus p := ↑((G.isUnit_p_bdRPlus (p := p)).unit⁻¹)

theorem invPrime_mul_prime : ip p * (p : BdRPlus p) = 1 := by simp [ip]
theorem invPrime_pow_mul_prime_pow (n : ℕ) : ip p ^ n * (p : BdRPlus p) ^ n = 1 := by rw [← mul_pow, invPrime_mul_prime, one_pow]
theorem galois_invPrime (g : Γ p) : σDp g (ip p) = ip p := by
  refine (G.isUnit_p_bdRPlus (p := p)).mul_right_cancel ?_
  rw [invPrime_mul_prime, ← map_natCast (σDp g) p, ← map_mul, invPrime_mul_prime, map_one]

theorem coefficientMap_natCast_prime : fD p (p : Qp p) = (p : BdRPlus p) := map_natCast _ _

theorem norm_natCast_prime_padicComplex₃ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']; exact Padic.norm_p

theorem sep (κ : ℕ) : ∀ x : BdRPlus p, (∀ m, MemPowAinfAddFiltration κ m x) → xiBdRPlus p ^ κ ∣ x := by
  induction κ with
  | zero => intro x _; simp
  | succ κ ih =>
    intro x hx
    have hth : thD p x = 0 := by
      by_contra h0
      have hpos : (0 : ℝ) < ‖thD p x‖ := norm_pos_iff.2 h0
      have hq1 : ‖(p : ℂ_[p])‖ < 1 := by
        rw [norm_natCast_prime_padicComplex₃]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hq1
      obtain ⟨r, hr⟩ := theta_eq_prime_pow_mul_of_smallModXi (hx m)
      refine absurd hm (not_lt.2 ?_)
      rw [hr, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r).2)
    obtain ⟨z, rfl⟩ := (thetaBdR_eq_zero_iff_xi_dvd _).1 hth
    obtain ⟨w, hw⟩ := ih z fun m => smallModXi_of_xi_mul (hx m)
    exact ⟨w, by rw [hw]; ring⟩

theorem small_of_xi_pow_dvd {κ m : ℕ} {x : BdRPlus p} (h : xiBdRPlus p ^ κ ∣ x) : MemPowAinfAddFiltration κ m x := by
  obtain ⟨d, rfl⟩ := h; exact sm_xB_pow_mul d

theorem complete {κ : ℕ} {X : ℕ → BdRPlus p} (h : ∀ n, MemPowAinfAddFiltration κ n (X (n + 1) - X n)) :
    ∃ L, ∀ n, MemPowAinfAddFiltration κ n (X n - L) := by
  choose r d e using h
  let s : ℕ → Ainf p := fun n => ∑ i ∈ Finset.range n, (p : Ainf p) ^ i * r i
  have hX : ∀ n, ∃ D, X n = X 0 + aD p (s n) + xiBdRPlus p ^ κ * D := by
    intro n; induction n with
    | zero => exact ⟨0, by simp [s]⟩
    | succ n ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨D + d n, ?_⟩
      have := e n
      simp only [s, Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast]
      simp only [s] at hD
      linear_combination this + hD
  have hc : ∀ {a b : ℕ}, a ≤ b → s a ≡ s b [SMOD (Ideal.span {(p : Ainf p)} ^ a • ⊤ : Submodule (Ainf p) (Ainf p))] := by
    intro a b hab
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_sub_comm]
    rw [show s b - s a = ∑ i ∈ Finset.Ico a b, (p : Ainf p) ^ i * r i from (Finset.sum_Ico_eq_sub _ hab).symm]
    exact Finset.dvd_sum fun i hi => Dvd.dvd.mul_right (pow_dvd_pow _ (Finset.mem_Ico.1 hi).1) _
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {(p : Ainf p)}) (Ainf p)) hc
  refine ⟨X 0 + aD p L, fun n => ?_⟩
  obtain ⟨D, hD⟩ := hX n
  have := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨q, hq⟩ := this
  refine ⟨q, D, ?_⟩
  have h2 := congrArg (aD p) hq
  simp only [map_sub, map_mul, map_pow, map_natCast] at h2
  linear_combination hD + h2

theorem diag {κ : ℕ} {X : ℕ → BdRPlus p}
    (h : ∀ m, ∃ T : Finset (BdRPlus p), ∀ᶠ n in atTop, ∃ t ∈ T, MemPowAinfAddFiltration κ m (X n - t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, ∀ m, ∀ᶠ n in atTop, MemPowAinfAddFiltration κ m (X (φ n) - L) := by
  classical
  have step : ∀ (m : ℕ) (S : Set ℕ), S.Infinite →
      ∃ S' ⊆ S, S'.Infinite ∧ ∀ a ∈ S', ∀ b ∈ S', MemPowAinfAddFiltration κ m (X a - X b) := by
    intro m S hS
    obtain ⟨T, hT⟩ := h m
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hT
    by_contra hne
    push_neg at hne
    refine hS (((Set.finite_le_nat N).union (T.finite_toSet.biUnion fun t _ =>
      (?_ : {n ∈ S | MemPowAinfAddFiltration κ m (X n - t)}.Finite))).subset fun n hn => ?_)
    · by_contra hi
      obtain ⟨a, ha, b, hb, hab⟩ := hne _ (Set.sep_subset _ _) hi
      exact hab (by simpa using smallModXi_sub ha.2 hb.2)
    · rcases le_total n N with hle | hle
      · exact Or.inl hle
      · obtain ⟨t, ht, hst⟩ := hN n hle
        exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ht) ⟨hn, hst⟩)
  choose f hf1 hf2 hf3 using step
  let S : ℕ → {S : Set ℕ // S.Infinite} := fun n =>
    n.rec ⟨Set.univ, Set.infinite_univ⟩ fun m ih => ⟨f m ih.1 ih.2, hf2 m ih.1 ih.2⟩
  have anti : Antitone fun n => (S n).1 := antitone_nat_of_succ_le fun n => hf1 n _ _
  choose g hg1 hg2 using fun (n N : ℕ) => (S (n + 1)).2.exists_gt N
  let φ : ℕ → ℕ := fun n => n.rec (g 0 0) fun m prev => g (m + 1) prev
  have hmem : ∀ n, φ n ∈ (S (n + 1)).1 := fun n => by
    cases n with
    | zero => exact hg1 _ _
    | succ n => exact hg1 _ _
  have cau : ∀ m n, m ≤ n → MemPowAinfAddFiltration κ m (X (φ n) - X (φ m)) := fun m n hmn =>
    hf3 m _ _ _ (anti (Nat.succ_le_succ hmn) (hmem n)) _ (hmem m)
  obtain ⟨L, hL⟩ := complete (X := fun n => X (φ n)) fun n => cau n (n + 1) (Nat.le_succ n)
  exact ⟨φ, strictMono_nat_of_lt_succ fun n => hg2 _ _, L, fun m =>
    Filter.eventually_atTop.2 ⟨m, fun n hn => smallModXi_mono (hL n) hn⟩⟩

theorem exists_bdd (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (κ : ℕ) :
    ∃ c, ∀ a : Qp p, a ∈ K → ‖a‖ ≤ 1 → MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ c * fD p a) := by
  classical
  have := W.fin_OE K
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := OE K)
  choose c hc using fun a : OE K => exists_smallModXi_prime_pow_mul κ (fD p (a : Qp p))
  refine ⟨G.sup c, fun a ha h1 => ?_⟩
  suffices ∀ x : OE K, MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ G.sup c * fD p (x : Qp p)) from this ⟨a, ha, h1⟩
  intro x
  have hx : x ∈ Submodule.span ℤ_[p] (G : Set (OE K)) := hG ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := c) (Finset.mem_coe.1 hy))
    rw [he, pow_add, mul_right_comm, mul_comm]
    exact smallModXi_mono (smallModXi_prime_pow_mul e (hc y)) (Nat.zero_le _)
  | zero => simp [smallModXi_zero]
  | add y z _ _ hy hz =>
    simp only [Subalgebra.coe_add, map_add, mul_add]; exact smallModXi_add hy hz
  | smul r y _ hy =>
    rw [Subalgebra.coe_smul, Algebra.smul_def, map_mul, algClosureToBdRPlus_padicInt, mul_left_comm]
    exact smallModXi_mul (smallModXi_ainf _) hy

theorem small {K : PadicCoeffField p} {κ c : ℕ} (hc : ∀ a : Qp p, a ∈ K → ‖a‖ ≤ 1 → MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ c * fD p a))
    {a : Qp p} (ha : a ∈ K) {m : ℕ} (h : ‖a‖ ≤ ‖(p : Qp p)‖ ^ m) : MemPowAinfAddFiltration κ m ((p : BdRPlus p) ^ c * fD p a) := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hb : a / (p : Qp p) ^ m ∈ K := div_mem ha (pow_mem (natCast_mem K p) m)
  have hn : ‖a / (p : Qp p) ^ m‖ ≤ 1 := by
    rw [norm_div, norm_pow]; exact (div_le_one (pow_pos (norm_pos_iff.2 hp) m)).2 h
  have := smallModXi_prime_pow_mul m (hc _ hb hn)
  rw [Nat.zero_add] at this
  convert this using 1
  have e : a = (p : Qp p) ^ m * (a / (p : Qp p) ^ m) := by rw [mul_div_cancel₀ _ (pow_ne_zero m hp)]
  conv_lhs => rw [e, map_mul, map_pow, coefficientMap_natCast_prime]
  ring

end ArtinAllFieldsProofs.BdRAlmostInvariants
