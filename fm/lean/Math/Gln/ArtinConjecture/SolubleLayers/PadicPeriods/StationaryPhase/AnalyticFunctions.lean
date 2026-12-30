import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}

variable (L) in
def Dom (U : Set (d → L.X)) : Prop := ∀ i, ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ x ∈ U, a ≤ ‖x i‖ ∧ ‖x i‖ ≤ b

variable (L) in
inductive IsLaurentAnalyticOn (τ : Teich p T R) (S : Set d) (U : Set (d → L.X)) : ((d → L.X) → R) → Prop
  | term (r : R) (α : d → IntAwayPrime p) : (∀ i ∉ S, 0 ≤ α i) → IsLaurentAnalyticOn τ S U fun x => r * τ.tm (L.mono x α)
  | add {F G} : IsLaurentAnalyticOn τ S U F → IsLaurentAnalyticOn τ S U G → IsLaurentAnalyticOn τ S U fun x => F x + G x
  | lim {F} (G : ℝ → (d → L.X) → R) : (∀ δ > 0, IsLaurentAnalyticOn τ S U (G δ)) → (∀ δ > 0, ∀ x ∈ U, ‖F x - G δ x‖ ≤ δ) → IsLaurentAnalyticOn τ S U F

variable {S S' : Set d} {U U' : Set (d → L.X)} {F G : (d → L.X) → R}

theorem Dom.ne (hU : L.Dom U) {x} (hx : x ∈ U) (i : d) : L.c (x i) ≠ 0 := by
  obtain ⟨a, b, ha, -, h⟩ := hU i
  rw [← norm_pos_iff, norm_c]; exact ha.trans_le (h x hx).1

theorem Dom.union (h : L.Dom U) (h' : L.Dom U') : L.Dom (U ∪ U') := fun i => by
  obtain ⟨a, b, ha, hb, h⟩ := h i
  obtain ⟨a', b', ha', hb', h'⟩ := h' i
  refine ⟨min a a', max b b', lt_min ha ha', max_lt hb hb', ?_⟩
  rintro x (hx | hx)
  · simp [h x hx]
  · simp [h' x hx]

namespace IsLaurentAnalyticOn
theorem approx {ι : Type} {l : Filter ι} [l.NeBot] {e : ι → ℝ} (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ n in l, ∃ G, L.IsLaurentAnalyticOn τ S U G ∧ ∀ x ∈ U, ‖F x - G x‖ ≤ e n) : L.IsLaurentAnalyticOn τ S U F := by
  have : ∀ δ > 0, ∃ G, L.IsLaurentAnalyticOn τ S U G ∧ ∀ x ∈ U, ‖F x - G x‖ ≤ δ := fun δ hδ => by
    obtain ⟨n, ⟨G, a, b⟩, c⟩ := (h.and (he.eventually (ge_mem_nhds hδ))).exists
    exact ⟨G, a, fun x hx => (b x hx).trans c⟩
  choose! G a b using this
  exact .lim G a b

theorem close (M : ℝ) (h : ∀ δ > 0, ∃ G, L.IsLaurentAnalyticOn τ S U G ∧ ∀ x ∈ U, ‖F x - G x‖ ≤ M * δ) : L.IsLaurentAnalyticOn τ S U F :=
  approx (l := 𝓝[>] (0 : ℝ)) (((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall h)

theorem geom (M : ℝ) {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1)
    (h : ∀ n : ℕ, ∃ G, L.IsLaurentAnalyticOn τ S U G ∧ ∀ x ∈ U, ‖F x - G x‖ ≤ M * c ^ n) : L.IsLaurentAnalyticOn τ S U F :=
  approx (l := atTop) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M) (.of_forall h)

theorem congr (h : L.IsLaurentAnalyticOn τ S U F) (e : ∀ x ∈ U, G x = F x) : L.IsLaurentAnalyticOn τ S U G :=
  close 0 fun _ _ => ⟨F, h, fun x hx => by simp [e x hx]⟩

theorem const (r : R) : L.IsLaurentAnalyticOn τ S U fun _ => r := (term r 0 (by simp)).congr (by simp [LT.mono])

theorem monomial (α : d → IntAwayPrime p) (h : ∀ i ∉ S, 0 ≤ α i) : L.IsLaurentAnalyticOn τ S U fun x => τ.tm (L.mono x α) :=
  (term 1 α h).congr (by simp)

theorem mono (h : L.IsLaurentAnalyticOn τ S U F) (hS : S ⊆ S') (hU : U' ⊆ U) : L.IsLaurentAnalyticOn τ S' U' F := by
  induction h with
  | term r α h => exact term r α fun i hi => h i fun c => hi (hS c)
  | add _ _ a b => exact a.add b
  | lim G _ h ih => exact lim G ih fun δ hδ x hx => h δ hδ x (hU hx)

theorem any (h : L.IsLaurentAnalyticOn τ ∅ U F) : L.IsLaurentAnalyticOn τ S U F := h.mono (by simp) subset_rfl
theorem univ (h : L.IsLaurentAnalyticOn τ S U F) : L.IsLaurentAnalyticOn τ .univ U F := h.mono (by simp) subset_rfl

theorem sum {ι : Type} (s : Finset ι) {F : ι → (d → L.X) → R} (h : ∀ i ∈ s, L.IsLaurentAnalyticOn τ S U (F i)) :
    L.IsLaurentAnalyticOn τ S U fun x => ∑ i ∈ s, F i x :=
  (Finset.sum_induction F (L.IsLaurentAnalyticOn τ S U) (fun _ _ => add) (const 0) h).congr (by simp)

theorem _root_.ArtinSoluble.P.Phase.summable_of_le {V ι : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [CompleteSpace V]
    {x : ι → V} {b : ι → ℝ} (hb : Tendsto b cofinite (𝓝 0)) (h : ∀ i, ‖x i‖ ≤ b i) : Summable x :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm h hb)

theorem _root_.ArtinSoluble.P.Phase.tail_le {V ι : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [CompleteSpace V]
    {b : ι → ℝ} (hb : Tendsto b cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : Finset ι in atTop, ∀ x : ι → V, (∀ i, ‖x i‖ ≤ b i) → ‖∑' i, x i - ∑ i ∈ s, x i‖ ≤ δ := by
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 (hb.eventually (ge_mem_nhds hδ))).toFinset] with s hs x h
  rw [← (summable_of_le hb h).sum_add_tsum_compl (s := s), add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hδ.le fun i => (h i).trans ?_
  by_contra c
  exact i.2 (hs (by simpa using c))

theorem tsum [CompleteSpace R] {ι : Type} {F : ι → (d → L.X) → R} (h : ∀ i, L.IsLaurentAnalyticOn τ S U (F i)) {b : ι → ℝ}
    (hb : Tendsto b cofinite (𝓝 0)) (hF : ∀ x ∈ U, ∀ i, ‖F i x‖ ≤ b i) : L.IsLaurentAnalyticOn τ S U fun x => ∑' i, F i x :=
  close 1 fun δ hδ => by
    obtain ⟨s, hs⟩ := (tail_le (V := R) hb hδ).exists
    exact ⟨_, sum s fun i _ => h i, fun x hx => by simpa using hs _ (hF x hx)⟩

variable (hU : L.Dom U)
include hU

theorem bdd (h : L.IsLaurentAnalyticOn τ S U F) : ∃ M, ∀ x ∈ U, ‖F x‖ ≤ M := by
  induction h with
  | term r α _ =>
    choose a b ha _ h using hU
    refine ⟨‖r‖ * (∏ i, max 1 (a i ^ ((α i : ℚ) : ℝ))) ^ τ.e, fun x hx => norm_mul_le_of_le le_rfl ?_⟩
    rw [τ.normTeichmuller₂, LT.mono, norm_mon]
    have := τ.e_pos
    gcongr with i
    rw [norm_c]
    rcases le_total 0 ((α i : ℚ) : ℝ) with k | k
    · exact le_max_of_le_left (Real.rpow_le_one (norm_nonneg _) (L.norm_lt _).le k)
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_nonpos (ha i) (h i x hx).1 k)
  | add _ _ a b =>
    obtain ⟨⟨M, a⟩, N, b⟩ := And.intro a b
    exact ⟨max M N, fun x hx => norm_add_le_of_le_ultrametric₄ (by simp [a x hx]) (by simp [b x hx])⟩
  | lim G _ h ih =>
    obtain ⟨M, a⟩ := ih 1 one_pos
    exact ⟨max 1 M, fun x hx => nle (le_max_of_le_left (h 1 one_pos x hx)) (by simp [a x hx])⟩

theorem mul (hF : L.IsLaurentAnalyticOn τ S U F) (hG : L.IsLaurentAnalyticOn τ S U G) : L.IsLaurentAnalyticOn τ S U fun x => F x * G x := by
  have key {F G} (hF : L.IsLaurentAnalyticOn τ S U F) (hG : L.IsLaurentAnalyticOn τ S U G)
      (h : ∀ r α, (∀ i ∉ S, 0 ≤ α i) → L.IsLaurentAnalyticOn τ S U fun x => r * τ.tm (L.mono x α) * F x) :
      L.IsLaurentAnalyticOn τ S U fun x => F x * G x := by
    induction hG with
    | term r α k => exact (h r α k).congr fun _ _ => mul_comm _ _
    | add _ _ a b => exact (a.add b).congr fun _ _ => mul_add _ _ _
    | lim G _ k ih =>
      obtain ⟨M, hM⟩ := hF.bdd hU
      exact close M fun δ hδ => ⟨_, ih δ hδ, fun x hx => by
        rw [← mul_sub]; exact norm_mul_le_of_le (hM x hx) (k δ hδ x hx)⟩
  refine key hF hG fun r α a => key (term r α a) hF fun s β b =>
    (term (r * s) (α + β) fun i hi => add_nonneg (a i hi) (b i hi)).congr fun x hx => ?_
  simp only [LT.mono, mon_add (hU.ne hx), map_mul]; ring

theorem sub (hF : L.IsLaurentAnalyticOn τ S U F) (hG : L.IsLaurentAnalyticOn τ S U G) : L.IsLaurentAnalyticOn τ S U fun x => F x - G x :=
  (hF.add ((const (-1)).mul hU hG)).congr fun _ _ => by ring

theorem prod {ι : Type} (s : Finset ι) {F : ι → (d → L.X) → R} (h : ∀ i ∈ s, L.IsLaurentAnalyticOn τ S U (F i)) :
    L.IsLaurentAnalyticOn τ S U fun x => ∏ i ∈ s, F i x :=
  (Finset.prod_induction F (L.IsLaurentAnalyticOn τ S U) (fun _ _ => mul hU) (const 1) h).congr (by simp)

theorem pow (hF : L.IsLaurentAnalyticOn τ S U F) (n : ℕ) : L.IsLaurentAnalyticOn τ S U fun x => F x ^ n :=
  (prod hU (.range n) fun _ _ => hF).congr (by simp)

theorem eval {ι : Type} {F : (d → L.X) → ι → R} (h : ∀ i, L.IsLaurentAnalyticOn τ S U (F · i)) (P : MvPolynomial ι R) :
    L.IsLaurentAnalyticOn τ S U fun x => P.eval (F x) := by
  simp only [MvPolynomial.eval_eq]
  exact sum _ fun _ _ => (const _).mul hU (prod hU _ fun i _ => (h i).pow hU _)

theorem inv {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Teich p T K} {F G : (d → L.X) → K}
    (hF : L.IsLaurentAnalyticOn τ S U F) (hG : L.IsLaurentAnalyticOn τ S U G) {c : ℝ} (h1 : c < 1) (h : ∀ x ∈ U, ‖F x * G x - 1‖ ≤ c) :
    L.IsLaurentAnalyticOn τ S U fun x => (F x)⁻¹ := by
  obtain ⟨M, hM⟩ := hG.bdd hU
  refine geom M (le_max_right c 0) (max_lt h1 one_pos) fun n =>
    ⟨_, hG.mul hU (sum (.range n) fun i _ => ((const 1).sub hU (hF.mul hU hG)).pow hU i), fun x hx => ?_⟩
  have e := none ((h x hx).trans_lt h1)
  have h0 : F x ≠ 0 := fun k => by simp [k] at e
  rw [show (F x)⁻¹ - G x * ∑ i ∈ .range n, (1 - F x * G x) ^ i = (F x)⁻¹ * (1 - F x * G x) ^ n by
    field_simp; linear_combination geom_sum_mul (1 - F x * G x) n]
  refine norm_mul_le_of_le ?_ ?_
  · rw [norm_mul] at e; rw [norm_inv, inv_eq_of_mul_eq_one_right e]; exact hM x hx
  · rw [norm_pow, norm_sub_rev]; gcongr; simp [h x hx]

omit hU in
theorem frobenius_zpow_comp {F : (d → L.X) → T} (h : L.IsLaurentAnalyticOn (.id p T) S U F) (l : ℤ) : L.IsLaurentAnalyticOn (.id p T) S U fun x => frobeniusZPow p l (F x) := by
  induction h with
  | term r α h =>
    exact (term (Phase.frobeniusZPow p l r) (fun i => ppow p l * α i) fun i hi => mul_nonneg (ppow_pos l).le (h i hi)).congr
      (by simp [LT.mono, mon, frobeniusIterate_fractionalPow])
  | add _ _ a b => exact (a.add b).congr (by simp)
  | lim G _ h ih =>
    refine close 1 fun δ hδ => ⟨_, ih (δ ^ ((p : ℝ) ^ l)⁻¹) (by positivity), fun x hx => ?_⟩
    rw [← map_sub, norm_frobeniusIterate, one_mul, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hδ.le (zpow_pos pR0 l)]
    exact h _ (by positivity) x hx

theorem scale {F G : (d → L.X) → T} (h : L.IsLaurentAnalyticOn (.id p T) S U F) (k : L.IsLaurentAnalyticOn (.id p T) S U G) :
    ∃ c : T, c ≠ 0 ∧ ∀ x ∈ U, ‖c * F x‖ ≤ 1 ∧ ‖c * G x‖ ≤ 1 := by
  obtain ⟨⟨M, a⟩, N, b⟩ := And.intro (h.bdd hU) (k.bdd hU)
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one L.ξ_pos.le (L.norm_lt _)).mul_const (max M N)).eventually
    (ge_mem_nhds (show 0 * max M N < 1 by simp))).exists
  exact ⟨L.c L.ξ ^ n, pow_ne_zero _ (norm_pos_iff.1 (by rw [norm_c]; exact L.ξ_pos)), fun x hx =>
    ⟨(norm_mul_le_of_le (by simp) (by simp [a x hx])).trans hn, (norm_mul_le_of_le (by simp) (by simp [b x hx])).trans hn⟩⟩

theorem tm {F : (d → L.X) → T} (h : L.IsLaurentAnalyticOn (.id p T) S U F) : L.IsLaurentAnalyticOn τ S U fun x => τ.tm (F x) := by
  have un {F : (d → L.X) → T} {c : T} (hc : c ≠ 0) (h : L.IsLaurentAnalyticOn τ S U fun x => τ.tm (c * F x)) :
      L.IsLaurentAnalyticOn τ S U fun x => τ.tm (F x) :=
    ((const (τ.tm c⁻¹)).mul hU h).congr fun x _ => by rw [← map_mul, inv_mul_cancel_left₀ hc]
  have sc {F : (d → L.X) → T} (c : T) (h : L.IsLaurentAnalyticOn τ S U fun x => τ.tm (F x)) : L.IsLaurentAnalyticOn τ S U fun x => τ.tm (c * F x) :=
    ((const (τ.tm c)).mul hU h).congr (by simp)
  suffices ∀ l, L.IsLaurentAnalyticOn τ S U fun x => τ.tm (Phase.frobeniusZPow p l (F x)) from this 0
  induction h with
  | term r α h =>
    exact fun l => (term (τ.tm (Phase.frobeniusZPow p l r)) (fun i => ppow p l * α i)
      fun i hi => mul_nonneg (ppow_pos l).le (h i hi)).congr (by simp [LT.mono, mon, frobeniusIterate_fractionalPow])
  | @add F G hF hG a b =>
    intro l
    obtain ⟨c, hc, k⟩ := scale hU (hF.frobenius_zpow_comp l) (hG.frobenius_zpow_comp l)
    refine un hc (geom 1 τ.ε_pos.le τ.ε_lt fun n => ⟨_, ((sc (Phase.frobeniusZPow p (-n) c) (a (-n + l))).add
      (sc (Phase.frobeniusZPow p (-n) c) (b (-n + l)))).pow hU (p ^ n), fun x hx => ?_⟩)
    have le {u : T} (h : ‖u‖ ≤ 1) : ‖Phase.frobeniusZPow p (-n) u‖ ≤ 1 := by
      rw [norm_frobeniusIterate]; exact Real.rpow_le_one (norm_nonneg _) h (by positivity)
    have u := le (k x hx).1
    have v := le (k x hx).2
    have := τ.pow_sub (τ.le_one (norm_add_le_of_le_ultrametric₄ u v)) (norm_add_le_of_le_ultrametric₄ (τ.le_one u) (τ.le_one v)) (τ.add' u v) n
    rw [← map_pow, ← map_add, frobenius_pow_prime_pow] at this
    simpa [mul_add] using this
  | @lim F G hG h ih =>
    intro l
    have hF := (lim G hG h).frobenius_zpow_comp l
    obtain ⟨c, hc, k⟩ := scale hU hF hF
    obtain ⟨e, he, H⟩ := τ.cont
    refine un hc (geom 1 τ.ε_pos.le τ.ε_lt fun n => ?_)
    have hδ : 0 < (min 1 (e ^ p ^ n) / ‖c‖) ^ ((p : ℝ) ^ l)⁻¹ := by positivity
    refine ⟨_, sc c (ih _ hδ l), fun x hx => ?_⟩
    have := h _ hδ x hx
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) (zpow_pos pR0 l), ← norm_frobeniusIterate,
      le_div_iff₀' (by positivity), ← norm_mul, map_sub, mul_sub, le_min_iff] at this
    rw [one_mul]
    exact H n _ _ (k x hx).1 (nle (by rw [norm_sub_rev]; exact this.1) (k x hx).1) this.2
end IsLaurentAnalyticOn

variable (L) in
def Hol (U : Set (d → L.X)) (y : (d → L.X) → L.X) : Prop :=
  L.IsLaurentAnalyticOn (.id p T) ∅ U (fun x => L.c (y x)) ∧ ∃ b < 1, ∀ x ∈ U, ‖y x‖ ≤ b

theorem isLaurentAnalyticOn_coord_zpow (i : d) (m : ℤ) (h : i ∉ S → 0 ≤ m) : L.IsLaurentAnalyticOn (.id p T) S U fun x => L.c (x i) ^ m := by
  refine (IsLaurentAnalyticOn.monomial (Pi.single i (m : IntAwayPrime p)) fun j hj => ?_).congr (by simp [mono, mon_single])
  rcases eq_or_ne j i with rfl | e
  · simpa using h hj
  · simp [e]

theorem Hol.const (z : L.X) : L.Hol U fun _ => z := ⟨.const _, _, L.norm_lt z, fun _ _ => le_rfl⟩

theorem Hol.coord (hU : L.Dom U) (i : d) : L.Hol U (· i) :=
  let ⟨_, b, _, hb, h⟩ := hU i
  ⟨(isLaurentAnalyticOn_coord_zpow i 1 (by simp)).congr (by simp), b, hb, fun x hx => (h x hx).2⟩

theorem Hol.smul_add (hU : L.Dom U) {y z} (a : WittVector p κ) (hy : L.Hol U y) (hz : L.Hol U z) :
    L.Hol U fun x => a • y x + z x := by
  obtain ⟨⟨hy, b, hb, h⟩, hz, c, hc, k⟩ := And.intro hy hz
  refine ⟨.geom 1 (le_max_right (max b c) 0) (by simp [hb, hc]) fun n => ?_, max b c, max_lt hb hc,
    fun x hx => norm_add_le_of_le_ultrametric₄ ((L.norm_smul _ _).trans (by simp [h x hx])) (by simp [k x hx])⟩
  obtain ⟨P, hP⟩ := L.series a n
  refine ⟨_, .eval hU (F := fun x => ![L.c (y x), L.c (z x)]) (Fin.forall_fin_two.2 ⟨hy, hz⟩) P,
    fun x hx => (hP _ _).trans ?_⟩
  rw [one_mul]
  exact pow_le_pow_left₀ (by positivity) (le_max_of_le_left (max_le_max (h x hx) (k x hx))) n

theorem Hol.lin (hU : L.Dom U) (a : d → WittVector p κ) (z : L.X) : L.Hol U fun x => ∑ j, a j • x j + z := by
  induction (Finset.univ : Finset d) using Finset.cons_induction with
  | empty => exact .const (0 + z)
  | cons i s _ ih => simpa only [Finset.sum_cons, add_assoc] using (Hol.coord hU i).smul_add hU (a i) ih

theorem Hol.E (hU : L.Dom U) {y} (h : L.Hol U y) : L.IsLaurentAnalyticOn (.id p T) ∅ U fun x => L.E (y x) := by
  obtain ⟨hy, b, hb, h⟩ := h
  refine .close 1 fun δ hδ => ?_
  obtain ⟨P, l, hP⟩ := L.E_series b hb δ hδ
  refine ⟨fun x => P.eval (frobeniusZPow p l (L.c (y x))), ?_, fun x hx => by simpa using hP _ (h x hx)⟩
  simp only [Polynomial.eval_eq_sum_range]
  exact .sum _ fun i _ => (IsLaurentAnalyticOn.const _).mul hU ((hy.frobenius_zpow_comp l).pow hU i)

variable (L) in
def Near (U : Set (d → L.X)) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) : Prop :=
  ∀ i, IsUnit (g i i) ∧ ∃ c < 1, ∀ x ∈ U,
    ‖L.c (L.aff g b x i) - L.emb (WittVector.constantCoeff (g i i)) * L.c (x i)‖ ≤ c * ‖x i‖

variable {g : Matrix d d (WittVector p κ)} {b : d → WittVector p κ}

theorem Near.union (h : L.Near U g b) (h' : L.Near U' g b) : L.Near (U ∪ U') g b := fun i => by
  obtain ⟨u, c, hc, h⟩ := h i
  obtain ⟨-, c', hc', h'⟩ := h' i
  refine ⟨u, max c c', max_lt hc hc', ?_⟩
  rintro x (hx | hx)
  · exact (h x hx).trans (by gcongr; simp)
  · exact (h' x hx).trans (by gcongr; simp)

theorem Near.norm (hU : L.Dom U) (h : L.Near U g b) {x} (hx : x ∈ U) (i : d) : ‖L.aff g b x i‖ = ‖x i‖ := by
  obtain ⟨u, c, hc, h⟩ := h i
  have e : ‖L.emb (WittVector.constantCoeff (g i i)) * L.c (x i)‖ = ‖x i‖ := by
    rw [norm_mul, norm_emb _ (u.map _).ne_zero, one_mul, norm_c]
  rw [← norm_c, neq ((h x hx).trans_lt _), e]
  rw [e, ← norm_c]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 (hU.ne hx i)) hc

theorem Near.an (hU : L.Dom U) (h : L.Near U g b) (α : d → IntAwayPrime p) (hα : ∀ i ∉ S, 0 ≤ α i) :
    L.IsLaurentAnalyticOn (.id p T) S U fun x => L.mono (L.aff g b x) α := by
  refine .prod hU _ fun i _ => ?_
  have A : L.IsLaurentAnalyticOn (.id p T) S U fun x => L.c (L.aff g b x i) := (Hol.lin hU _ _).1.any
  obtain ⟨l, m, e⟩ := (ex_rep (α i)).exists
  simp only [fracPow_eq_frobenius_zpow _ e]
  rcases m with m | m
  · simpa using (A.frobenius_zpow_comp l).pow hU m
  have hi : i ∈ S := by
    by_contra c
    have : (0 : ℚ) ≤ α i := hα i c
    exact this.not_gt (e ▸ mul_neg_of_neg_of_pos (Int.cast_lt_zero.2 (Int.negSucc_lt_zero m)) (ppow_pos l))
  obtain ⟨u, c, hc, h⟩ := h i
  have e := norm_emb L.emb (u.map WittVector.constantCoeff).ne_zero
  generalize L.emb (WittVector.constantCoeff (g i i)) = v at e h
  have := A.inv hU ((IsLaurentAnalyticOn.const v⁻¹).mul hU (isLaurentAnalyticOn_coord_zpow i (-1) (absurd hi))) hc fun x hx => by
    have h0 : v * L.c (x i) ≠ 0 := mul_ne_zero (by rintro rfl; simp at e) (hU.ne hx i)
    rw [zpow_neg_one, ← mul_inv, ← div_eq_mul_inv, div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    simpa [e] using h x hx
  simpa using (this.frobenius_zpow_comp l).pow hU (m + 1)

theorem IsLaurentAnalyticOn.comp (hU : L.Dom U) (hF : L.IsLaurentAnalyticOn τ S U' F) (h : L.Near U g b) (hm : Set.MapsTo (L.aff g b) U U') :
    L.IsLaurentAnalyticOn τ S U fun x => F (L.aff g b x) := by
  induction hF with
  | term r α k => exact (IsLaurentAnalyticOn.const r).mul hU ((h.an hU α k).tm hU)
  | add _ _ a b => exact a.add b
  | lim G _ k ih => exact .lim _ ih fun δ hδ x hx => k δ hδ _ (hm hx)

end
end ArtinSoluble.P.Phase.LT
