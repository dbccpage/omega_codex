import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_uniformizer_and_pow_prime_pow_close (S : IntermediateField ℚ_[p] (Qb p)) [this : FiniteDimensional ℚ_[p] S] : ∃ ϖ ∈ S, ∀ c ∈ S, (c ≠ 0 → ∃ n : ℤ, ‖c‖ = ‖ϖ‖ ^ n) ∧ (‖c‖ ≤ 1 → ∃ i j, i < j ∧ ‖c ^ p ^ i - c ^ p ^ j‖ < 1) := by
  have : FiniteDimensional ℚ_[p] S.toSubmodule := this
  have : ProperSpace S.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have cp := isCompact_closedBall (0 : S.toSubmodule) 1
  obtain ⟨ϖ, h1, h2⟩ := (cp.of_isClosed_subset (IsUltrametricDist.isClosed_ball 0 1) Metric.ball_subset_closedBall).exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  replace h1 : ‖ϖ.1‖ < 1 := mem_ball_zero_iff.1 h1
  replace h2 : ∀ c ∈ S, ‖c‖ < 1 → ‖c‖ ≤ ‖ϖ.1‖ := fun c m l => h2 (a := ⟨c, m⟩) (mem_ball_zero_iff.2 l)
  have h0 : 0 < ‖ϖ.1‖ := lt_of_lt_of_le (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) (h2 _ (S.natCast_mem p) M.norm_prime_lt_one_algClosure)
  refine ⟨ϖ, ϖ.2, fun c m => ⟨fun c0 => ?_, fun l => ?_⟩⟩
  · obtain ⟨n, n1, n2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 c0) ((one_lt_inv₀ h0).2 h1)
    refine ⟨-(n + 1), ?_⟩
    rw [inv_zpow'] at n1 n2
    refine n2.eq_of_not_lt fun l => n1.not_ge ?_
    have := h2 (c / ϖ.1 ^ (-(n + 1))) (div_mem m (zpow_mem (show ϖ.1 ∈ S from ϖ.2) _)) (by rwa [norm_div, norm_zpow, div_lt_one (zpow_pos h0 _)])
    rwa [norm_div, norm_zpow, div_le_iff₀ (zpow_pos h0 _), ← zpow_one_add₀ h0.ne', show 1 + -(n + 1) = -n by ring] at this
  · obtain ⟨b, -, φ, h, t⟩ := cp.tendsto_subseq (x := fun i => ⟨c ^ p ^ i, show _ ∈ S from pow_mem m _⟩) fun i => mem_closedBall_zero_iff.2 (by rw [Submodule.coe_norm, norm_pow]; exact pow_le_one₀ (norm_nonneg _) l)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 t.cauchySeq 1 one_pos
    exact ⟨φ N, φ (N + 1), h N.lt_succ_self, by simpa [Subtype.dist_eq, dist_eq_norm] using hN N le_rfl (N + 1) N.le_succ⟩
section
variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) (p1 : w p < 1) {N : Subfield F} {x a b : F}
theorem abv_pow_le_one₂ (h : w a ≤ 1) (n : ℕ) : w (a ^ n) ≤ 1 := (map_pow w a n).trans_le (pow_le_one₀ (w.nonneg _) h)
theorem abv_mul_lt_one_of_le_one_of_lt_one₂ (h : w a ≤ 1) (k : w b < 1) : w (a * b) < 1 := (map_mul w a b).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right h (w.nonneg _) k)
variable (p w N x a) in
def auxiliaryValuationCondition : Prop := ∃ b : Fin p → N, (∀ i, w (b i) ≤ 1) ∧ w (a - ∑ i, x ^ i.1 * (b i).1 ^ p) < 1
omit hp in
theorem curveQuotientStatement_pow_mul (h : auxiliaryValuationCondition p w N x a) (m : b ∈ N) (k : w b ≤ 1) : auxiliaryValuationCondition p w N x (b ^ p * a) := h.elim fun c o => ⟨fun i => ⟨b, m⟩ * c i, fun i => (map_mul w b _).trans_le (mul_le_one₀ k (w.nonneg _) (o.1 i)), by
  convert abv_mul_lt_one_of_le_one_of_lt_one₂ (abv_pow_le_one₂ k p) o.2 using 2; simp [mul_sub, Finset.mul_sum, mul_pow, mul_left_comm]⟩
include na p1
theorem abv_add_pow_sub_pow_sub_pow_lt_one (h : w a ≤ 1) (k : w b ≤ 1) : w ((a + b) ^ p - a ^ p - b ^ p) < 1 := (s0_add_pow na a b (pow_le_one₀ (w.nonneg _) h) (pow_le_one₀ (w.nonneg _) k)).trans_lt (by rwa [one_mul])
theorem abv_sub_lt_one_of_pow_prime_pow_sub (h : w a ≤ 1) (k : w b ≤ 1) (i : ℕ) (o : w (a ^ p ^ i - b ^ p ^ i) < 1) : w (a - b) < 1 := by
  induction i with
  | zero => simpa using o
  | succ i ih =>
    have := (s0_sub na _ _).trans_lt (max_lt o (abv_add_pow_sub_pow_sub_pow_lt_one na p1 ((s0_sub na _ _).trans (max_le (abv_pow_le_one₂ h (p ^ i)) (abv_pow_le_one₂ k (p ^ i)))) (abv_pow_le_one₂ k (p ^ i))))
    rw [sub_add_cancel, pow_succ, pow_mul, pow_mul, sub_right_comm _ _ (_ ^ p), sub_sub_cancel, map_pow] at this
    exact ih (lt_of_pow_lt_pow_left₀ p zero_le_one (by rwa [one_pow]))
theorem curveQuotientStatement_add (x1 : w x ≤ 1) (h : auxiliaryValuationCondition p w N x a) (k : auxiliaryValuationCondition p w N x b) : auxiliaryValuationCondition p w N x (a + b) := h.elim fun c o => k.elim fun d q => ⟨c + d, fun i => (na _ _).trans (max_le (o.1 i) (q.1 i)), by
  refine lt_of_eq_of_lt (congrArg w ?_) <| (s0_sub na _ _).trans_lt (max_lt ((na _ _).trans_lt (max_lt o.2 q.2)) (valuation_sum_lt na Finset.univ _ one_pos fun (i : Fin p) _ => abv_mul_lt_one_of_le_one_of_lt_one₂ (abv_pow_le_one₂ x1 i.1) (abv_add_pow_sub_pow_sub_pow_lt_one na p1 (o.1 i) (q.1 i))))
  simp only [mul_sub, Finset.sum_sub_distrib, Pi.add_apply, Subfield.coe_add]; ring⟩
end
theorem exists_discrete_subfield_with_pBasis {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F} {A : Subring F} {φ : A →+* (Qb p)⟦X⟧} {s x : F} {ϖ : Qb p}
    (na : IsNonarchimedean w) (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ < 1) (hx : ϖ • x = s)
    (aL : ∀ a ∈ A, a ∈ L) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ A) (hC : ∀ (a : A) c, a.1 = algebraMap _ _ c → φ a = C c) (hs : s ∈ A) (hX : φ ⟨s, hs⟩ = X)
    (fr : ∀ a ∈ L, ∃ b ∈ A, b ≠ 0 ∧ a * b ∈ A) (bd : ∀ (a : A) n, ‖coeff n (φ a)‖ ≤ 1)
    (fd : ∀ a : A, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n (φ a))))
    (gn : ∀ a : A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a))
    (tr : ∀ (a : A) M, ∃ b : A, a.1 = ∑ n ∈ Finset.range M, algebraMap _ F (coeff n (φ a)) * s ^ n + s ^ M * b.1 ∧ ∀ n, coeff n (φ b) = coeff (n + M) (φ a)) :
    ∀ S : Finset L, ∃ (N : Subfield F) (π : Qb p), N ≤ L.toSubfield ∧ (∀ a ∈ S, a.1 ∈ N) ∧ algebraMap _ F π ∈ N ∧ ∀ a ∈ N, (a ≠ 0 → ∃ n : ℤ, w a = ‖π‖ ^ n) ∧
      (w a ≤ 1 → ∃ b : Fin p → N, w (a - ∑ i, x ^ i.1 * (b i).1 ^ p) < 1) := by
  classical
  intro S
  choose d d1 d2 d3 using fun a : L => fr a a.2
  have := adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral ϖ)
  obtain ⟨K, _, kϖ, kS⟩ : ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ ϖ ∈ K ∧ ∀ a : S, adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨_, d1 a⟩)) ⊔ adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨_, d3 a⟩)) ≤ K :=
    ⟨ℚ_[p]⟮ϖ⟯ ⊔ ⨆ a : S, adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨_, d1 a⟩)) ⊔ adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨_, d3 a⟩)), inferInstance, le_sup_left (a := ℚ_[p]⟮ϖ⟯) (mem_adjoin_simple_self _ ϖ), fun a => le_sup_of_le_right (le_iSup_of_le a le_rfl)⟩
  obtain ⟨π, kπ, H⟩ := exists_uniformizer_and_pow_prime_pow_close K
  let R := (PowerSeries.map (algebraMap K (Qb p))).range.comap φ
  have mR : ∀ a, a ∈ R ↔ ∀ n, coeff n (φ a) ∈ K := fun a => ⟨fun ⟨f, e⟩ n => by rw [← e, coeff_map]; exact (coeff n f).2, fun h => ⟨.mk fun n => ⟨_, h n⟩, by ext n; simp⟩⟩
  let N := Subfield.closure (R.map A.subtype : Set F)
  have rN : ∀ a ∈ R, a.1 ∈ N := fun a m => Subfield.subset_closure ⟨a, m, rfl⟩
  have c1 : ∀ c ∈ K, ‖c‖ ≤ 1 → algebraMap _ F c ∈ N := fun c m l => rN ⟨_, hc c l⟩ ⟨C ⟨c, m⟩, by rw [hC _ c rfl, map_C]; rfl⟩
  have cN : ∀ c ∈ K, algebraMap _ F c ∈ N := fun c m => (le_total ‖c‖ 1).elim (c1 c m) fun l => inv_mem_iff.1 (by rw [← map_inv₀]; exact c1 _ (inv_mem m) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l))
  have e0 : ∀ c : Qb p, c ≠ 0 → algebraMap _ F c ≠ 0 := fun c => (map_ne_zero _).2
  rw [Algebra.smul_def] at hx
  subst hx
  have xN : x ∈ N := by simpa [ϖ0] using mul_mem (inv_mem (cN ϖ kϖ)) (rN ⟨_, hs⟩ ⟨X, by rw [hX, map_X]⟩)
  have x1 : w x ≤ 1 := by
    obtain ⟨n, e⟩ := (gn ⟨_, hs⟩).1
    simp only [hX, coeff_X, map_mul, vc] at e
    refine le_of_mul_le_mul_left (e.ge.trans ?_) (norm_pos_iff.2 ϖ0)
    split_ifs with o <;> simp [o]
  have p1 : w p < 1 := by rw [← map_natCast (algebraMap (Qb p) F), vc]; exact M.norm_prime_lt_one_algClosure
  have nb : ∀ b ∈ R, ∃ β ∈ K, w b.1 = ‖β‖ := fun b m => (gn b).1.elim fun n e => ⟨_, mul_mem ((mR b).1 m n) (pow_mem kϖ n), e.symm.trans (by simp)⟩
  have q0 : ∀ a, w a < 1 → auxiliaryValuationCondition p w N x a := fun a l => ⟨0, by simp, by simpa [hp.1.ne_zero]⟩
  have q1 : ∀ c ∈ K, ‖c‖ ≤ 1 → ∀ n, auxiliaryValuationCondition p w N x (algebraMap _ F c * x ^ n) := fun c m l n => by
    obtain ⟨i, j, ij, o⟩ := (H c m).2 l
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt ij
    rw [← vc] at l o
    rw [map_sub, map_pow, map_pow, add_assoc, add_comm i, pow_add, pow_mul] at o
    have a : auxiliaryValuationCondition p w N x (x ^ (n % p)) := ⟨Pi.single ⟨_, Nat.mod_lt n hp.1.pos⟩ 1, fun i => by rw [Pi.single_apply]; split_ifs <;> simp, by
      rw [Finset.sum_eq_single ⟨_, Nat.mod_lt n hp.1.pos⟩ (fun i _ t => by simp [t, hp.1.ne_zero]) (by simp)]; simp⟩
    convert curveQuotientStatement_add na p1 x1 (q0 _ (abv_mul_lt_one_of_le_one_of_lt_one₂ (abv_pow_le_one₂ x1 n) (abv_sub_lt_one_of_pow_prime_pow_sub na p1 l (abv_pow_le_one₂ l _) i o))) (curveQuotientStatement_pow_mul (curveQuotientStatement_pow_mul a (pow_mem xN (n / p)) (abv_pow_le_one₂ x1 _)) (pow_mem (cN c m) (p ^ j)) (abv_pow_le_one₂ l _)) using 1
    rw [← pow_mul, ← pow_mul, ← pow_add, Nat.div_add_mod', ← pow_succ]; ring
  have q2 : ∀ e ∈ R, ∀ β ∈ K, β ≠ 0 → w e.1 ≤ ‖β‖ → auxiliaryValuationCondition p w N x (e.1 / algebraMap _ F β) := fun e m β k β0 l => by
    have b0 := norm_pos_iff.2 β0
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one b0 ϖ1
    obtain ⟨b, t, -⟩ := tr e M
    obtain ⟨n, u⟩ := (gn b).1
    rw [t, add_div, Finset.sum_div]
    refine curveQuotientStatement_add na p1 x1 (Finset.sum_induction _ _ (fun _ _ => curveQuotientStatement_add na p1 x1) (q0 0 (by simp)) fun n _ => ?_) (q0 _ ?_)
    · convert q1 _ (div_mem (mul_mem ((mR e).1 m n) (pow_mem kϖ n)) k) (by rw [norm_div, div_le_one b0, norm_mul, norm_pow]; exact ((gn e).2 ⟨n, rfl⟩).trans l) n using 1
      rw [map_div₀, map_mul, map_pow]; ring
    rw [mul_pow, mul_assoc, mul_comm, mul_div_assoc, mul_assoc]
    exact abv_mul_lt_one_of_le_one_of_lt_one₂ (abv_pow_le_one₂ x1 _) (abv_mul_lt_one_of_le_one_of_lt_one₂ (u.ge.trans (mul_le_one₀ (bd b n) (by positivity) (pow_le_one₀ (norm_nonneg _) ϖ1.le))) (by rwa [map_div₀, map_pow, vc, vc, div_lt_one b0]))
  refine ⟨N, π, Subfield.closure_le.2 (by rintro _ ⟨a, -, rfl⟩; exact aL _ a.2), fun a m => ?_, cN π kπ, fun a m => ?_⟩
  · simpa [d2] using div_mem (rN ⟨_, d3 a⟩ ((mR _).2 fun n => le_sup_right.trans (kS ⟨a, m⟩) (subset_adjoin _ _ ⟨n, rfl⟩))) (rN ⟨_, d1 a⟩ ((mR _).2 fun n => le_sup_left.trans (kS ⟨a, m⟩) (subset_adjoin _ _ ⟨n, rfl⟩)))
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at m
  obtain ⟨_, ⟨e, me, rfl⟩, _, ⟨b, mb, rfl⟩, rfl⟩ := m
  obtain ⟨β, k, u⟩ := nb b mb
  simp only [Subring.coe_subtype]
  refine ⟨fun n => (nb e me).elim fun ε o => ((H _ (div_mem o.1 k)).1 (norm_ne_zero_iff.1 (by rwa [norm_div, ← o.2, ← u, ← map_div₀, w.ne_zero_iff]))).imp fun _ t => by rwa [map_div₀, o.2, u, ← norm_div], fun l => Exists.imp (fun _ => And.right) (show auxiliaryValuationCondition p w N x _ from ?_)⟩
  by_cases b0 : b.1 = 0
  · exact q0 _ (by simp [b0])
  have w0 := w.pos b0
  have β0 := norm_pos_iff.1 (u ▸ w0)
  rw [map_div₀, div_le_one w0] at l
  convert curveQuotientStatement_pow_mul (q2 _ (mul_mem me (pow_mem mb (p - 1))) _ (pow_mem k p) (pow_ne_zero _ β0) (by
    rw [Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, norm_pow, ← u, ← mul_pow_sub_one hp.1.ne_zero (w b.1)]; gcongr)) (div_mem (cN β k) (rN b mb)) (by rw [map_div₀, vc, u, div_self (norm_ne_zero_iff.2 β0)]) using 1
  have := e0 β β0
  rw [Subring.coe_mul, SubmonoidClass.coe_pow, map_pow, div_pow, ← mul_pow_sub_one hp.1.ne_zero b.1]; field_simp
end ProPGrothendieck.CurveTowers.W
