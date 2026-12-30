import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part07
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section14.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
def ncF (c : ℝ) (x : Qb p) : Prop := ‖x‖ ≤ 1 ∧ ∃ m ≠ 0, ‖x ^ p ^ m - x‖ ≤ c
section
variable {c : ℝ} (c0 : (p : ℝ)⁻¹ ≤ c) (c1 : c < 1) {x y : Qb p}
include c0 c1
theorem norm_pow_prime_pow_sub_le₄ (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ c) (m : ℕ) : ‖x ^ p ^ m - y ^ p ^ m‖ ≤ c := by
  have := padicAlgCl_norm_add_le ((frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le (h.trans c1.le) hy m).trans c0) (padicAlgCl_norm_pow_le h c1.le (pow_ne_zero m hp.out.ne_zero))
  rw [sub_add_cancel x y] at this
  convert this using 2
  ring
theorem norm_pow_prime_pow_mul_sub_le (hx : ‖x‖ ≤ 1) {m : ℕ} (h : ‖x ^ p ^ m - x‖ ≤ c) (k : ℕ) : ‖x ^ p ^ (m * k) - x‖ ≤ c := by
  induction k with
  | zero => simpa using (norm_nonneg _).trans h
  | succ k i =>
    have := padicAlgCl_norm_add_le (norm_pow_prime_pow_sub_le₄ c0 c1 hx i m) h
    rwa [sub_add_sub_cancel, ← pow_mul, ← pow_add] at this
theorem norm_sub_eq_one_of_ncF (a : ncF c x) (b : ncF c y) (l : c < ‖x - y‖) : ‖x - y‖ = 1 := by
  obtain ⟨a1, m, m0, a⟩ := a
  obtain ⟨b1, n, n0, b⟩ := b
  have d1 := padicAlgCl_norm_sub_le a1 b1
  have := padicAlgCl_norm_add_le (padicAlgCl_norm_sub_le ((frobenius_padicAlgCl_norm_add_pow_prime_pow_sub_le d1 b1 (m * n)).trans c0) (norm_pow_prime_pow_mul_sub_le c0 c1 a1 a n)) (mul_comm n m ▸ norm_pow_prime_pow_mul_sub_le c0 c1 b1 b m)
  rw [sub_add_cancel x y, show _ + _ = x - y - (x - y) ^ p ^ (m * n) by ring] at this
  refine d1.eq_or_lt.resolve_right fun o => l.not_ge ?_
  rwa [sp_eq] at this
  rw [norm_pow]
  exact pow_lt_self_of_lt_one₀ (((norm_nonneg _).trans a).trans_lt l) o (Nat.one_lt_pow (mul_ne_zero m0 n0) hp.out.one_lt)
theorem ncF_of_norm_sub_le (a : ncF c x) (h : ‖y - x‖ ≤ c) : ncF c y := by
  obtain ⟨a1, m, m0, a⟩ := a
  refine ⟨by simpa using padicAlgCl_norm_add_le (h.trans c1.le) a1, m, m0, ?_⟩
  convert padicAlgCl_norm_sub_le (padicAlgCl_norm_add_le (norm_pow_prime_pow_sub_le₄ c0 c1 a1 h m) a) h using 2
  ring
theorem near_frobenius_fixed_of_tendsto (a : ℕ → Qb p) {n m : ℕ} (m0 : m ≠ 0) (h1 : ‖a n‖ ≤ 1) (h : ∀ k ≥ n, ‖a k‖ ≤ 1 → ‖a (k + 1) ^ p - a k‖ ≤ c)
    (l : Tendsto (fun k => ‖a k ^ p ^ m - a k‖ ^ p ^ k) atTop (nhds 0)) : ncF c (a n) := by
  have b : ∀ k ≥ n, ‖a k‖ ≤ 1 := fun k o => by
    induction k, o using Nat.le_induction with
    | base => exact h1
    | succ k o i =>
      have := padicAlgCl_norm_add_le ((h k o i).trans c1.le) i
      rwa [sub_add_cancel, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero] at this
  refine ⟨h1, m, m0, not_lt.1 fun o => ?_⟩
  have s := norm_pow_stable_of_pow_sub_le (fun k => a k ^ p ^ m - a k) c c1 n (fun k q => norm_pow_sub_self_pow_sub_le c0 c1 (b k q) (b _ (by omega)) (h k q (b k q)) m) o
  have := tendsto_nhds_unique l (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k q => (s k q).2.symm))
  exact (pow_pos (((inv_nonneg.2 (Nat.cast_nonneg p)).trans c0).trans_lt o) _).ne this
end
theorem eventually_norm_le_one_of_tendsto {a : ℕ → Qb p} {m : ℕ} (m0 : m ≠ 0) (l : Tendsto (fun k => ‖a k ^ p ^ m - a k‖ ^ p ^ k) atTop (nhds 0)) : ∀ᶠ k in atTop, ‖a k‖ ≤ 1 :=
  (l.eventually_lt_const one_pos).mono fun k h => not_lt.1 fun o => h.not_ge (one_le_pow₀ (by
    have : ‖a k‖ < ‖a k ^ p ^ m‖ := by rw [norm_pow]; exact lt_self_pow₀ o (Nat.one_lt_pow m0 hp.out.one_lt)
    rw [sp_eq this]
    exact (o.trans this).le))
theorem norm_addX_sub_eq_of_small_translation (o : p ≠ 2) {b c u w ξ η : Qb p} {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ = 1) (n : ‖ξ‖ * ρ ^ 2 = 1)
    (hη : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ) : u ≠ ξ ∧ ‖spX b u w ξ η - u‖ = ρ := by
  have N : 1 < ‖ξ‖ := by nlinarith [norm_nonneg ξ, pow_lt_one₀ r0.le r1 two_ne_zero]
  have m : ∀ {x y : Qb p} {r : ℝ}, ‖x‖ ≤ 1 → ‖y‖ ≤ r → ‖x * y‖ ≤ r := fun h k => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans k
  have q : ‖u - ξ‖ = ‖ξ‖ := by rw [norm_sub_rev, sp_eq (hu.trans_lt N)]
  have q0 : u - ξ ≠ 0 := norm_pos_iff.1 (by rw [q]; linarith)
  have h2 : ‖η‖ ^ 2 = ‖ξ‖ ^ 3 := by
    rw [← norm_pow, hη, show _ + _ = ξ * (ξ * ξ - -(b * ξ + c)) by ring, norm_mul, sp_eq, norm_mul]
    · ring
    rw [norm_neg, norm_mul]
    exact (padicAlgCl_norm_add_le (m hb le_rfl) (hc.trans N.le)).trans_lt (by nlinarith)
  have h3 : ‖ξ‖ < ‖η‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h2 ▸ pow_lt_pow_right₀ N (by omega))
  have e : ph u w ξ η * (u - ξ) = w + η := div_mul_cancel₀ _ q0
  have e1 : (spX b u w ξ η - u) * (u - ξ) ^ 2 = 2 * w * η - (u * (u * (u + u + b)) - w * w - (c + u * (u + u + u + b + b)) * ξ) := by
    rw [spX]
    linear_combination (ph u w ξ η * (u - ξ) + (w + η)) * e + hη
  have h4 : ‖2 * w * η‖ = ‖η‖ := by rw [norm_mul, norm_mul, l1_two o, hw, one_mul, one_mul]
  have uu := padicAlgCl_norm_add_le hu hu
  replace e1 := congrArg norm e1
  rw [norm_mul, norm_pow, q, sp_eq (x := 2 * w * η) ((padicAlgCl_norm_sub_le ((padicAlgCl_norm_sub_le (m hu (m hu (padicAlgCl_norm_add_le uu hb))) (m hw.le hw.le)).trans N.le)
    (m (padicAlgCl_norm_add_le hc (m hu (padicAlgCl_norm_add_le (padicAlgCl_norm_add_le (padicAlgCl_norm_add_le uu hu) hb) hb))) le_rfl)).trans_lt (h4 ▸ h3)), h4] at e1
  refine ⟨sub_ne_zero.1 q0, (pow_left_inj₀ (norm_nonneg _) r0.le two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 (one_pos.trans N).ne') ?_)⟩
  rw [← e1] at h2
  linear_combination h2 - ‖ξ‖ ^ 3 * n
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' τ τ' : Y.Q →* Multiplicative ℤ_[p]}
theorem ker_inf_ker_eq_of_characterPair (A : IsUnramifiedClassBasis T t t') (B : IsUnramifiedClassBasis T τ τ') : τ.ker ⊓ τ'.ker = t.ker ⊓ t'.ker := B.2.2.2.2.trans A.2.2.2.2.symm
theorem ab_symm (A : IsUnramifiedClassBasis T t t') : IsUnramifiedClassBasis T t' t :=
  ⟨A.1, A.2.2.1, A.2.1, fun x => (A.2.2.2.1 x.swap).imp fun _ h => Prod.swap_injective h, (inf_comm _ _).trans A.2.2.2.2⟩
theorem characterPair_div_pow (A : IsUnramifiedClassBasis T t t') (n : ℕ) : IsUnramifiedClassBasis T (t / t' ^ n) t' := by
  refine ⟨A.1, A.2.1.div' (A.2.2.1.pow n), A.2.2.1, fun x => (A.2.2.2.1 (x.1 * x.2 ^ n, x.2)).imp fun d h => ?_, Eq.trans (b := t.ker ⊓ t'.ker) (Subgroup.ext fun d => ?_) A.2.2.2.2⟩
  · obtain ⟨a, b⟩ : t d = _ ∧ t' d = _ := Prod.ext_iff.1 h
    exact Prod.ext (by simp [a, b]) b
  · exact and_congr_left fun h => by simp [show t' d = 1 from h]
theorem conjugate_translate_iff_pow_dvd (A : IsUnramifiedClassBasis T t t') {V} (h : IsPlaceTrivialOnConstants (Qb p) V) {a k d} : PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) V (mv T d V) ↔ (p : ℤ_[p]) ^ a ∣ (t d).toAdd ∧ (p : ℤ_[p]) ^ k ∣ (t' d).toAdd :=
  (l1_op A a k).elim fun _ q => (w2_st A (q.1.trans q.2.le) h).trans l1_mem
theorem eventually_apart_of_not_conjugate (A : IsUnramifiedClassBasis T t t') {V V'} (h : IsPlaceTrivialOnConstants (Qb p) V) (h' : IsPlaceTrivialOnConstants (Qb p) V') (o : ¬ PlaceRelationOverLayer T (t.ker ⊓ t'.ker) V V') : ∀ᶠ n in atTop, AreApartOnHighLevels (t / t' ^ n) t' 0 V V' := by
  by_cases q : ∃ d, mv T d V = V'
  swap
  · exact .of_forall fun n => ⟨h, h', .of_forall fun a ⟨d, _, e⟩ => q ⟨d, e⟩⟩
  obtain ⟨d, rfl⟩ := q
  have : ∀ᶠ n in cofinite, ((t / t' ^ n) d).toAdd ≠ 0 := eventually_cofinite.2 (Set.Subsingleton.finite fun n a m b => by_contra fun k => by
    have a : (t d).toAdd - n * (t' d).toAdd = 0 := by simpa using a
    have b : (t d).toAdd - m * (t' d).toAdd = 0 := by simpa using b
    have c : (t' d).toAdd = 0 := (mul_eq_zero.1 (show ((n : ℤ_[p]) - m) * _ = 0 by linear_combination b - a)).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne k))
    exact o ⟨d, ⟨show (t d).toAdd = 0 by simpa [c] using a, c⟩, rfl⟩)
  rw [Nat.cofinite_eq_atTop] at this
  refine this.mono fun n k => ⟨h, h', (eventually_gt_atTop _).mono fun a l c => l.not_ge ((PadicInt.mem_span_pow_iff_le_valuation _ k a).1 (Ideal.mem_span_singleton.2 ((conjugate_translate_iff_pow_dvd (characterPair_div_pow A n) h).1 c).1))⟩
variable {e : El T} {v : AbsoluteValue T.KK ℝ} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
  {c c' : Qb p} {r r' : ℝ}
include z in
theorem exists_km_of_continuous_top {l : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]} (h : Continuous l) (m : ℕ) : ∃ y, Km T ζ l m y :=
  (g2_op h m).elim fun U q => exists_ne_zero_resolvent_act_eq_smul T ⊤ ((g2c (z m).1.1).comp l) ((show U = ((g2c (z m).1.1).comp l).ker from Subgroup.ext fun d => (q.2 d).trans (g2_c1 (z m).1 _).symm) ▸ q.1 :)
include na in
theorem absoluteValue_sub_lt_of_lt {a b : T.KK} (h : v a < r) (k : v b < r) : v (a - b) < r := by
  rw [sub_eq_add_neg]; exact (na _ _).trans_lt (max_lt h (by rwa [v.map_neg]))
include na vc
theorem lt_mono_of_norm_sub_lt (h : PeriodApproximationCondition t e v ζ c r) (l : r ≤ r') (k : ‖c' - c‖ < r') : PeriodApproximationCondition t e v ζ c' r' := ⟨h.1, h.2.mono fun m q y o => by
  have := absoluteValue_sub_lt_of_lt na ((q y o).trans_le l) ((vc _).trans_lt k)
  rwa [map_sub (algebraMap _ _), sub_sub, add_sub_cancel] at this⟩
include z
theorem norm_sub_lt_of_lt_of_lt₃ (h : PeriodApproximationCondition t e v ζ c r) (k : PeriodApproximationCondition t e v ζ c' r') (l : r' ≤ r) : ‖c' - c‖ < r := by
  obtain ⟨m, a, b⟩ := (h.2.and k.2).exists
  obtain ⟨y, o⟩ := exists_km_of_continuous_top (T := T) z h.1 m
  have := absoluteValue_sub_lt_of_lt na (a y o) ((b y o).trans_le l)
  rwa [sub_sub_sub_cancel_left, ← map_sub, vc] at this
theorem normalizedCoefficient_lt (h : PeriodApproximationCondition t e v ζ c r) (k : PeriodApproximationCondition t' e v ζ 0 r') {n : ℕ} (l : ‖(n : Qb p)‖ * r' < r) : PeriodApproximationCondition (t / t' ^ n) e v ζ c r := ⟨h.1.div' (k.1.pow n), (h.2.and k.2).mono fun m q y o => by
  obtain ⟨y', o'⟩ := exists_km_of_continuous_top (T := T) z k.1 m
  have a := q.1 _ (by convert isKummerRoot_mul z o (isKummerRoot_pow z o' n) using 1; ext d; simp)
  have b : v (n * (p ^ m * e.D y' / y')) < r := by
    rw [map_mul, ← map_natCast (algebraMap (Qb p) _) n, vc]
    exact (mul_le_mul_of_nonneg_left (by simpa using (q.2 y' o').le) (norm_nonneg _)).trans_lt l
  rw [mul_div_assoc, derivation_mul_div_mul_eq_add _ o.1 (pow_ne_zero _ o'.1), g2_dp _ o'.1] at a
  convert absoluteValue_sub_lt_of_lt na a b using 2
  ring⟩
theorem exists_na_norm_pow_mul_eq {s} (sm : IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s) (h : PeriodApproximationCondition t e v ζ c (‖c‖ / p)) (c0 : c ≠ 0) (k : ∀ r > 0, ∃ c, PeriodApproximationCondition t e v ζ c r) :
    ∃ α, TendsToPeriod t e v ζ α ∧ ∀ a, ‖p ^ a * α a‖ = ‖c‖ ∧ ‖p ^ a * α a - c‖ ≤ ‖c‖ / p := by
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have n0 := norm_pos_iff.2 c0
  choose f hf using fun a : ℕ => k (‖c‖ / p ^ (a + 1)) (by positivity)
  have g : ∀ a, ‖f a - c‖ < ‖c‖ / p := fun a => norm_sub_lt_of_lt_of_lt₃ na vc z h (hf a) (div_le_div_of_nonneg_left n0.le (by positivity) (le_self_pow₀ p1 a.succ_ne_zero))
  have g' : ∀ a, ‖f a‖ = ‖c‖ := fun a => by simpa using sp_eq (x := c) (y := c - f a) (by rw [norm_sub_rev]; exact (g a).trans_le (div_le_self n0.le p1))
  have q : ∀ a, (p : Qb p) ^ a * (f a / p ^ a) = f a := fun a => mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
  refine ⟨fun a => f a / p ^ a, ⟨⟨s, sm⟩, by simpa [← norm_pos_iff, g'] using n0, fun a => ⟨by simp [g', padicAlgCl_norm_prime₂], ?_⟩⟩, fun a => ?_⟩
  · simpa only [q, pow_zero, div_one, g'] using hf a
  · simpa only [q] using And.intro (g' a) (g a).le
variable (t t' e) in
def fixesConstants (α : ℕ → Qb p) (σ : Y.Q) : Prop := ∃ m ≠ 0, ∀ W ∈ insert (mv T σ e.O) (Set.range e.E), Tendsto (fun a => ‖us t t' e α 2 W a ^ p ^ m - us t t' e α 2 W a‖ ^ p ^ a) atTop (nhds 0)
theorem eventually_not_fixesConstants (w2 : W2) (sd : SizesBecomeSmall) (sp : W.OneStepIsFrobenius) (l1 : L1) (A : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) {α} (N : TendsToPeriod t e v ζ α) {σ ε} (s2 : t' σ = ofAdd 1) (e1 : t ε = ofAdd 1) (e2 : t' ε = 1) (C : fixesConstants t t' e α σ) :
    ∀ᶠ i in atTop, ∀ α', TendsToPeriod (t / t' ^ p ^ i) e v ζ α' → ‖α (i + 2) / α' (i + 2) - 1‖ ≤ (p : ℝ)⁻¹ → ¬ fixesConstants (t / t' ^ p ^ i) t' e α' (ε ^ p ^ i * σ) := by
  obtain ⟨β, b, c, sp⟩ := sp p
  obtain ⟨c0, c2, -⟩ := sp p Y T t t' e A ok v ζ na vc z rfl
  obtain ⟨z0, z1, -⟩ := norm_primitiveRoot_sub_one_bounds Y.odd z 1
  have c1 := c2.trans z1
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have c3 := (inv_pos.2 p0).trans_le c0
  have run : ∀ τ α n V m, IsUnramifiedClassBasis T τ t' → TendsToPeriod τ e v ζ α → (∃ s, IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup τ t' n 2)) s ∧ v (e.D s) ≤ √β * ‖α n‖) → IsPlaceTrivialOnConstants (Qb p) V → (∀ a, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup τ t' a 2) e.O V) → ‖us τ t' e α 2 V n‖ ≤ 1 → m ≠ 0 →
      Tendsto (fun a => ‖us τ t' e α 2 V a ^ p ^ m - us τ t' e α 2 V a‖ ^ p ^ a) atTop (nhds 0) → ncF c (us τ t' e α 2 V n) := fun τ α n V m B M s h o l m0 q => by
    have sp := fun a s i j => (sp p Y T τ t' e B (ker_inf_ker_eq_of_characterPair A B ▸ ok) v ζ na vc z rfl).2.2 α 2 a s _ _ M i
      ((pow_le_pow_left₀ (v.nonneg _) (show _ ≤ √β * ‖α a‖ from j) 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by linarith)])) rfl rfl
    have a0 : ∀ a, 0 < ‖α a‖ := fun a => by rw [(M.2.2 a).1]; exact mul_pos (norm_pos_iff.2 M.2.1) (pow_pos p0 _)
    have S : ∀ k ≥ n, ∃ s, IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup τ t' k 2)) s ∧ v (e.D s) ≤ √β * ‖α k‖ := fun k j => by
      induction k, j using Nat.le_induction with
      | base => exact s
      | succ k j i =>
        obtain ⟨s, i, i'⟩ := i
        refine (sp k s i i').1.imp fun s' h => ⟨h.1, (div_le_iff₀ (a0 _)).1 (le_of_pow_le_pow_left₀ hp.out.ne_zero (Real.sqrt_nonneg _) ?_)⟩
        rw [h.2]
        exact ((div_le_iff₀ (a0 _)).2 i').trans (le_self_pow₀ (Real.one_le_sqrt.2 b.le) hp.out.ne_zero)
    exact near_frobenius_fixed_of_tendsto c0 c1 _ m0 l (fun k j r => (S k j).elim fun s i => (((sp k s i.1 i.2).2.2.2 V h (o k)).2 (r.trans b.le)).1) q
  have nO : ∀ τ g, IsUnramifiedClassBasis T τ t' → t' g = ofAdd 1 → ∀ a, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup τ t' a 2) e.O (mv T g e.O) := fun τ g B h a o => by
    have := ((conjugate_translate_iff_pow_dvd B ok.1).1 o).2
    rw [h] at this
    exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self _ two_ne_zero).trans this))
  obtain ⟨m, m0, C⟩ := C
  obtain ⟨L, L'⟩ := l1 p Y T t t' e A ok v ζ na vc z α 2 _ _ N rfl rfl
  have pV := translate_isPlace ok.1 σ
  have E := (ok.2.2 ⊤ le_top).2.2.2.2.1
  have nE : ∀ i a, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 2) e.O (e.E i) := fun i a ⟨d, _, h⟩ => (E i).2 ⟨d, trivial, h⟩
  choose δ d0 q using fun i => (L _ ⟨ok.1, pV, .of_forall (nO t σ A s2)⟩).2.2 (e.E i) ⟨ok.1, (E i).1, .of_forall (nE i)⟩ ⟨pV, (E i).1, .of_forall fun a ⟨d, _, h⟩ => (E i).2 ⟨d * σ, trivial, translate_mul_eq_translate_translate.trans h⟩⟩
  have C0 := C _ (.inl rfl)
  have C1 := fun i => C _ (.inr ⟨i, rfl⟩)
  have r1 : √c < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have H := (tendsto_add_atTop_nat 2).eventually ((sd p Y T t t' e A ok v ζ na vc z α 2 N √β (Real.lt_sqrt_of_sq_lt (by simpa using b))).and ((eventually_norm_le_one_of_tendsto m0 C0).and (eventually_all.2 fun i =>
    (eventually_norm_le_one_of_tendsto m0 (C1 i)).and ((q i).and ((tendsto_pow_prime_pow_atTop_zero (p := p) (Real.sqrt_nonneg c) r1).eventually_lt_const (d0 i))))))
  filter_upwards [H, L' ε e1 e2] with i ⟨S, u1, H⟩ L α' N' r ⟨m', m1, C'⟩
  replace L := L (i + 2) (by omega)
  rw [Nat.add_sub_cancel_left] at L
  have F := run t α _ _ m A N S pV (nO t σ A s2) u1 m0 C0
  have FE := fun j => run t α _ _ m A N S (E j).1 (nE j) (H j).1 m0 (C1 j)
  have eU : TowerLevelSubgroup (t / t' ^ p ^ i) t' (i + 2) 2 = TowerLevelSubgroup t t' (i + 2) 2 := Subgroup.ext fun d => by
    rw [l1_mem, l1_mem]
    refine and_congr_left fun h => dvd_iff_dvd_of_dvd_sub ?_
    simpa [pow_add] using mul_dvd_mul_left ((p : ℤ_[p]) ^ i) h
  have s3 : t' (ε ^ p ^ i * σ) = ofAdd 1 := by rw [map_mul, map_pow, e2, s2, one_pow, one_mul]
  have r2 := norm_eq_one_of_norm_sub_one_lt₇ (r.trans_lt (c0.trans_lt c1))
  have a1 : α' (i + 2) ≠ 0 := fun o => by simp [o] at r2
  have a0 : α (i + 2) ≠ 0 := fun o => by simp [o] at r2
  have F' := fun l => run _ α' (i + 2) _ m' (characterPair_div_pow A _) N' (by rwa [eU, ← (div_eq_one_iff_eq (norm_ne_zero_iff.2 a1)).1 ((norm_div _ _).symm.trans r2)]) (translate_isPlace ok.1 _) (nO _ _ (characterPair_div_pow A _) s3) l m1 (C' _ (.inl rfl))
  obtain ⟨U, k, eV⟩ := l1_op A (i + 2) 2
  have n1 := nO t σ A s2 (i + 2)
  have n2 := nO t _ A s3 (i + 2)
  replace nE := (nE · (i + 2))
  have n3 : (ε ^ p ^ i)⁻¹ ∉ TowerLevelSubgroup t t' (i + 2) 2 := fun o => by
    have := (l1_mem.1 (inv_mem_iff.1 o)).1
    rw [map_pow t, e1, toAdd_pow, toAdd_ofAdd, nsmul_one, Nat.cast_pow, pow_dvd_pow_iff (by exact_mod_cast hp.out.ne_zero) PadicInt.irreducible_p.not_isUnit] at this
    omega
  simp only [us, ws, eU, ← eV] at F FE F' H L u1 n1 n2 n3 nE
  obtain ⟨-, t1, t2, -, t3, -⟩ := action_eq_translation_formula w2 A ok U.isOpen k n3 rfl rfl
  obtain ⟨-, -, -, o0, -, o1⟩ := ok.2.2 U k
  have sq : ∀ X, IsPlaceTrivialOnConstants (Qb p) X → ¬ PlaceRelationOverLayer T U e.O X → (e.w U X / α (i + 2) ^ 3) ^ 2 = ∏ j, (e.u U X / α (i + 2) ^ 2 - e.u U (e.E j) / α (i + 2) ^ 2) := fun X h q => by
    have := (w2_on.1 (((w2 p Y T t t' e A ok U k).1 _ _).2 ⟨X, h, q, rfl, rfl⟩)).2.2
    simp only [Fin.prod_univ_three, o0, div_pow, this, El.f]
    field_simp
    ring
  have w1 := congrArg norm (sq _ pV n1)
  rw [norm_pow, norm_prod] at w1
  have w3 := fun j => norm_sub_eq_one_of_ncF c0 c1 F (FE j) (not_le.1 fun l => (H j).2.2.not_ge ((H j).2.1.trans (pow_le_pow_left₀ (by positivity) (max_le (l.trans (Real.le_sqrt_of_sq_le (by nlinarith))) (by
    rw [pow_eq_zero_iff two_ne_zero |>.1 ((sq _ (E j).1 (nE j)).trans (Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _))), sub_zero]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ l)
    rw [w1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => padicAlgCl_norm_sub_le u1 (H j).1))) _)))
  rw [Finset.prod_eq_one fun j _ => w3 j, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at w1
  rw [inv_inv] at t2
  rw [t2] at L
  obtain ⟨x0, x1⟩ := norm_addX_sub_eq_of_small_translation (b := (e.f U).b / α (i + 2) ^ 2) (η := e.w U (mv T (ε ^ p ^ i)⁻¹ e.O) / α (i + 2) ^ 3) Y.odd ((inv_pos.2 p0).trans z0) z1
    (by rw [El.f, sub_div, neg_div]; exact padicAlgCl_norm_sub_le (by rw [norm_neg]; exact (H 1).1) (H 2).1) ((norm_mul _ _).trans_le (mul_le_one₀ (H 1).1 (norm_nonneg _) (H 2).1)) u1 w1 L (by
      simp only [div_pow, (w2_on.1 t1).2.2, El.f]
      field_simp
      ring)
  replace x0 := fun o => x0 (congrArg (· / α (i + 2) ^ 2) o)
  have y := (o1 _ (translate_isPlace ok.1 _) n2).1
  rw [translate_mul_eq_translate_translate, show e.x U = T.af (ε ^ p ^ i) (T.af (ε ^ p ^ i)⁻¹ (e.x U)) by rw [map_inv]; exact ((T.af _).apply_symm_apply _).symm, w2_lt, ← translate_mul_eq_translate_translate] at y
  rw [(addition_formula_scaling _ a0 x0).1, ← spG_snd_unique (h := pV) y (addition_formula_mem_specialization (o1 _ pV n1).1 (o1 _ pV n1).2 _ _ _ x0).1 t3] at x1
  have x2 := padicAlgCl_norm_add_le (x1.trans_le z1.le) u1
  rw [sub_add_cancel] at x2
  have x3 : ‖e.u U (mv T (ε ^ p ^ i * σ) e.O) / α (i + 2) ^ 2 - e.u U (mv T (ε ^ p ^ i * σ) e.O) / α' (i + 2) ^ 2‖ ≤ c := by
    have := mul_le_mul x2 (norm_mul_sub_one_le_of_le₂ (c0.trans_lt c1) r r) (norm_nonneg _) zero_le_one
    rw [← norm_mul, one_mul, ← norm_neg] at this
    refine Eq.trans_le (congrArg _ ?_) (this.trans c0)
    field
  exact z1.ne (x1.symm.trans (norm_sub_eq_one_of_ncF c0 c1 (ncF_of_norm_sub_le c0 c1 (F' (by simpa using padicAlgCl_norm_sub_le x2 (x3.trans c1.le))) x3) F (x1 ▸ c2)))
theorem exists_characterPair_not_fixesConstants (w2 : W2) (sd : SizesBecomeSmall) (sp : W.OneStepIsFrobenius) (pe : EllipticPeriodsLemma) (l1 : L1) (A : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) {s n} {V : Fin n → ValuationSubring T.KK} (sm : IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s)
    (h : ∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ ∀ j, PlaceRelationOverLayer T (t.ker ⊓ t'.ker) (V i) (V j) → i = j) (r0 : 0 < r) (o : ¬ PeriodApproximationCondition t e v ζ 0 r) :
    ∃ τ τ' α σ, IsUnramifiedClassBasis T τ τ' ∧ TendsToPeriod τ e v ζ α ∧ τ σ = 1 ∧ τ' σ = ofAdd 1 ∧ (∀ i j, i ≠ j → AreApartOnHighLevels τ τ' 0 (V i) (V j)) ∧ ¬ fixesConstants τ τ' e α σ := by
  have pe := fun τ τ' (B : IsUnramifiedClassBasis T τ τ') => (pe p Y T τ τ' e B (ker_inf_ker_eq_of_characterPair A B ▸ ok) v ζ na vc z s sm).1
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨c, hc⟩ := pe t t' A (r / p) (by positivity)
  have l : r ≤ ‖c‖ := not_lt.1 fun l => o (lt_mono_of_norm_sub_lt na vc hc (div_le_self r0.le p1.le) (by simpa using l))
  have c0 := r0.trans_le l
  replace hc := lt_mono_of_norm_sub_lt (c' := c) na vc hc (div_le_div_of_nonneg_right l (by positivity)) (by rw [sub_self, norm_zero]; positivity)
  obtain ⟨c', hc'⟩ := pe t' t (ab_symm A) 1 one_pos
  replace hc' := lt_mono_of_norm_sub_lt (c' := 0) (r' := ‖c'‖ + 1) na vc hc' (by simp) (by simp)
  have G : ∀ᶠ j in atTop, ‖((p ^ j : ℕ) : Qb p)‖ * (‖c'‖ + 1) < ‖c‖ / p := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).mul_const (‖c'‖ + 1)
    rw [zero_mul] at this
    simpa only [Nat.cast_pow, norm_pow, padicAlgCl_norm_prime₂] using this.eventually_lt_const (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, ∀ i j, i ≠ j → AreApartOnHighLevels (t / t' ^ n) t' 0 (V i) (V j) from eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_all.2 fun q => eventually_apart_of_not_conjugate A (h i).1 (h j).1 (mt ((h i).2 j) q))
  obtain ⟨j, j1, j2⟩ := (G.and ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually_ge_atTop M)).exists
  have B := characterPair_div_pow A (p ^ j)
  have k := normalizedCoefficient_lt na vc z hc hc' j1
  obtain ⟨α, N, a⟩ := exists_na_norm_pow_mul_eq na vc z sm k (norm_pos_iff.1 c0) (pe _ _ B)
  obtain ⟨σ, hσ⟩ := B.2.2.2.1 (1, ofAdd 1)
  obtain ⟨ε, hε⟩ := B.2.2.2.1 (ofAdd 1, 1)
  obtain ⟨s1, s2⟩ : (t / t' ^ p ^ j) σ = 1 ∧ t' σ = ofAdd 1 := Prod.ext_iff.1 hσ
  obtain ⟨e1, e2⟩ : (t / t' ^ p ^ j) ε = ofAdd 1 ∧ t' ε = 1 := Prod.ext_iff.1 hε
  by_cases C : fixesConstants (t / t' ^ p ^ j) t' e α σ
  swap
  · exact ⟨_, _, α, σ, B, N, s1, s2, hM _ j2, C⟩
  obtain ⟨i, i1, i2⟩ := (G.and (eventually_not_fixesConstants na vc z w2 sd sp l1 B (ker_inf_ker_eq_of_characterPair A B ▸ ok) N s2 e1 e2 C)).exists
  obtain ⟨α', N', a'⟩ := exists_na_norm_pow_mul_eq na vc z sm (normalizedCoefficient_lt na vc z k hc' i1) (norm_pos_iff.1 c0) (pe _ _ (characterPair_div_pow B _))
  refine ⟨_, _, α', _, characterPair_div_pow B _, N', ?_, by rw [map_mul, map_pow, e2, s2, one_pow, one_mul], by rw [div_div, ← pow_add]; exact hM _ (le_add_right j2), i2 α' N' ?_⟩
  · generalize t / t' ^ p ^ j = τ at s1 e1
    simp [s1, s2, e1, e2]
  have q := norm_pos_iff.1 (c0.trans_eq (a' (i + 2)).1.symm)
  rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul q), div_sub_one q, norm_div, (a' _).1, div_le_iff₀' c0, ← div_eq_mul_inv, ← sub_sub_sub_cancel_right _ _ c]
  exact padicAlgCl_norm_sub_le (a _).2 (a' _).2
omit na vc z hp in
theorem surfaceGroupThreePointCase_of (w2 : W.W2) (sd : W.SizesBecomeSmall) (sp : W.OneStepIsFrobenius) (pe : W.EllipticPeriodsLemma) (l1 : W.L1) : W.TowerWithMovingConstants := by
  intro p _ Y T t t' e A ok v ζ na vc z s n V sm h
  obtain ⟨r, o⟩ := not_forall.1 (pe p Y T t t' e A ok v ζ na vc z s sm).2
  obtain ⟨r0, o⟩ := Classical.not_imp.1 o
  exact (not_and_or.1 o).elim (exists_characterPair_not_fixesConstants na vc z w2 sd sp pe l1 A ok sm h r0) (exists_characterPair_not_fixesConstants na vc z w2 sd sp pe l1 (ab_symm A) (inf_comm t.ker _ ▸ ok) sm (inf_comm t.ker _ ▸ h) r0)
end ProPGrothendieck.CurveTowers.U
