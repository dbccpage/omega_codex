import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part03
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.PowerSumsOfRoots
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.WeightsPart04
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution WeightsPart03
variable {ka kb A : Type} [Field ka] [Field kb] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] {l : ℕ} [Fact l.Prime]
theorem fpow {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A} (h : Frb z n g) (m : ℕ) : Frb z (n * m) (g ^ m) := by
  obtain ⟨ph, h1, h2⟩ := h
  refine ⟨ph, h1, ?_⟩
  induction m with
  | zero => intro x y e; obtain rfl : x = y := Subtype.ext e; simp
  | succ m ih =>
    intro x y e
    rw [ih ((g.restrictScalars A).mapIntegralClosure x) y (by rw [← e, pow_succ]; rfl), h2 x _ rfl, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
omit [IsDomain A] in
theorem pq {a : A} {n : ℕ} {z : A →ₐ[ka] kb} (h : z ∈ RationalPointsOfBasicOpen ka kb a n) (j : ℕ) : z ∈ RationalPointsOfBasicOpen ka kb a (n * j) := ⟨h.1, fun b => by
  induction j with
  | zero => simp
  | succ j ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h.2 b]⟩
theorem trace_mul_eq_powerSum_eigenvalues (hP : Pts) (hB : Base ka kb l) {a : A} (ha : Nice ka A a) {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) {n : ℕ} {z : A →ₐ[ka] kb} (h : z ∈ RationalPointsOfBasicOpen ka kb a n)
    {j : ℕ} (hj : 1 ≤ j) : R.tr (n * j) z = psm (R.ev n z) j := by
  have p := (hP ka kb l A hB ha.2.1).2.2 a
  obtain ⟨⟨g, hg⟩, k⟩ := p n ha z h
  rw [LadicGaloisSystem.tr, (k g R hg hR).2, ((p _ ha z (pq h j)).2 _ R (fpow hg j) hR).2, psm, ← TracePowRoots.trace_pow_roots _ j hj,
    ← Matrix.trace_eq_sum_roots_charpoly, ← inv_pow, map_pow, Units.val_pow_eq_pow_val]
theorem isFunField_ratFunc : B.IsFunField ka (RatFunc ka) := by
  have hT : Transcendental ka (RatFunc.X : RatFunc ka) := RatFunc.transcendental_X
  have hX : ¬ ∃ c, (RatFunc.X : RatFunc ka) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    refine hT ?_
    rw [hc, ← RatFunc.algebraMap_eq_C]; exact isAlgebraic_algebraMap c
  refine ⟨⟨{RatFunc.X}, ?_⟩, ⟨RatFunc.X, hT, RatFunc.isAlgebraic_adjoin_simple_X' _ hX⟩, ?_⟩
  · rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  · intro a ha
    by_contra hn
    refine RatFunc.transcendental_of_ne_C a ?_ ha
    rintro ⟨c, rfl⟩
    exact hn ⟨c, (RatFunc.algebraMap_eq_C (K := ka)) ▸ rfl⟩
variable [Finite ka]
theorem av (p : ka[X]) (t : kb) (n : ℕ) : aeval (t ^ Nat.card ka ^ n) p = aeval t p ^ Nat.card ka ^ n := by
  have := Fintype.ofFinite ka
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, ← ih, Nat.card_eq_fintype_card]
    exact aeval_algHom_apply (FiniteField.frobeniusAlgHom ka kb) _ p
theorem inj : Function.Injective fun t : kb => t ^ Nat.card ka := by
  have := Fintype.ofFinite ka
  rw [Nat.card_eq_fintype_card]; exact (FiniteField.frobeniusAlgHom ka kb).toRingHom.injective
theorem fin {n : ℕ} (hn : 1 ≤ n) : {t : kb | t ^ Nat.card ka ^ n = t}.Finite := by
  have := FiniteField.X_pow_card_pow_sub_X_ne_zero kb (n := n) (by omega) (Finite.one_lt_card (α := ka))
  exact (finite_setOf_isRoot this).subset fun t ht => by simpa [sub_eq_zero] using ht
omit [IsDomain A] [Finite ka] in
theorem zv (e : ka[X] ≃ₐ[ka] A) (z : A →ₐ[ka] kb) (a : A) : z a = aeval (z (e X)) (e.symm a) := by
  rw [aeval_algHom_apply, aeval_algHom_apply]; simp
omit [IsDomain A] in
theorem sm {M : Type} [AddCommMonoid M] (e : ka[X] ≃ₐ[ka] A) (a : A) {n : ℕ} (hn : 1 ≤ n) (G : kb → M) :
    ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), G t = (∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, G (z (e X))) +
      ∑ t ∈ (fin (ka := ka) (kb := kb) hn).toFinset with aeval t (e.symm a) = 0, G t := by
  have : ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, G (z (e X)) = ∑ᶠ t ∈ (((fin (ka := ka) (kb := kb) hn).toFinset.filter fun t => ¬ aeval t (e.symm a) = 0 : Finset kb) : Set kb), G t := by
    refine finsum_mem_eq_of_bijOn (fun z => z (e X)) ⟨fun z hz => ?_, fun z _ z' _ h => ?_, fun t ht => ?_⟩ fun _ _ => rfl
    · simpa [← zv] using ⟨hz.2 _, hz.1⟩
    · ext b; rw [zv e z, zv e z', show z (e X) = z' (e X) from h]
    · simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at ht
      refine ⟨(aeval t).comp e.symm.toAlgHom, ⟨ht.2, fun b => ?_⟩, by simp⟩
      exact (av _ t n).symm.trans (by rw [ht.1]; rfl)
  rw [this, finsum_mem_coe_finset, add_comm, Finset.sum_filter_add_sum_filter_not]
  exact finsum_mem_eq_finite_toFinset_sum G (fin hn)
theorem good (hP : Pts) (h4 : F4) (hB : Base ka kb l) (e : ka[X] ≃ₐ[ka] A) {a : A} (ha : Nice ka A a) {N : ℕ} (R : Fin N → LadicGaloisSystem l A) (c ga : Fin N → LadicAlgebraicClosure₂ l)
    (hR : ∀ i, (R i).IsNormalizedPureSystem ka kb a) (io : LadicAlgebraicClosure₂ l →+* ℂ) (F : ℕ → kb → LadicAlgebraicClosure₂ l) (hF : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, F n (z (e X)) = ∑ i, c i * ga i ^ n * (R i).tr n z)
    (C : ℝ) (hC : ∀ n, 1 ≤ n → ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), ‖io (F n t)‖ ^ 2 ≤ C * (Nat.card ka : ℝ) ^ (2 * n))
    {n : ℕ} (hn : 1 ≤ n) {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) (B : Multiset (LadicAlgebraicClosure₂ l)) (h0 : 0 ∉ B) (hb : ∀ j, 1 ≤ j → F (n * j) (z (e X)) = -psm B j)
    (sy : B.map io = B.map fun b => ((Nat.card ka : ℝ) : ℂ) ^ n / star (io b)) :
    F n (z (e X)) = ∑ i with ‖io (ga i)‖ ^ 2 = Nat.card ka, c i * ga i ^ n * (R i).tr n z := by
  have q0 : (0 : ℝ) < Nat.card ka := by exact_mod_cast Nat.card_pos
  set q : ℝ := (Nat.card ka : ℝ) with hq
  have hi := h4 ka kb l A a 1 N R c ga io C √q hB ha (by rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]; simp) hR (Real.sqrt_nonneg _) fun m hm => by
    rw [Real.sq_sqrt q0.le, pow_one, ← hq, ← sq, ← pow_mul]
    refine le_trans ?_ (hC m hm)
    rw [sm e a hm, finsum_mem_congr rfl fun z hz => by rw [← hF m hm z hz]]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have sp (m) (hm : 1 ≤ m) (hz : z ∈ RationalPointsOfBasicOpen ka kb a m) : F m (z (e X)) = ∑ i with ‖io (ga i)‖ ^ 2 = q, c i * ga i ^ m * (R i).tr m z +
      ∑ i with ‖io (ga i)‖ ^ 2 < q, c i * ga i ^ m * (R i).tr m z := by
    rw [hF m hm z hz, ← add_zero (_ + _), ← hi m hm z hz]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : √q < ‖io (ga i)‖ ↔ q < ‖io (ga i)‖ ^ 2 := by rw [← not_le, ← not_le, Real.le_sqrt (norm_nonneg _) q0.le]
    simp only [this]
    rcases lt_trichotomy (‖io (ga i)‖ ^ 2) q with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have ps (i j) (hj : 1 ≤ j) : c i * ga i ^ (n * j) * (R i).tr (n * j) z = c i * psm (((R i).ev n z).map (ga i ^ n * ·)) j := by
    rw [trace_mul_eq_powerSum_eigenvalues hP hB ha (hR i).2.2.1 hz hj]; simp [psm, mul_pow, Multiset.sum_map_mul_left, pow_mul, mul_assoc]
  have nm (i) : ∀ x ∈ ((R i).ev n z).map (ga i ^ n * ·), ‖io x‖ ^ 2 = (‖io (ga i)‖ ^ 2) ^ n := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    have := (hR i).2.2.2 io n hn z hz.1 y hy
    rw [map_mul, norm_mul, mul_pow, this, map_pow, norm_pow]; simp [← pow_mul, mul_comm]
  have := mid io {i | ‖io (ga i)‖ ^ 2 = q} {i | ‖io (ga i)‖ ^ 2 < q} c (fun i => ((R i).ev n z).map (ga i ^ n * ·)) B (q ^ n) (by positivity)
    (fun j hj => by rw [← hb j hj, sp _ (Nat.mul_pos hn hj) (pq hz j)]; simp only [ps _ j hj])
    (fun i hi x hx => by rw [nm i x hx, (Finset.mem_filter.1 hi).2])
    (fun i hi x hx => by rw [nm i x hx]; exact pow_lt_pow_left₀ (Finset.mem_filter.1 hi).2 (by positivity) (by omega)) h0 (by rw [sy]; push_cast; rfl)
  simp only [← ps _ 1 le_rfl, mul_one] at this
  rw [sp n hn hz, this, add_zero]
end PadicSections.G.PurityGeneralLinear.WeightsPart04
