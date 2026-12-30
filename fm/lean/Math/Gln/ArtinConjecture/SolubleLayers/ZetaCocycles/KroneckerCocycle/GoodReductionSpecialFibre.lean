import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionSize
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Good
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {f f' f₀ : (J → ℂ) → ℂ} {a x y z : J → ℂ}
  {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

variable (L H ι) in
def IntegralNormalisedThetaSet : Set ((J → ℂ) → ℂ) := {f | f ∈ N L H ∧ ∀ z ∈ tor L, ‖ι (f z)‖ ≤ 1}

variable (L H ι) in
def size (z : J → ℂ) : ℝ := sSup ((fun f => ‖ι (f z)‖) '' IntegralNormalisedThetaSet L H ι)

theorem size_nonneg : 0 ≤ size L H ι z := Real.sSup_nonneg (forall_mem_image.2 fun _ _ => norm_nonneg _)

theorem mul_add_sub_mem_integralTheta (hf : f ∈ IntegralNormalisedThetaSet L H ι) (hf' : f' ∈ IntegralNormalisedThetaSet L H ι) (hx : x ∈ tor L) : (fun y => f (x + y) * f' (x - y)) ∈ IntegralNormalisedThetaSet L (2 • H) ι :=
  ⟨N_right hf.1 hf'.1 x, fun _ hy => (complexPadicIntegers ι).mul_mem (hf.2 _ (add_mem hx hy)) (hf'.2 _ (sub_mem hx hy))⟩

def Noeth {T : Type} [AddCommGroup T] (A : Set T) : Prop :=
  ∃ rk : Set T → ℕ, Monotone rk ∧ ∀ (a : T) (C : Set T), ∀ x ∈ C, x + a ∈ A → rk {y ∈ C | y + a ∉ A} < rk C

open Pointwise in
theorem Noeth.meet {T : Type} [AddCommGroup T] (div : ∀ (x : T) (n : ℕ), n ≠ 0 → ∃ y, n • y = x) {A B : Set T}
    (hA : Noeth A) (hB : Noeth B) (A0 : A.Nonempty) (B0 : B.Nonempty) (t : T) : ∃ x ∈ A, x + t ∈ B := by
  by_contra! dis
  obtain ⟨ra, ma, la⟩ := hA; obtain ⟨rb, mb, lb⟩ := hB
  let P (C : Set T) := ∀ a, (∀ x ∈ C, x + a ∉ A) ∨ ∀ x ∈ C, x + (a + t) ∉ B
  have k (C : Set T) : ∃ F : Set (Set T), F.Finite ∧ ∀ D ⊆ C, P D → ∃ E ∈ F, P E ∧ D ⊆ E := by
    induction hn : ra C + rb C using Nat.strong_induction_on generalizing C with | _ n ih
    subst hn
    by_cases c : P C
    · exact ⟨{C}, by simp, fun D h _ => ⟨C, rfl, c, h⟩⟩
    simp only [P] at c; push Not at c
    obtain ⟨a, ⟨x, hx, u⟩, y, hy, v⟩ := c
    obtain ⟨F, f, h⟩ := ih _ (Nat.add_lt_add_of_lt_of_le (la _ C x hx u) (mb (sep_subset _ _))) _ rfl
    obtain ⟨F', f', h'⟩ := ih _ (Nat.add_lt_add_of_le_of_lt (ma (sep_subset _ _)) (lb _ C y hy v)) _ rfl
    exact ⟨_, f.union f', fun D l d => (d a).elim (fun q => (h D (fun x m => ⟨l m, q x m⟩) d).imp fun _ e => ⟨.inl e.1, e.2⟩)
      fun q => (h' D (fun x m => ⟨l m, q x m⟩) d).imp fun _ e => ⟨.inr e.1, e.2⟩⟩
  obtain ⟨F, f, h⟩ := k univ
  obtain ⟨C, ⟨-, hC, C0⟩, m⟩ := (f.sep fun E => P E ∧ {0} ⊆ E).exists_maximal
    (h {0} (subset_univ _) fun a => by simpa using imp_iff_not_or.1 (dis a))
  have tr {C} (hC : P C) (b : T) : P (b +ᵥ C) := fun a => (hC (b + a)).imp
    (by rintro q _ ⟨x, hx, rfl⟩; convert q x hx using 2; simp only [vadd_eq_add]; abel)
    (by rintro q _ ⟨x, hx, rfl⟩; convert q x hx using 2; simp only [vadd_eq_add]; abel)
  have fin : (AddAction.orbit T C).Finite := f.subset <| range_subset_iff.2 fun b => by
    obtain ⟨E, e, hE, l⟩ := h _ (subset_univ _) (tr hC b)
    obtain ⟨E', e', hE', l'⟩ := h _ (subset_univ _) (tr hE (-b))
    have q := (vadd_set_subset_iff_subset_neg_vadd_set.1 l).trans l'
    rwa [l.antisymm (subset_vadd_set_iff.2 (l'.trans (m ⟨e', hE', C0.trans q⟩ q)))]
  have all (x) : x ∈ C := by
    obtain ⟨y, e⟩ := div x (AddAction.stabilizer T C).index (by
      rw [AddAction.index_stabilizer]; exact ncard_ne_zero_of_mem (AddAction.mem_orbit_self C) fin)
    have : x +ᵥ C = C := e ▸ (AddAction.stabilizer T C).nsmul_index_mem y
    exact this.le ⟨0, C0 rfl, add_zero x⟩
  obtain ⟨a, ha⟩ := A0; obtain ⟨b, hb⟩ := B0
  exact (hC 0).elim (· a (all _) (by simpa)) (· (b - t) (all _) (by simpa))

variable (ι) in
theorem exists_red : ∃ (κ : Type) (_ : Field κ) (r : complexPadicIntegers ι →+* κ), ∀ a, r a ≠ 0 ↔ ‖ι a‖ = 1 := by
  let P : Ideal (complexPadicIntegers ι) := ⟨⟨⟨{a | ‖ι a‖ < 1}, fun a b => (v_add _ _).trans_lt (max_lt a b)⟩, by simp⟩,
    fun c a h => (v_mul c.2 le_rfl).trans_lt ((one_mul _).trans_lt h)⟩
  obtain ⟨Q, _, l⟩ := P.exists_le_maximal (P.ne_top_iff_one.2 (by simp [P]))
  refine ⟨_, Ideal.Quotient.field Q, Ideal.Quotient.mk Q, fun a =>
    ⟨fun h => le_antisymm a.2 (not_lt.1 fun c => h (Ideal.Quotient.eq_zero_iff_mem.2 (l c))), fun h => ?_⟩⟩
  exact ((IsUnit.of_mul_eq_one (a := a) ⟨a.1⁻¹, show ‖ι _‖ ≤ 1 by simp [h]⟩
    (Subtype.ext (mul_inv_cancel₀ fun e => by simp [e] at h))).map _).ne_zero

open Polynomial in
theorem exists_avoid {I : Type} (s : Finset I) (u : I → ℂ) (hu : ∀ i ∈ s, ‖ι (u i)‖ ≤ 1) :
    ∃ c, ‖ι c‖ ≤ 1 ∧ ∀ i ∈ s, ‖ι (c + u i)‖ = 1 := by
  classical
  obtain ⟨c, e⟩ := IsAlgClosed.exists_root (X * ∏ i ∈ s, (X + C (u i)) - C 1) (natDegree_pos_iff_degree_pos.1 (by
    rw [natDegree_sub_C, natDegree_X_mul (Finset.prod_ne_zero_iff.2 fun i _ => X_add_C_ne_zero _)]; simp)).ne'
  have e : c * ∏ i ∈ s, (c + u i) = 1 := by simpa [eval_prod, sub_eq_zero] using e
  have c1 : ‖ι c‖ ≤ 1 := not_lt.1 fun l => by
    have : 1 ≤ ∏ i ∈ s, ‖ι (c + u i)‖ := Finset.one_le_prod₀ fun i hi => by
      rw [map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ((hu i hi).trans_lt l).ne']; exact le_max_of_le_left l.le
    have e := congrArg (‖ι ·‖) e
    simp only [map_mul, map_prod, norm_mul, norm_prod, map_one, norm_one] at e; nlinarith
  have m (i hi) := (complexPadicIntegers ι).add_mem c1 (hu i hi)
  refine ⟨c, c1, fun i hi => le_antisymm (m i hi) ?_⟩
  have := v_mul c1 (v_mul (le_refl ‖ι (c + u i)‖) ((complexPadicIntegers ι).prod_mem fun k hk => m k (s.erase_subset i hk)))
  rwa [s.mul_prod_erase (c + u ·) hi, e, map_one, norm_one, one_mul, mul_one] at this

namespace Hyp
variable (Y : Hyp L ι) (h : IsPol L H)
include Y h

theorem greatest (z) : IsGreatest ((fun f => ‖ι (f z)‖) '' IntegralNormalisedThetaSet L H ι) (size L H ι z) := by
  obtain ⟨r, x, b, m, -, e⟩ := Y.exists_basis h le_rfl
  obtain ⟨g, hg, mx⟩ := exists_max_image (insert 0 (range b)) (fun f => ‖ι (f z)‖) (toFinite _) (by simp)
  have : IsGreatest ((fun f => ‖ι (f z)‖) '' IntegralNormalisedThetaSet L H ι) ‖ι (g z)‖ := by
    refine ⟨⟨g, ?_, rfl⟩, forall_mem_image.2 fun f hf => ?_⟩
    · obtain rfl | ⟨i, rfl⟩ := hg; exacts [⟨zero_mem _, by simp⟩, (m i).2]
    · rw [e f hf.1]
      exact v_sum (norm_nonneg _) fun i => (v_mul (hf.2 _ (two_le (m i).1)) (mx _ (.inr ⟨i, rfl⟩))).trans (one_mul _).le
  rwa [size, this.csSup_eq]

theorem attained (z) : ∃ f ∈ IntegralNormalisedThetaSet L H ι, ‖ι (f z)‖ = size L H ι z := (Y.greatest h z).1
theorem le_size (hf : f ∈ IntegralNormalisedThetaSet L H ι) (z) : ‖ι (f z)‖ ≤ size L H ι z := (Y.greatest h z).2 ⟨f, hf, rfl⟩
theorem size_le (hz : z ∈ tor L) : size L H ι z ≤ 1 := let ⟨_, hf, e⟩ := Y.attained h z; e ▸ hf.2 z hz

theorem le_mul_size (hf : f ∈ N L H) {r} (hr : Bd L ι f r) (z) : ‖ι (f z)‖ ≤ r * size L H ι z := by
  obtain ⟨_, x, b, m, -, e⟩ := Y.exists_basis h le_rfl
  rw [e f hf]
  exact v_sum (mul_nonneg ((norm_nonneg _).trans (hr 0 (zero_mem _))) size_nonneg) fun i => v_mul (hr _ (m i).1) (Y.le_size h (m i).2 z)

theorem exists_le (hf : f ∈ N L H) : ∃ C, ∀ z, ‖ι (f z)‖ ≤ C * size L H ι z :=
  (Y.bounded h hf).exists.imp fun _ hC => Y.le_mul_size h hf fun x hx => hC x (two_le hx)

theorem size_pos (z) : 0 < size L H ι z := size_nonneg.lt_of_ne' fun e => by
  obtain ⟨f, hf, n⟩ := N_ne h z; obtain ⟨C, hC⟩ := Y.exists_le h hf
  simpa [e, n] using hC z

theorem parallel (x y) : size L H ι (x + y) * size L H ι (x - y) ≤ size L (2 • H) ι y * size L (2 • H) ι x := by
  obtain ⟨f, hf, e⟩ := Y.attained h (x + y); obtain ⟨g, hg, e'⟩ := Y.attained h (x - y)
  have h2 := h.nsmul two_ne_zero
  rw [← e, ← e', ← norm_mul, ← map_mul]
  exact Y.le_mul_size h2 (N_left hf.1 hg.1 y) (fun t ht => Y.le_size h2 (mul_add_sub_mem_integralTheta hf hg (two_le ht)) y) x

theorem exists_one : ∃ f ∈ IntegralNormalisedThetaSet L H ι, ∃ x ∈ tor L, f x = 1 := by
  obtain ⟨_, x, b, m, d, e⟩ := Y.exists_basis h le_rfl
  obtain ⟨f, hf, n⟩ := N_ne h 0
  obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e f hf 0 ▸ n :)
  exact ⟨b i, (m i).2, x i, two_le (m i).1, by simp [d]⟩

theorem double (z : J → ℂ) : size L (2 • H) ι (2 • z) ≤ size L (2 • 2 • H) ι z ^ 2 := by
  have h2 := h.nsmul two_ne_zero
  obtain ⟨f, hf, x, hx, e⟩ := Y.exists_one h
  have := Y.le_size h2 (mul_add_sub_mem_integralTheta hf hf hx) 0
  simp only [add_zero, sub_zero, e, mul_one, map_one, norm_one] at this
  rw [two_nsmul z, sq]
  exact (le_mul_of_one_le_right size_nonneg (by rwa [sub_self])).trans (Y.parallel h2 z z)

theorem lower : ∃ c > 0, ∀ z ∈ tor L, c ≤ size L (4 • H) ι z := by
  have h4 := h.nsmul four_ne_zero
  have h8 := h.nsmul (m := 8) (by simp)
  have k : ∀ f ∈ N L (8 • H), ∀ᶠ C in atTop, ∀ z, ‖ι (f z)‖ ≤ C * size L (4 • H) ι z ^ 2 := by
    rintro _ ⟨θ, m, rfl⟩
    refine Submodule.mul_induction_on (h.mul_eq.ge m) (fun a ha b hb => ?_) fun a b ha hb => ?_
    · obtain ⟨A, hA⟩ := Y.exists_le h4 ⟨a, ha, rfl⟩; obtain ⟨B, hB⟩ := Y.exists_le h4 ⟨b, hb, rfl⟩
      filter_upwards [eventually_ge_atTop (A * B)] with C hC z
      rw [add_smul 4 4 H, normalisedValueMap_apply, normalisedValue_mul]
      exact (v_mul (hA z) (hB z)).trans (by rw [mul_mul_mul_comm, ← sq]; gcongr)
    · filter_upwards [ha, hb] with C ha hb z
      rw [map_add]; exact (v_add _ _).trans (max_le (ha z) (hb z))
  obtain ⟨_, t, b, ht, m, e⟩ := N_basis h8
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => k _ (m i))).exists
  refine ⟨1 / C ^ 2, by positivity, fun z ⟨n, n0, hz⟩ => ?_⟩
  obtain ⟨_, ⟨x, hx : _ ∈ L, rfl⟩, mx⟩ := exists_min_image _ id (finite_image h.lat (size L (4 • H) ι) (fun x hx a ha =>
    congrArg sSup (image_congr fun f hf => by
      rw [N_period h4 hf.1 ha x, map_mul, norm_mul, h4.norm_phase hx (mem_tors ha), one_mul])) n0) ⟨_, z, hz, rfl⟩
  refine le_trans ?_ (mx _ ⟨z, hz, rfl⟩)
  have a : size L (8 • H) ι x ≤ C * size L (4 • H) ι x := by
    obtain ⟨f, hf, q⟩ := Y.attained h8 x
    rw [← q, e f hf.1]
    exact v_sum (mul_nonneg C0.le size_nonneg) fun i => (v_mul (hf.2 _ (two_le (ht i))) (hC i x)).trans (by
      rw [one_mul]; gcongr; exact pow_le_of_le_one size_nonneg (Y.size_le h4 ⟨n, n0, hx⟩) two_ne_zero)
  have b := Y.double (h.nsmul two_ne_zero) x
  simp only [smul_smul, Nat.reduceMul] at b
  have c := (mx _ ⟨2 • x, show _ ∈ L by rw [smul_comm]; exact nsmul_mem hx _, rfl⟩).trans (b.trans (pow_le_pow_left₀ size_nonneg a 2))
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by simp only [id] at c ⊢; linarith) (Y.size_pos h4 x)

theorem near_one {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) : ∀ᶠ e : ℕ in atTop, ∀ z ∈ tor L, ρ < size L (2 ^ e • H) ι z := by
  obtain ⟨c, c0, hc⟩ := Y.lower h
  have k (e : ℕ) : ∀ z ∈ tor L, c ≤ size L (2 ^ (e + 2) • H) ι z ^ 2 ^ e := by
    induction e with intro z hz
    | zero => rw [pow_zero, pow_one]; exact hc z hz
    | succ e ih =>
      refine (ih _ (nsmul_mem hz 2)).trans ?_
      rw [pow_succ' 2 e, pow_mul]
      exact pow_le_pow_left₀ size_nonneg (by
        simpa only [pow_succ' 2, mul_smul] using Y.double (h.nsmul (pow_ne_zero (e + 1) two_ne_zero)) z) _
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_lt_const c0] with e he z hz
  exact lt_of_pow_lt_pow_left₀ _ size_nonneg (he.trans_le (k e z hz))

theorem free_two : ∀ᶠ e : ℕ in atTop, ∀ z ∈ two L, size L (2 ^ e • H) ι z = 1 := by
  obtain ⟨j, n⟩ := Y.alg
  obtain ⟨s, hs⟩ := (over_all j Y.odd Y.cm h).exists
  obtain ⟨ϖ, -, l, D⟩ := discrete j s
  simp only [← n] at l D
  generalize unr j s = K at hs D
  obtain ⟨R, hR⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := ℂ))
  have lin {a} (ha : a ∈ K) (b) : (R (a * b) : ℂ) = a * R b := congrArg Subtype.val (R.map_smul ⟨a, ha⟩ b)
  filter_upwards [Y.near_one h (norm_nonneg _) l] with k hk z hz
  have h := h.nsmul (pow_ne_zero k two_ne_zero); have hs := hs k
  generalize 2 ^ k • H = H at h hs hk
  obtain ⟨_, x, b, m, d, e⟩ := Y.exists_basis h le_rfl
  have q : ∀ f ∈ N L H, f z = ∑ i, f (x i) * R (b i z) := by
    rintro _ ⟨θ, hθ, rfl⟩
    replace hθ := hs hθ
    induction hθ using Submodule.span_induction with
    | mem θ hθ =>
      have := lin (hθ.2 z hz) 1
      rw [hR, OneMemClass.coe_one, mul_one] at this
      rw [normalisedValueMap_apply, ← this, e (normalisedValue H θ) ⟨θ, hθ.1, rfl⟩ z, map_sum, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ => lin (hθ.2 _ (m i).1) _
    | zero => simp [normalisedValue]
    | add _ _ _ _ a b => simp only [map_add, Pi.add_apply, a, b, add_mul, Finset.sum_add_distrib]
    | smul _ _ _ a => simp only [map_smul, Pi.smul_apply, a, smul_mul_assoc, Finset.smul_sum]
  refine (Y.size_le h (two_le hz)).eq_of_not_lt fun lt => (hk z (two_le hz)).not_ge ?_
  obtain ⟨f, hf, a⟩ := Y.attained h z
  rw [← a, e f hf.1]
  exact v_sum (norm_nonneg _) fun i => (v_mul (hf.2 _ (two_le (m i).1))
    (D _ (by rw [q _ (m i).2.1]; simp [d]) ((Y.le_size h (m i).2 z).trans_lt lt))).trans (one_mul _).le

theorem free : ∃ m : ℕ, m ≠ 0 ∧ ∀ z ∈ tor L, ∃ f ∈ IntegralNormalisedThetaSet L (m • H) ι, ‖ι (f z)‖ = 1 := by
  obtain ⟨e, he⟩ := eventually_atTop.1 (Y.free_two h)
  have P (k : ℕ) := h.nsmul (pow_ne_zero k two_ne_zero)
  refine ⟨2 ^ (e + 1), by positivity, fun z hz => ?_⟩
  convert Y.attained (P (e + 1)) z
  refine ((Y.size_le (P _) hz).eq_of_not_lt fun lt => ?_).symm
  obtain ⟨k, hk, l⟩ := (((tendsto_add_atTop_nat 1).eventually (Y.near_one h size_nonneg lt)).and (eventually_ge_atTop e)).exists
  refine (hk z hz).not_ge ?_; clear hk
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k l ih =>
    obtain ⟨f, hf, a⟩ := Y.attained (P (k + 2)) z
    rw [add_comm, pow_add, mul_smul] at hf
    obtain ⟨s, hs⟩ := Y.decompose (P k) hf.1
    obtain ⟨q, -, u, v⟩ := hs z hz
    have b := Y.le_size (P k) ⟨q.1.2, fun y => Y.dense (P k) q.1.2 (u 1 fun x hx => hf.2 x (two_le hx))⟩ (2 • z + q.2)
    have c := Y.parallel (P k) z (z + q.2)
    rw [sub_add_cancel_left, he k l _ (neg_mem q.2.2), mul_one, ← add_assoc, ← two_nsmul, smul_smul, ← pow_succ'] at c
    exact a.ge.trans <| v.trans <| b.trans <| c.trans <|
      (mul_le_of_le_one_left size_nonneg (Y.size_le (P _) (add_mem hz (two_le q.2.2)))).trans ih

theorem noeth (hf : f ∈ IntegralNormalisedThetaSet L H ι) : Noeth {x : tor L | ‖ι (f x)‖ = 1} := by
  obtain ⟨n, n0, fr⟩ := Y.free h
  obtain ⟨r, t, b, m, -, e⟩ := Y.exists_basis ((h.nsmul n0).nsmul two_ne_zero) le_rfl
  obtain ⟨κ, _, R, hR⟩ := exists_red ι
  let φ (x : tor L) (i : Fin r) : κ := R ⟨b i x, (m i).2.2 x x.2⟩
  refine ⟨fun C => Module.finrank κ (Submodule.span κ (φ '' C)), fun _ _ l => Submodule.finrank_mono (Submodule.span_mono (image_mono l)),
    fun a C x hx (u : ‖ι (f (x + a))‖ = 1) => Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (image_mono (sep_subset _ _))) fun le => ?_)⟩
  obtain ⟨g, hg, g1⟩ := fr _ (sub_mem x.2 a.2)
  have I (y hy) := (mul_add_sub_mem_integralTheta (f := f ^ n) (x := y) ⟨N_pow hf.1 n, fun z hz => (complexPadicIntegers ι).pow_mem (hf.2 z hz) n⟩ hg hy).2 a a.2
  let l : (Fin r → κ) →ₗ[κ] κ := ∑ i, R ⟨_, I (t i) (two_le (m i).1)⟩ • LinearMap.proj i
  have k (y : tor L) : l (φ y) ≠ 0 ↔ ‖ι ((f ^ n) (y + a) * g (y - a))‖ = 1 := by
    simp only [l, φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ← R.map_mul, ← map_sum R, hR]
    rw [e _ (N_left (N_pow hf.1 n) hg.1 a) y, AddSubmonoidClass.coe_finsetSum]; rfl
  refine (k x).2 (by simp [u, g1]) (le.trans (c := LinearMap.ker l) (Submodule.span_le.2 ?_) (Submodule.subset_span ⟨x, hx, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  refine by_contra fun c => ((k y).1 c).not_lt ((v_mul le_rfl (hg.2 _ (sub_mem y.2 a.2))).trans_lt ?_)
  simpa using pow_lt_one₀ (norm_nonneg _) ((hf.2 _ (add_mem y.2 a.2)).lt_of_ne hy.2) n0

theorem meet {L' : Submodule ℤ (J → ℂ)} (e : tors L' = tors L) (h' : IsPol L' H') (hf : f ∈ IntegralNormalisedThetaSet L H ι) (hf' : f' ∈ IntegralNormalisedThetaSet L' H' ι)
    (hx : x ∈ tor L) (hy : y ∈ tor L) (u : ‖ι (f x)‖ = 1) (v : ‖ι (f' y)‖ = 1) (ha : a ∈ tor L) :
    ∃ z ∈ tor L, ‖ι (f z)‖ = 1 ∧ ‖ι (f' (z + a))‖ = 1 := by
  have B := noeth ⟨Y.odd, Y.alg, e ▸ Y.cm.one, e ▸ Y.cm.mul⟩ h' hf'
  rw [show tor L' = tor L from SetLike.ext' e] at B
  obtain ⟨z, hz⟩ := (Y.noeth h hf).meet (fun x n hn => let ⟨y, hy, e⟩ := tor_div x.2 hn; ⟨⟨y, hy⟩, Subtype.ext e⟩) B
    ⟨⟨x, hx⟩, u⟩ ⟨⟨y, hy⟩, v⟩ ⟨a, ha⟩
  exact ⟨z, z.2, hz⟩

theorem unit_two (s : Finset (J → ℂ)) (hs : ∀ z ∈ s, z ∈ tor L) : ∃ f ∈ IntegralNormalisedThetaSet L (2 • H) ι, ∀ z ∈ s, ‖ι (f z)‖ = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ⟨zero_mem _, by simp⟩, by simp⟩
  | insert z s _ ih =>
    simp only [Finset.forall_mem_insert] at hs ⊢
    obtain ⟨f, hf, f1⟩ := ih hs.2
    rcases (hf.2 z hs.1).eq_or_lt with l | l
    · exact ⟨f, hf, l, f1⟩
    obtain ⟨g, hg, g1⟩ : ∃ g ∈ IntegralNormalisedThetaSet L (2 • H) ι, ‖ι (g z)‖ = 1 := by
      obtain ⟨g, hg, x, hx, e⟩ := Y.exists_one h
      obtain ⟨y, hy, u, v⟩ := Y.meet h rfl h hg hg hx hx (by simp [e]) (by simp [e]) (add_mem hs.1 hs.1)
      exact ⟨_, mul_add_sub_mem_integralTheta hg hg (add_mem hy hs.1), by simp [add_assoc, u, v]⟩
    obtain ⟨c, c1, hc⟩ := exists_avoid (ι := ι) s (fun y => g y / f y) fun y hy => by simpa [f1 y hy] using hg.2 y (hs.2 y hy)
    refine ⟨fun y => c * f y + g y, ⟨add_mem (Submodule.smul_mem _ c hf.1) hg.1,
      fun y hy => (complexPadicIntegers ι).add_mem ((complexPadicIntegers ι).mul_mem c1 (hf.2 y hy)) (hg.2 y hy)⟩, ?_, fun y hy => ?_⟩
    · have : ‖ι (c * f z)‖ < ‖ι (g z)‖ := (v_mul c1 le_rfl).trans_lt (by rwa [one_mul, g1])
      rw [map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, g1]
    · have := hc y hy
      rwa [add_div' _ _ _ fun e => by simpa [e] using f1 y hy, map_div₀, norm_div, f1 y hy, div_one] at this

end Hyp
end ArtinSoluble.Z.K.Good
