import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Kaplansky
open Filter Topology ArtinSoluble.L
open scoped Nat
namespace ArtinSoluble.X.CohomologyInFamilies.Conn
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {G K : Type} [CommGroup G] [NormedField K] [IsUltrametricDist K] {n : ℕ} {r s B M ε : ℝ} {f g u : G → K}

def diff (a : G) : (G → K) →ₗ[K] G → K := .funLeft K K (· * a) - .id
theorem diff_apply (a x : G) : diff a f x = f (x * a) - f x := rfl
def DifferencesBounded (B : ℝ) : ℕ → (G → K) → Prop
  | 0, f => ∀ x, ‖f x‖ ≤ B
  | n + 1, f => ∀ a, DifferencesBounded B n (diff a f)
theorem DifferencesBounded.mono (h : DifferencesBounded B n f) (le : B ≤ M) : DifferencesBounded M n f := by
  induction n generalizing f with | zero => exact fun x => (h x).trans le | succ n ih => exact fun a => ih (h a)
theorem DifferencesBounded.of_le (h : ∀ x, ‖f x‖ ≤ B) : DifferencesBounded B n f := by
  induction n generalizing f with | zero => exact h | succ n ih => exact fun a => ih fun x => Pow.sub_le (h (x * a)) (h x) rfl
theorem DifferencesBounded.add (h : DifferencesBounded B n f) (k : DifferencesBounded B n g) : DifferencesBounded B n (f + g) := by
  induction n generalizing f g with
  | zero => exact fun x => Pow.add_le (h x) (k x) rfl
  | succ n ih => intro a; rw [map_add]; exact ih (h a) (k a)
theorem DifferencesBounded.shift (h : DifferencesBounded B n f) (b : G) : DifferencesBounded B n fun x => f (x * b) := by
  induction n generalizing f with
  | zero => exact fun x => h _
  | succ n ih => intro a; convert ih (h a) using 1; ext; simp only [diff_apply, mul_right_comm]
theorem isClosed_dn : IsClosed {f : G → K | DifferencesBounded B n f} := by
  induction n with simp only [DifferencesBounded, Set.setOf_forall]
  | zero => exact isClosed_iInter fun x => isClosed_le (continuous_apply x).norm continuous_const
  | succ n ih => exact isClosed_iInter fun a => ih.preimage (continuous_pi fun x => (continuous_apply (x * a)).sub (continuous_apply x))

def Bd (r B : ℝ) (f : G → K) : Prop := ∀ n, DifferencesBounded (B * r ^ n) n f
theorem bd_iff : Bd r B f ↔ (∀ x, ‖f x‖ ≤ B) ∧ ∀ a, Bd r (B * r) (diff a f) := by
  rw [Bd, ← Nat.and_forall_add_one]
  simp only [Bd, DifferencesBounded, pow_zero, mul_one, pow_succ', mul_assoc]
  exact and_congr_right' forall_comm
namespace Bd
theorem nonneg (h : Bd r B f) : 0 ≤ B := (norm_nonneg _).trans ((bd_iff.1 h).1 1)
theorem add (h : Bd r B f) (k : Bd r B g) : Bd r B (f + g) := fun n => (h n).add (k n)
theorem mul (h : Bd r B f) (k : Bd r M g) : Bd r (B * M) (f * g) := fun n => by
  induction n generalizing B M f g with
  | zero => exact fun x => by simpa using norm_mul_le_of_le (h 0 x) (k 0 x)
  | succ n ih =>
    intro a
    rw [show diff a (f * g) = diff a f * (fun x => g (x * a)) + f * diff a g by ext; simp [diff_apply]; ring]
    exact ((ih ((bd_iff.1 h).2 a) fun n => (k n).shift a).mono (le_of_eq (by ring))).add ((ih h ((bd_iff.1 k).2 a)).mono (le_of_eq (by ring)))
variable (r0 : 0 < r)
include r0
theorem mono (h : Bd r B f) (le : B ≤ M) : Bd r M f := fun n => (h n).mono (by gcongr)
theorem const {c : K} (h : ‖c‖ ≤ B) : Bd r B fun _ : G => c :=
  have := (norm_nonneg c).trans h
  bd_iff.2 ⟨fun _ => h, fun a n => .of_le fun x => by rw [diff_apply, sub_self, norm_zero]; positivity⟩
theorem zero (h : 0 ≤ B) : Bd r B (0 : G → K) := const r0 (c := 0) (by simpa)
theorem smul (h : Bd r B f) {c : K} (le : ‖c‖ * B ≤ M) : Bd r M (c • f) := ((const r0 le_rfl).mul h).mono r0 le
theorem sub (h : Bd r B f) (k : Bd r B g) : Bd r B (f - g) := by simpa [sub_eq_add_neg] using h.add (k.smul r0 (c := -1) (by simp))
theorem pow (h : Bd r B f) (n : ℕ) : Bd r (B ^ n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact const r0 norm_one.le
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem sum {ι : Type} (t : Finset ι) {f : ι → G → K} (h0 : 0 ≤ B) (h : ∀ i, Bd r B (f i)) : Bd r B (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero r0 h0) fun i _ => h i
theorem additive (a : ∀ x y, f (x * y) = f x + f y) (h : ∀ x, ‖f x‖ ≤ B) : Bd r (max B (B / r)) f :=
  bd_iff.2 ⟨fun x => le_max_of_le_left (h x), fun y => by
    convert const r0 ((h y).trans ((div_le_iff₀ r0).1 (le_max_right B _))) using 1; ext; simp [diff_apply, a]⟩
theorem char [TopologicalSpace G] {χ : Chars G K} (h : χ ∈ Chars.ball K .univ r) (r1 : r < 1) : Bd r 1 fun x => (χ x : K) := fun n => by
  suffices ∀ c : K, DifferencesBounded (‖c‖ * r ^ n) n fun x => c * χ x by simpa using this 1
  induction n with
  | zero => exact fun c x => by simp [Pow.norm_of_sub_one ((h x trivial).trans_lt r1)]
  | succ n ih =>
    intro c a
    convert (ih (c * (χ a - 1))).mono (M := ‖c‖ * r ^ (n + 1)) (by grw [norm_mul, h a trivial, pow_succ', mul_assoc]) using 1
    ext; simp [diff_apply]; ring

theorem eventually (r1 : r < 1) (M : ℝ) (hε : 0 < ε) : ∀ᶠ s in 𝓝 1, ∀ f : G → K, Bd r M f → (∀ x, ‖f x‖ ≤ ε / 2) → Bd s ε f := by
  obtain ⟨t, a, b⟩ := exists_between r1
  have t0 := r0.trans a
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((isLittleO_pow_pow_of_lt_left r0.le a).const_mul_left M).bound hε)
  filter_upwards [eventually_ge_nhds b, (Set.finite_Iio N).eventually_all.2 fun n _ =>
    (((continuous_pow n).tendsto (1 : ℝ)).const_mul ε).eventually_const_le (u := ε / 2) (by simpa)] with s ts lo f h k n
  obtain l | l := lt_or_ge n N
  · exact (DifferencesBounded.of_le k).mono (lo n l)
  · exact (h n).mono ((le_of_abs_le (hN n l)).trans (by rw [Real.norm_of_nonneg (by positivity)]; gcongr))

theorem exp_tail [NormedAlgebra ℚ_[p] K] (h : Bd r B u) (le : p * B ≤ 1) (e : ∀ x, HasSum (fun n : ℕ => u x ^ n / (n ! : K)) (f x)) (N : ℕ) :
    Bd r ((p * B) ^ N) (f - ∑ n ∈ .range N, (n ! : K)⁻¹ • u ^ n) := fun m => by
  have := h.nonneg
  have s : HasSum (fun n : ℕ => (n ! : K)⁻¹ • u ^ n) f := Pi.hasSum.2 (by simpa [div_eq_inv_mul] using e)
  refine isClosed_dn.mem_of_tendsto ((hasSum_nat_add_iff' N).2 s).tendsto_sum_nat (.of_forall fun _ =>
    sum r0 _ (by positivity) (fun n => (h.pow r0 _).smul r0 (le_trans ?_ (pow_le_pow_of_le_one (by positivity) le (N.le_add_left n)))) m)
  rw [mul_pow, ← map_natCast (algebraMap ℚ_[p] K), ← map_inv₀, norm_algebraMap']
  gcongr
  exact (HasLog.norm_inv_factorial p _).trans (pow_le_pow_right₀ (mod_cast hp.out.one_le) (Nat.sub_le _ _))
end Bd

variable (G K) in
def bdd (r0 : 0 < r) : Subalgebra K (G → K) where
  carrier := {f | ∃ B, Bd r B f}
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨_, (h.mono r0 (le_max_left a b)).add (k.mono r0 (le_max_right a b))⟩
  algebraMap_mem' c := ⟨_, .const r0 (c := c) le_rfl⟩

def Lim (r : ℝ) (A : Subalgebra K (G → K)) (f : G → K) : Prop := ∀ ε > 0, ∃ g ∈ A, Bd r ε (f - g)
variable {A : Subalgebra K (G → K)}
theorem lim_of_pow (r0 : 0 < r) (h : ∀ n : ℕ, ∃ g ∈ A, Bd r ((1 / 2) ^ n) (f - g)) : Lim r A f := fun _ hε =>
  (exists_pow_lt_of_lt_one hε one_half_lt_one).elim fun n l => (h n).imp fun _ k => ⟨k.1, k.2.mono r0 l.le⟩

theorem exists_closure (r0 : 0 < r) (b : A ≤ bdd G K r0) : ∃ C : Subalgebra K (G → K), (∀ f, f ∈ C ↔ Lim r A f) ∧ ∀ f, Lim r C f → f ∈ C := by
  refine ⟨{
    carrier := {f | Lim r A f}, mul_mem' := fun {f g} h k ε hε => ?_
    add_mem' := fun h k ε hε => let ⟨_, a, h⟩ := h ε hε; let ⟨_, b, k⟩ := k ε hε; ⟨_, add_mem a b, by rw [add_sub_add_comm]; exact h.add k⟩
    algebraMap_mem' := fun c ε hε => ⟨_, A.algebraMap_mem c, by rw [sub_self]; exact .zero r0 hε.le⟩ }, fun _ => .rfl,
    fun f h ε hε => (h ε hε).elim fun _ h => (h.1 ε hε).imp fun _ k => ⟨k.1, by simpa using h.2.add k.2⟩⟩
  obtain ⟨M, hM⟩ : f ∈ bdd G K r0 := (h 1 one_pos).elim fun _ k => by simpa using (bdd G K r0).add_mem ⟨_, k.2⟩ (b k.1)
  obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt hε M
  obtain ⟨y, hy, k⟩ := k δ δ0
  obtain ⟨N, hN⟩ := b hy
  obtain ⟨δ, δ0, l'⟩ := exists_pos_mul_lt hε N
  obtain ⟨x, hx, h⟩ := h δ δ0
  exact ⟨_, mul_mem hx hy, by convert ((hM.mul k).mono r0 l.le).add ((hN.mul h).mono r0 l'.le) using 1; ring⟩

theorem lim_idem (r0 : 0 < r) (e : f * f = f) (b : Bd r 2 f) (hg : g ∈ A) (h : Bd r (1 / 4) (f - g)) : Lim r A f := lim_of_pow r0 fun n => by
  suffices ∃ g ∈ A, Bd r (1 / 4) (f - g) ∧ Bd r ((1 / 2) ^ n) (f - g) from this.imp fun _ h => ⟨h.1, h.2.2⟩
  induction n with
  | zero => exact ⟨g, hg, h, h.mono r0 (by norm_num)⟩
  | succ n ih =>
    obtain ⟨g, hg, h, k⟩ := ih
    have one : Bd r 2 (1 : G → K) := .const r0 (c := 1) (by simp)
    have c := ((b.add b).add (b.sub r0 (h.mono r0 (by norm_num)))).sub r0 one
    have c := h.mul ((c.add c).sub r0 one)
    refine ⟨_, sub_mem (nsmul_mem (pow_mem hg 2) 3) (nsmul_mem (pow_mem hg 3) 2), ?_⟩
    have key {B} (k : Bd r B (f - g)) : Bd r (B * (1 / 2)) (f - (3 • g ^ 2 - 2 • g ^ 3)) := by
      convert k.mul c using 1
      · ring
      · linear_combination (6 * g - 4 * f - 1) * e
    exact ⟨(key h).mono r0 (by norm_num), key k⟩

variable [TopologicalSpace G] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] K] [IndComplete p K] [IsAlgClosed K]
theorem additive_mem [CompactSpace G] (r0 : 0 < r) (c : Continuous f) (a : ∀ x y, f (x * y) = f x + f y) : f ∈ bdd G K r0 :=
  ⟨_, .additive r0 a (ContinuousMap.mk f c).norm_coe_le_norm⟩

variable (p) in
include p in
open Classical in
theorem eventually_ind (H : OpenSubgroup G) (q : G ⧸ H.1) :
    ∀ᶠ r in 𝓝[<] 1, ∀ r0 : 0 < r, (fun x : G => if ↑x = q then (1 : K) else 0) ∈ bdd G K r0 := by
  have := Fintype.ofFinite (G ⧸ H.1)
  have := QuotientGroup.discreteTopology H.isOpen
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have (y : G ⧸ H.1) (h : y ≠ q) : ∃ χ : G ⧸ H.1 →* Kˣ, (χ q : K) - χ y ≠ 0 :=
    (CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ K (div_ne_one.2 h.symm)).imp fun χ h =>
      sub_ne_zero.2 (Units.val_injective.ne (by rwa [map_div, div_ne_one] at h))
  choose! χ h using this
  choose s _ s1 hs using fun y => Chars.exists_ball (p := p) (⟨(χ y).comp (QuotientGroup.mk' _),
    (continuous_of_discreteTopology (f := χ y)).comp continuous_quot_mk⟩ : Chars G K)
  filter_upwards [eventually_all.2 fun y => Ioo_mem_nhdsLT (s1 y)] with r hr r0
  convert (bdd G K r0).prod_mem (t := {q}ᶜ) fun y _ => Subalgebra.smul_mem _ (Subalgebra.sub_mem _
    (show _ ∈ bdd G K r0 from ⟨_, .char r0 (Chars.ball_mono (hr y).1.le (hs y)) (hr y).2⟩) (algebraMap_mem _ (χ y y : K))) ((χ y q : K) - χ y y)⁻¹ using 1
  ext x
  rw [Finset.prod_apply]
  split_ifs with e
  · subst e; exact (Finset.prod_eq_one fun y k => inv_mul_cancel₀ (h y (by simpa using k))).symm
  · symm; refine Finset.prod_eq_zero (i := (x : G ⧸ H.1)) (by simpa) ?_; exact mul_eq_zero_of_right _ (sub_self _)

variable (p) in
include p in
theorem runge {Λ : Set C(G, K)} (add : ∀ l ∈ Λ, ∀ x y, l (x * y) = l x + l y) (sep : ∀ x y, x ≠ y → ∃ l ∈ Λ, l x ≠ l y)
    {U : Set (Chars G K)} (hU : Chars.Affinoid U) : ∀ᶠ r in 𝓝 1, ∀ A : Subalgebra K (G → K), (∀ f, Lim r A f → f ∈ A) → (∀ l ∈ Λ, ⇑l ∈ A) →
      ∀ χ ∈ U, (fun x => padicLogarithm (χ x : K)) ∈ A → (fun x => (χ x : K)) ∈ A := by
  classical
  have p0 := Pow.inv_p_pos p
  obtain ⟨V, hV, o, m⟩ := eventually_nhds_iff.1 (hU.equi _ (half_pos (half_pos p0)))
  obtain ⟨⟨H, _⟩, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have lt {χ} (hχ : χ ∈ U) {x} (h : x ∈ H.1) : ‖(χ x : K) - 1‖ < (p : ℝ)⁻¹ := by linarith [hV x (hH h) χ hχ]
  have sm {χ} (hχ : χ ∈ U) {x} (h : x ∈ H.1) := (HasLog.norm_padicLog_eq₂ (lt hχ h)).trans_le (hV x (hH h) χ hχ)
  have := Fintype.ofFinite (G ⧸ H.1)
  let e (q : G ⧸ H.1) : C(G, K) := ⟨fun x => if ↑x = q then 1 else 0, have := QuotientGroup.discreteTopology H.isOpen
    (continuous_of_discreteTopology (f := fun y => if y = q then (1 : K) else 0)).comp continuous_quot_mk⟩
  have step (F : G ⧸ H.1 → K) : (fun x : G => F x) = ∑ q, F q • ⇑(e q) := by ext; simp [e]
  obtain ⟨s, hs, s0, s1⟩ := ((eventually_all.2 (eventually_ind (K := K) p H)).and (Ioo_mem_nhdsLT one_pos)).exists
  replace hs (q) : ⇑(e q) ∈ bdd G K s0 := by convert hs q s0
  choose g hg d using fun q => (kaplansky (Algebra.adjoin K Λ) fun x y h => (sep x y h).imp fun _ k => ⟨Algebra.subset_adjoin k.1, k.2⟩).exists_dist_lt
    (e q) (ε := 1 / 4 / 2) (by norm_num)
  replace hg (q) {A : Subalgebra K (G → K)} (h : ∀ l ∈ Λ, ⇑l ∈ A) : ⇑(g q) ∈ A := Algebra.adjoin_le (S := A.comap (ContinuousMap.coeFnAlgHom K)) h (hg q)
  have big {f} (h : f ∈ bdd G K s0) : ∀ᶠ M in atTop, Bd s M f := h.elim fun B h => (eventually_ge_atTop B).mono fun _ => h.mono s0
  obtain ⟨M, hM⟩ := (eventually_all.2 fun q => (big (hs q)).and (big (sub_mem (hs q) (hg q fun l h => additive_mem s0 l.2 (add l h))))).exists
  obtain ⟨N, hN⟩ : ∃ N, ∀ χ ∈ U, ∀ x, ‖padicLogarithm (χ x : K)‖ ≤ N := by
    have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    refine ⟨(p : ℝ)⁻¹ / 2 / 2 / ‖(H.1.index : K)‖, fun χ hχ x => (le_div_iff₀' (by simpa using H.1.index_ne_zero_of_finite)).2 ?_⟩
    simpa [(HasLog.of_compact p χ x).padicLog_pow] using sm hχ (H.1.pow_index_mem x)
  have ev := fun M {ε} => Bd.eventually (G := G) (K := K) (ε := ε) s0 s1 M
  filter_upwards [eventually_gt_nhds one_pos, ev M two_pos, ev M (ε := 1 / 4) (by norm_num), ev (max (max N (N / s)) (N * M)) (half_pos p0)]
    with r r0 h1 h2 h3 A cl hΛ χ hχ hl
  have st (F : G ⧸ H.1 → K) : (fun x : G => F x) ∈ A := step F ▸ sum_mem fun q _ => A.smul_mem (cl _ (lim_idem r0 (by ext; simp +contextual [e])
    (h1 _ (hM q).1 fun x => by dsimp [e]; split_ifs <;> simp) (hg q hΛ)
    (h2 _ (hM q).2 fun x => (dist_eq_norm _ _).ge.trans ((ContinuousMap.dist_apply_le_dist x).trans (d q).le)))) _
  have rep (x : G) : x / (x : G ⧸ H.1).out ∈ H.1 := QuotientGroup.eq_iff_div_mem.1 (by simp)
  obtain ⟨u, uA, bu, hu⟩ : ∃ u ∈ A, Bd s (max (max N (N / s)) (N * M)) u ∧ ∀ x, u x = padicLogarithm (χ (x / (x : G ⧸ H.1).out) : K) := by
    refine ⟨_, sub_mem hl (st fun q => padicLogarithm (χ q.out : K)), .sub s0 ((Bd.additive s0 (Chars.padicLog_char_apply_mul p χ) (hN χ hχ)).mono s0 (le_max_left ..))
      (.mono s0 ?_ (le_max_right ..)), fun x => by simp [(HasLog.of_compact p χ _).padicLog_div (.of_compact p χ _)]⟩
    rw [step fun q => padicLogarithm (χ q.out : K)]
    have (q : G ⧸ H.1) := (Bd.const s0 (hN χ hχ q.out)).mul (hM q).1
    exact .sum s0 _ (this 1).nonneg this
  have half : (p : ℝ) * ((p : ℝ)⁻¹ / 2) = 1 / 2 := by have := inv_pos.1 p0; field_simp
  have tail := (h3 u bu fun x => hu x ▸ sm hχ (rep x)).exp_tail (p := p) (f := fun x : G => (χ (x / (x : G ⧸ H.1).out) : K)) r0 (by linarith)
    fun x => hu x ▸ HasLog.hasSum_exp_padicLog (lt hχ (rep x))
  rw [half] at tail
  convert mul_mem (cl _ (lim_of_pow r0 fun n => ⟨_, And.symm ⟨tail n, sum_mem fun i _ => A.smul_mem (pow_mem uA i) _⟩⟩)) (st fun q => χ q.out) using 1
  ext; simp

theorem lim_additive (r0 : 0 < r) (b : Bd r B u)
    (h : ∀ᶠ t : ℚ_[p] in 𝓝 0, ∃ f ∈ A, ∀ x, HasSum (fun n : ℕ => (algebraMap _ K t * u x) ^ n / (n ! : K)) (f x)) : Lim r A u := fun ε hε => by
  have T := ((tendsto_norm_zero (E := ℚ_[p])).mul_const B).const_mul (p : ℝ)
  obtain ⟨t, ⟨⟨f, m, e⟩, l, l'⟩, t0 : t ≠ 0⟩ := (((h.and ((T.eventually_le_const (u := 1) (by simp)).and
    ((T.mul_const (p * B)).eventually_le_const (u := ε) (by simpa)))).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have := (map_ne_zero (algebraMap _ K)).2 t0
  refine ⟨_, A.smul_mem (sub_mem m A.one_mem) (algebraMap _ K t)⁻¹, ?_⟩
  convert ((b.smul r0 (c := algebraMap _ K t) (by simp)).exp_tail r0 l e 2).smul r0 (c := -(algebraMap _ K t)⁻¹)
    (le_of_eq_of_le (by rw [norm_neg, norm_inv, norm_algebraMap']; field_simp) l') using 1
  ext; simp [Finset.sum_range_succ, Algebra.smul_def]; field_simp; ring

theorem exists_coeff {σ : Type} (e : σ → G) (m : σ →₀ ℕ) : ∃ D : (G → K) →ₗ[K] K,
    (∀ χ : Chars G K, (D fun x => χ x) = m.prod fun i k => ((χ (e i) : K) - 1) ^ k) ∧ ∀ r B f, Bd r B f → ‖D f‖ ≤ B * r ^ m.degree := by
  classical
  obtain ⟨m, rfl⟩ := Multiset.toFinsupp.surjective m
  induction m using Multiset.induction with
  | empty => exact ⟨.proj 1, by simp, fun r B f h => by simpa using h 0 1⟩
  | cons i m ih =>
    obtain ⟨D, a, b⟩ := ih
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    refine ⟨D ∘ₗ diff (e i), fun χ => ?_, fun r B f h => by simpa [pow_add, mul_assoc] using b _ _ _ ((bd_iff.1 h).2 (e i))⟩
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, ← a, ← smul_eq_mul, ← map_smul]
    exact congrArg D (by ext; simp [diff_apply]; ring)
end ArtinSoluble.X.CohomologyInFamilies.Conn
