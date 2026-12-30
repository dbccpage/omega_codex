import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionGalois
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Good
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {f f' f₀ : (J → ℂ) → ℂ} {a x y z : J → ℂ}
  {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

variable (ι L) in
structure Hyp : Prop where
  odd : p ≠ 2
  alg : ∃ j : ℂ ≃+* PadicAlgCl p, ∀ z, ‖ι z‖ = ‖j z‖
  cm : HasCM L

theorem exists_dual (h : IsPol L H) {I : Type} [Fintype I] (b : Module.Basis I ℤ L) (ε : I → ℤ) :
    ∃ a ∈ two L, ∀ i, ∃ m : ℤ, 2 * (herm H (b i) a).im = ε i + 2 * m := by
  classical
  choose E hE using fun i k => h.even _ (b i).2 _ (b k).2
  have k (v : I → ℤ) (i) : (herm H (b i) (∑ k, v k • b k : L)).im = 2 * ((Matrix.of E *ᵥ v) i : ℤ) := by
    let F : L →+ ℝ := .mk' (fun a => (herm H (b i) a).im) (by simp)
    change F _ = _
    simp only [map_sum, map_zsmul, mulVec, dotProduct, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [F, hE]; ring
  have d : (Matrix.of E).det ≠ 0 := fun d => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
    refine v0 (funext (Fintype.linearIndependent_iff.1 b.linearIndependent v (Subtype.ext ?_)))
    have k := k v
    generalize ((∑ k, v k • b k : L) : J → ℂ) = x at k
    let F : (J → ℂ) →ₗ[ℝ] ℝ := ⟨⟨fun a => (herm H a x).im, by simp⟩, by simp [herm]⟩
    have : F.toAddMonoidHom.toIntLinearMap ∘ₗ L.subtype = 0 := b.ext fun i => (k i).trans (by simp [e])
    have : F = 0 := LinearMap.ext_on h.lat.span fun a ha => LinearMap.congr_fun this ⟨a, ha⟩
    have : (herm H x x).re = 0 := by simpa [F] using LinearMap.congr_fun this (Complex.I • x)
    by_contra n
    have q := h.pos.dotProduct_mulVec_pos (star_ne_zero.2 n)
    rw [star_star] at q; exact q.1.ne' this
  obtain ⟨e, u, he, hu⟩ : ∃ (e : ℕ) (u : ℤ), (Matrix.of E).det = 2 ^ e * u ∧ ¬ 2 ∣ u :=
    ⟨_, (Int.finiteMultiplicity_iff.2 ⟨by decide, d⟩).exists_eq_pow_mul_and_not_dvd⟩
  obtain ⟨u, rfl⟩ : ∃ w, u = 2 * w + 1 := ⟨u / 2, by omega⟩
  obtain ⟨a, ha, q⟩ := two_div (le_two (∑ k, ((Matrix.of E).adjugate *ᵥ ε) k • b k : L).2) (e + 2)
  refine ⟨a, ha, fun i => ⟨u * ε i, mul_left_cancel₀ (pow_ne_zero (e + 1) two_ne_zero) ?_⟩⟩
  have := k ((Matrix.of E).adjugate *ᵥ ε) i
  rw [← q, herm_nsmul_right, ← Complex.ofReal_natCast, Complex.im_ofReal_mul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
    he, Pi.smul_apply, smul_eq_mul] at this
  push_cast at this ⊢; linear_combination this

theorem eigen_mem (h : IsPol L H) {I : Type} [Fintype I] (b : Module.Basis I ℤ L) (an : ∀ z, AnalyticAt ℂ f z)
    (he : ∀ i, ∃ ε : ℤ, shift H (b i) f = Complex.exp (ε * (π * Complex.I)) • f) : ∃ a ∈ two L, shift H a f ∈ theta L H := by
  choose ε he using he
  obtain ⟨a, ha, q⟩ := exists_dual h b ε
  refine ⟨a, ha, fun z => ?_, fun l hl => ?_⟩
  · have : AnalyticAt ℂ (fun z => herm H z a) z :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) ⟨⟨fun z => herm H z a, by simp⟩, by simp⟩).analyticAt z
    exact ((analyticAt_const.mul this).add analyticAt_const).neg.cexp.mul ((an _).comp (f := (· + a)) (by fun_prop))
  have add (u v : L) (g) : shift H (u + v : L) g = shift H u (shift H v g) := by
    rw [shift_shift h.pos.1, h.phase_eq_one u.2 v.2, one_smul]; rfl
  have zero (g) : shift H (0 : L) g = g := by ext; simp [shift_apply]
  lift l to L using hl
  have m : l ∈ AddSubgroup.closure (range b) := by rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq]; trivial
  induction m using AddSubgroup.closure_induction with
  | zero => exact zero _
  | add u v _ _ x y => rw [add, y, x]
  | neg u _ x => conv_lhs => rw [← x, ← add, neg_add_cancel, zero]
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m; obtain ⟨m, q⟩ := q i
    rw [← smul_right_inj (Complex.exp_ne_zero (ε i * (π * Complex.I))), ← (shift H a).map_smul, ← he, shift_shift h.pos.1,
      shift_shift h.pos.1, smul_smul, add_comm a, phase, phase, ← Complex.exp_add, herm_swap h.pos.1 (b i) a]
    have q := congrArg Complex.ofReal q; push_cast at q
    congr 1
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, by simp; linear_combination -π * Complex.I * q⟩

variable (ι L) in
def Bd (f : (J → ℂ) → ℂ) (r : ℝ) : Prop := ∀ x ∈ two L, ‖ι (f x)‖ ≤ r

theorem v_shift (h : IsPol L H) (hx : x ∈ tor L) (ha : a ∈ tor L) : ‖ι (nv H (shift H a f) x)‖ = ‖ι (nv H f (x + a))‖ := by
  simp [normalizedValue_shift h.pos.1, h.norm_phase hx ha]

theorem v_add (a b : ℂ) : ‖ι (a + b)‖ ≤ max ‖ι a‖ ‖ι b‖ := by rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _

theorem v_sum {I : Type} [Fintype I] {u : I → ℂ} {r : ℝ} (r0 : 0 ≤ r) (h : ∀ i, ‖ι (u i)‖ ≤ r) : ‖ι (∑ i, u i)‖ ≤ r := by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun i _ => h i

theorem v_mul {a b : ℂ} {r s : ℝ} (ha : ‖ι a‖ ≤ r) (hb : ‖ι b‖ ≤ s) : ‖ι (a * b)‖ ≤ r * s := by
  rw [map_mul]; exact norm_mul_le_of_le ha hb

namespace Hyp
variable (Y : Hyp L ι)
include Y

theorem split (h : IsPol L H) {I : Type} [Fintype I] (b : Module.Basis I ℤ L) (t : Finset I) (an : ∀ z, AnalyticAt ℂ f z)
    (per : ∀ a ∈ L, shift H (2 • a) f = f) (he : ∀ i ∉ t, ∃ ε : ℤ, shift H (b i) f = Complex.exp (ε * (π * Complex.I)) • f) :
    ∃ s : Finset (N L H × two L), ∀ z ∈ tor L, ∃ q ∈ s, (∀ r, Bd L ι (nv H f) r → Bd L ι q.1 r) ∧
      ‖ι (nv H f z)‖ ≤ ‖ι (q.1.1 (z + q.2))‖ := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨a, ha, m⟩ := eigen_mem h b an fun i => he i (by simp)
    refine ⟨{(⟨_, _, m, rfl⟩, ⟨_, neg_mem ha⟩)}, fun z hz => ⟨_, Finset.mem_singleton_self _, fun r hr x hx => ?_, ?_⟩⟩
    · exact (v_shift h (two_le hx) (two_le ha)).trans_le (hr _ (add_mem hx ha))
    · dsimp only; rw [v_shift h (add_mem hz (two_le (neg_mem ha))) (two_le ha), neg_add_cancel_right]
  | insert i t _ ih =>
    have add {u v} (hu : u ∈ L) (hv : v ∈ L) : shift H u (shift H v f) = shift H (u + v) f := by
      rw [shift_shift h.pos.1, h.phase_eq_one hu hv, one_smul]
    have co {u} (hu : u ∈ L) : shift H u (shift H (b i) f) = shift H (b i) (shift H u f) := by
      rw [add hu (b i).2, add (b i).2 hu, add_comm]
    have k (ε : ℤ) (c : ℂ) (e : Complex.exp (ε * (π * Complex.I)) = c) (c2 : c * c = 1) := ih (f := f + c • shift H (b i) f)
      (fun z => by
        have : AnalyticAt ℂ (fun z => herm H z (b i)) z :=
          (LinearMap.toContinuousLinearMap (𝕜 := ℂ) ⟨⟨fun z => herm H z (b i), by simp⟩, by simp⟩).analyticAt z
        exact (an z).add (analyticAt_const.mul (((analyticAt_const.mul this).add analyticAt_const).neg.cexp.mul
          ((an _).comp (f := (· + (b i).1)) (by fun_prop)))))
      (fun a ha => by rw [map_add, map_smul, co (nsmul_mem ha 2), per a ha]) fun k hk => by
        rcases eq_or_ne k i with rfl | n
        · exact ⟨ε, by rw [e, map_add, map_smul, add (b k).2 (b k).2, ← two_nsmul, per _ (b k).2, smul_add, smul_smul, c2, one_smul, add_comm]⟩
        · exact (he k (by simp [hk, n])).imp fun ε q => by rw [map_add, map_smul, co (b k).2, q, map_smul]; module
    obtain ⟨s, hs⟩ := k 0 1 (by simp) (by simp)
    obtain ⟨s', hs'⟩ := k 1 (-1) (by simp) (by simp)
    have bd {c : ℂ} (hc : ‖ι c‖ = 1) {r} (hr : Bd L ι (nv H f) r) : Bd L ι (nv H (f + c • shift H (b i) f)) r := fun x hx => by
      rw [map_add, map_smul]
      refine (v_add _ _).trans (max_le (hr x hx) ((v_mul hc.le ?_).trans (one_mul r).le))
      exact (v_shift h (two_le hx) (le_tor (b i).2)).trans_le (hr _ (add_mem hx (le_two (b i).2)))
    refine ⟨s ∪ s', fun z hz => ?_⟩
    have n2 : ‖ι 2‖ = 1 := by
      obtain ⟨j, e⟩ := Y.alg; rw [e, map_ofNat]; exact norm_nat (not_dvd_two Y.odd 1)
    have := v_add (ι := ι) (nv H (f + (1 : ℂ) • shift H (b i) f) z) (nv H (f + (-1 : ℂ) • shift H (b i) f) z)
    rw [show nv H (f + (1 : ℂ) • shift H (b i) f) z + nv H (f + (-1 : ℂ) • shift H (b i) f) z = 2 * nv H f z by
      simp [normalisedValue]; ring, map_mul, norm_mul, n2, one_mul, le_max_iff] at this
    rcases this with l | l
    · obtain ⟨q, m, u, v⟩ := hs z hz; exact ⟨q, by simp [m], fun r hr => u r (bd (by simp) hr), l.trans v⟩
    · obtain ⟨q, m, u, v⟩ := hs' z hz; exact ⟨q, by simp [m], fun r hr => u r (bd (by simp) hr), l.trans v⟩

theorem decompose (h : IsPol L H) (hf : f ∈ N L (4 • H)) : ∃ s : Finset (N L H × two L), ∀ z ∈ tor L, ∃ q ∈ s,
    (∀ r, Bd L ι f r → Bd L ι q.1 r) ∧ ‖ι (f z)‖ ≤ ‖ι (q.1.1 (2 • z + q.2))‖ := by
  obtain ⟨θ, m, rfl⟩ := hf
  have := h.lat.discrete
  have k (a z) : shift H (2 • a) (fun z => θ ((2⁻¹ : ℂ) • z)) z = shift (4 • H) a θ ((2⁻¹ : ℂ) • z) := by
    simp only [shift_apply, herm_nsmul, herm_nsmul_left, herm_nsmul_right, herm_smul_left]
    congr 2; ring; module
  have e (a) : nv H (fun z => θ ((2⁻¹ : ℂ) • z)) (2 • a) = nv (4 • H) θ a := by simp only [normalisedValueMap_apply, normalizedValue_eq_shift_zero, k, smul_zero]
  obtain ⟨s, hs⟩ := Y.split h (Module.Free.chooseBasis ℤ L) .univ (f := fun z => θ ((2⁻¹ : ℂ) • z))
    (fun z => (m.1 _).comp (f := fun z => (2⁻¹ : ℂ) • z) (by fun_prop)) (fun a ha => funext fun z => by rw [k, m.2 a ha]) (by simp)
  refine ⟨s, fun z hz => (hs _ (nsmul_mem hz 2)).imp fun q ⟨a, b, c⟩ => ⟨a, fun r hr => b r fun x hx => ?_, e z ▸ c⟩⟩
  obtain ⟨y, hy, rfl⟩ := two_div hx 1
  rw [pow_one, e]; exact hr y hy

theorem bounded (h : IsPol L H) (hf : f ∈ N L H) : ∀ᶠ C in atTop, ∀ z ∈ tor L, ‖ι (f z)‖ ≤ C := by
  obtain ⟨r, t, b, -, m, e⟩ := N_basis h
  let u (z) := ‖fun i => ι (b i z)‖
  have le (f : N L H) : ∀ᶠ C in atTop, ∀ z, ‖ι (f.1 z)‖ ≤ C * u z := by
    filter_upwards [eventually_ge_atTop 0, eventually_all.2 fun i => eventually_ge_atTop ‖ι (f.1 (t i))‖] with C C0 hC z
    rw [e _ f.2]; exact v_sum (by positivity) fun i => v_mul (hC i) (norm_le_pi_norm (fun i => ι (b i z)) i)
  choose s hs using fun i => Y.decompose h (N_pow (m i) 4)
  obtain ⟨C, C1, hf, hC⟩ := ((eventually_ge_atTop 1).and ((le ⟨f, hf⟩).and
    (eventually_all.2 fun i => (s i).eventually_all.2 fun q _ => le q.1))).exists
  have ord (a : two L) : ∀ᶠ e : ℕ in atTop, 2 ^ e • a.1 ∈ L := by
    obtain ⟨e, he⟩ := a.2
    filter_upwards [eventually_ge_atTop e] with k hk
    rw [← Nat.sub_add_cancel hk, pow_add, mul_smul]; exact nsmul_mem he _
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (s i).eventually_all.2 fun q _ => ord q.2).exists
  filter_upwards [eventually_ge_atTop (C * C)] with D hD z ⟨n, n0, hz⟩
  have n1 : n * 2 ^ k ≠ 0 := by positivity
  have hz : (n * 2 ^ k) • z ∈ L := by rw [mul_comm, mul_smul]; exact nsmul_mem hz _
  obtain ⟨_, ⟨x, hx : _ ∈ L, rfl⟩, mx⟩ := exists_max_image _ id (finite_image h.lat u (fun x hx a ha => by
    conv_rhs => simp only [u, fun i => N_period h (m i) ha x, map_mul]
    exact ((norm_smul (ι (phase H x a)) fun i => ι (b i (x + a))).trans (by rw [h.norm_phase hx (mem_tors ha), one_mul])).symm)
    n1) ⟨_, z, hz, rfl⟩
  refine (hf z).trans (hD.trans' (mul_le_mul_of_nonneg_left ((mx _ ⟨z, hz, rfl⟩).trans (not_lt.1 fun l : C < u x => ?_)) (by linarith)))
  have u1 : 1 < u x := C1.trans_lt l
  refine lt_irrefl (u x) ((pi_norm_lt_iff (by linarith)).2 fun i => lt_of_pow_lt_pow_left₀ 4 (by linarith) ?_)
  obtain ⟨q, hq, -, a⟩ := hs i x ⟨_, n1, hx⟩
  have : u (2 • x + q.2) ≤ u x := mx _ ⟨_, show _ ∈ L by
    rw [smul_add, smul_comm, mul_smul n _ q.2.1]; exact add_mem (nsmul_mem hx _) (nsmul_mem (hk i q hq) _), rfl⟩
  rw [Pi.pow_apply, map_pow, norm_pow] at a
  have := hC i q hq (2 • x + q.2)
  have : u x ^ 2 ≤ u x ^ 4 := pow_le_pow_right₀ u1.le (by simp)
  nlinarith

theorem dense (h : IsPol L H) (hf : f ∈ N L H) {r : ℝ} (hr : Bd L ι f r) (hz : z ∈ tor L) : ‖ι (f z)‖ ≤ r := by
  obtain ⟨_, t, b, ht, m, e⟩ := N_basis h
  obtain ⟨C, C0, hC⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => Y.bounded h (m i))).exists
  have pos {f r} (hr : Bd L ι f r) : 0 ≤ r := (norm_nonneg _).trans (hr 0 (zero_mem _))
  have k (n : ℕ) : ∀ f ∈ N L (4 ^ n • H), ∀ r, Bd L ι f r → ∀ z ∈ tor L, ‖ι (f z)‖ ≤ r * C := by
    induction n with intro f hf r hr z hz
    | zero => rw [e f (by simpa using hf)]; exact v_sum (mul_nonneg (pos hr) C0) fun i => v_mul (hr _ (ht i)) (hC i z hz)
    | succ n ih =>
      rw [pow_succ', mul_smul] at hf
      obtain ⟨s, hs⟩ := Y.decompose (h.nsmul (by positivity)) hf
      obtain ⟨q, -, u, v⟩ := hs z hz
      exact v.trans (ih _ q.1.2 r (u r hr) _ (add_mem (nsmul_mem hz _) (two_le q.2.2)))
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => not_lt.1 fun l => ?_
  have s0 := (pos hr).trans_lt hs
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div s0).2 l)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by simp : 1 < 4))).eventually_gt_atTop C).exists
  have := k n _ (N_pow hf _) (s ^ 4 ^ n) (fun x hx => by
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((hr x hx).trans hs.le) (4 ^ n)) z hz
  rw [Function.comp, div_pow, lt_div_iff₀' (by positivity)] at hn
  exact hn.not_ge (by simpa using this)

theorem exists_max (h : IsPol L H) (hf : f ∈ N L H) : ∃ x ∈ two L, ∀ y ∈ tor L, ‖ι (f y)‖ ≤ ‖ι (f x)‖ := by
  suffices ∃ x ∈ two L, Bd L ι f ‖ι (f x)‖ from this.imp fun x hx => ⟨hx.1, fun y => Y.dense h hf hx.2⟩
  obtain ⟨j, e⟩ := Y.alg
  obtain ⟨s, hs⟩ := (inert_values j Y.odd Y.cm h hf).exists
  obtain ⟨ϖ, -, l, d⟩ := discrete j s
  simp only [← e] at l d
  obtain ⟨C, hC⟩ := (Y.bounded h hf).exists
  obtain ⟨S, hS⟩ := Real.exists_isLUB (s := (‖ι <| f ·‖) '' two L) ⟨_, 0, zero_mem _, rfl⟩
    ⟨C, forall_mem_image.2 fun x hx => hC x (two_le hx)⟩
  have ub : Bd L ι f S := fun x hx => hS.1 ⟨x, hx, rfl⟩
  rcases le_or_gt S 0 with S0 | S0
  · exact ⟨0, zero_mem _, fun x hx => (ub x hx).trans (S0.trans (norm_nonneg _))⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, lt, -⟩ := hS.exists_between (mul_lt_of_lt_one_left S0 l)
  refine ⟨x, hx, fun y hy => not_lt.1 fun c => ?_⟩
  have y0 := (norm_nonneg _).trans_lt c
  have := d _ (div_mem (hs x hx) (hs y hy))
  rw [map_div₀, norm_div, div_lt_one y0, div_le_iff₀ y0] at this
  exact lt.not_ge ((this c).trans (by gcongr; exact ub y hy))

theorem exists_basis (h : IsPol L H) {W : Submodule ℂ ((J → ℂ) → ℂ)} (hW : W ≤ N L H) :
    ∃ (r : ℕ) (x : Fin r → J → ℂ) (b : Fin r → (J → ℂ) → ℂ), (∀ i, x i ∈ two L ∧ b i ∈ W ∧ ∀ z ∈ tor L, ‖ι (b i z)‖ ≤ 1) ∧
      (∀ i k, b i (x k) = if i = k then 1 else 0) ∧ ∀ f ∈ W, ∀ z, f z = ∑ i, f (x i) * b i z := by
  have := h.finite
  have : FiniteDimensional ℂ (N L H) := Module.Finite.map _ _
  induction hn : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with | _ n ih
  have := Submodule.finiteDimensional_of_le hW
  by_cases! c : ∀ f ∈ W, ∀ x ∈ two L, f x = 0
  · obtain ⟨_, t, b, ht, -, e⟩ := N_basis h
    exact ⟨0, 0, 0, by simp, by simp, fun f hf z => by rw [e f (hW hf)]; simp [c f hf, ht]⟩
  obtain ⟨f, hf, y, hy, f1, le⟩ : ∃ f ∈ W, ∃ y ∈ two L, f y = 1 ∧ ∀ z ∈ tor L, ‖ι (f z)‖ ≤ 1 := by
    obtain ⟨f, hf, x, hx, n⟩ := c
    obtain ⟨y, hy, m⟩ := Y.exists_max h (hW hf)
    exact ⟨_, W.smul_mem (f y)⁻¹ hf, y, hy, inv_mul_cancel₀ fun e => n (by simpa [e] using m x (two_le hx)),
      fun z hz => by simpa using inv_mul_le_one_of_le₀ (m z hz) (norm_nonneg _)⟩
  have lt : W ⊓ LinearMap.ker (.proj y) < W := inf_lt_left.2 fun l => one_ne_zero (f1.symm.trans (l hf))
  obtain ⟨r, x, b, m, d, e⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) (lt.le.trans hW) rfl
  have b0 (i) : b i y = 0 := (m i).2.1.2
  refine ⟨r + 1, Fin.cons y x, Fin.cons (f + ∑ i, (-f (x i)) • b i) b, ?_, ?_, fun g hg z => ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    refine ⟨⟨hy, add_mem hf (sum_mem fun i _ => W.smul_mem _ (m i).2.1.1), fun z hz => (v_add _ _).trans (max_le (le z hz) ?_)⟩,
      fun i => ⟨(m i).1, (m i).2.1.1, (m i).2.2⟩⟩
    rw [Finset.sum_apply]
    exact v_sum zero_le_one fun i => (v_mul (by simpa using le _ (two_le (m i).1)) ((m i).2.2 z hz)).trans (one_mul _).le
  · simp [Fin.forall_fin_succ, d, b0, f1, fun i : Fin r => i.succ_ne_zero.symm]
  · have := e (g - g y • f) ⟨sub_mem hg (W.smul_mem _ hf), by simp [f1]⟩ z
    simp [Fin.sum_univ_succ, sub_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
    linear_combination this

end Hyp
end ArtinSoluble.Z.K.Good
