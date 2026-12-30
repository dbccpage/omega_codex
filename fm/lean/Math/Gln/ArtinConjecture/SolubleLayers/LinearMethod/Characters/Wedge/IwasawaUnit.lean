import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.DualExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CocycleWedge
open C Filter Function Polynomial Topology
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Rec.Ab K 𝒢) (z : P.Roots p) (U : Rec.Unif p K)

theorem exists_alg {P : Qp p → Prop} (h : ∀ᶠ c in cofinite, P c) {S : Set ℂ_[p]} (o : IsOpen S) {x} (hx : x ∈ S) : ∃ c : Qp p, ↑c ∈ S ∧ P c := by
  obtain ⟨c, hc⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open o ⟨x, hx⟩
  exact ((infinite_of_mem_nhds c ((o.preimage (UniformSpace.Completion.continuous_coe _)).mem_nhds hc)).frequently_cofinite.and_eventually h).exists

theorem norm_const {f : Qp p → ℂ_[p]} {P : ℂ_[p][X]} {ρ b : ℝ} (h : ∀ c : Qp p, ‖(c : ℂ_[p]) - 1‖ < ρ → ‖f c - P.eval ↑c‖ < b)
    (low : ∀ᶠ c : Qp p in cofinite, ‖(c : ℂ_[p]) - 1‖ < ρ → b ≤ ‖f c‖) {c : Qp p} (hc : ‖(c : ℂ_[p]) - 1‖ < ρ) (hb : b ≤ ‖f c‖) : ‖f c‖ = ‖f 1‖ := by
  have b0 := (norm_nonneg _).trans_lt (h c hc)
  have : ‖P.eval ↑c‖ = ‖P.eval 1‖ := by
    simp only [(IsAlgClosed.splits P).eval_eq_prod_roots, ← normHom_apply, map_mul, map_multiset_prod, Multiset.map_map]
    refine congrArg (_ * Multiset.prod ·) (Multiset.map_congr rfl fun r hr => Rec.IwasawaFamilies.norm_eq ?_)
    rw [sub_sub_sub_cancel_right, norm_sub_rev 1]
    refine hc.trans_le (not_lt.1 fun l => ?_)
    obtain ⟨x, hx, H⟩ := exists_alg low (S := {x | ‖x - 1‖ < ρ} ∩ {x | ‖P.eval x‖ < b})
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)) (x := r) ⟨l, by simpa [(isRoot_of_mem_roots hr).eq_zero]⟩
    exact (H hx.1).not_gt (by simpa using Rec.Ser.add_lt' (h x hx.1) hx.2)
  rw [Rec.IwasawaFamilies.norm_eq (((norm_sub_rev _ _).trans_lt (h c hc)).trans_le hb)] at this
  exact this.trans (Rec.IwasawaFamilies.norm_eq ((h 1 (by simpa [UniformSpace.Completion.coe_one] using (norm_nonneg _).trans_lt hc)).trans_le (hb.trans this.le))).symm

theorem exists_poly {δ} (hδ : δ ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K)) (η : Rec.Char p 𝒢) {ρ ε : ℝ} (hρ : ρ < 1) (hε : 0 < ε) : ∃ P : ℂ_[p][X],
    ∀ u : Rec.Char p 𝒢, (∀ a : K, ‖a‖ = 1 → u.on A.art a = 1) → (∀ g, ‖u.toC g - 1‖ ≤ ρ) → ‖δ (η * u) - P.eval (u.on A.art U.π)‖ ≤ ε := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Iwasawa (Rec.CompletedUnramifiedIntegers p K) 𝒢, ∀ χ, Rec.Char.val χ θ = δ χ := Exists.imp (fun _ => congrFun) hδ
  simp only [← hθ]
  obtain ⟨n, hn⟩ := (Pow.eventually_pow (p := p) (A := ℂ_[p]) hρ hε).exists
  obtain ⟨V, hV⟩ := Rec.IwasawaFamilies.exists_open η hε
  let W : OpenSubgroup 𝒢 := ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) 𝒢 n⟩
  have (g : 𝒢) : ∃ (m : ℕ) (h : 𝒢), ∀ u : Rec.Char p 𝒢, (∀ a : K, ‖a‖ = 1 → u.on A.art a = 1) → u.toC g = u.on A.art U.π ^ m * u.toC h ^ p ^ n := by
    obtain ⟨a, h, e : h ^ p ^ n = g / A.art a⟩ := A.artin_dense.exists_mem_open (W.isOpen.preimage (continuous_div_left' g)) ⟨g, by simp⟩
    obtain ⟨j, hj⟩ := U.exists_zpow a.ne_zero
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j (Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)))
    refine ⟨m, A.art (.mk0 _ U.ne) ^ (j / (p ^ n : ℕ)) * h, fun u hu => ?_⟩
    have := hu (a / U.π ^ j) (by rw [norm_div, norm_zpow, ← hj, div_self (norm_ne_zero_iff.2 a.ne_zero)])
    rw [map_div₀, map_zpow₀, Rec.Ops.on_unit _ _ a.ne_zero, Units.mk0_val, Rec.Ops.on_unit _ _ U.ne, ← map_zpow] at this
    rw [Rec.Ops.on_unit _ _ U.ne, ← map_pow u.toC, ← map_pow u.toC, ← map_mul, mul_pow, e, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hm,
      Int.emod_add_ediv_mul, map_mul, ← eq_of_div_eq_one this, ← map_mul, mul_div_cancel]
  choose m h H using this
  obtain ⟨σ, _, c, g, R⟩ : ∃ (σ : Type) (_ : Fintype σ) (c : σ → Rec.CompletedUnramifiedIntegers p K) (g : σ → 𝒢), ∀ χ : Rec.Char p 𝒢,
      (∀ g ∈ V ⊓ W, ‖χ.toC g - 1‖ ≤ ε) → ‖χ.val θ - ∑ d, c d * χ.toC (g d)‖ ≤ ε := ⟨_, _, _, _, fun χ h => Rec.IwasawaFamilies.riemann h θ⟩
  refine ⟨∑ d, monomial (m (g d)) ((c d).1 * η.toC (g d)), fun u hu sm => ?_⟩
  have := R (η * u) (by
    rintro _ ⟨hg, g, rfl⟩
    simpa using Rec.IwasawaFamilies.norm_mul_sub (η.norm_toC (g ^ p ^ n)).le norm_one.le (hV (g ^ p ^ n) hg).le (hn _ (sm g)))
  rw [← sub_add_sub_cancel _ (∑ d, c d * (η * u).toC (g d))]
  refine Rec.Ser.add_le' this ?_
  rw [eval_finset_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun d _ => ?_
  simp only [eval_monomial, Rec.IwasawaFamilies.toC_mul, H (g d) u hu, mul_assoc, ← mul_sub, ← mul_sub_one]
  refine Rec.IwasawaFamilies.norm_mul_le_of (Rec.IwasawaFamilies.norm_coe _) ?_
  simpa only [norm_mul, norm_pow, Rec.Char.norm_toC, Rec.Ops.norm_on u _ U.ne, one_pow, one_mul] using hn _ (sm (h (g d)))

theorem algChar_ne (k : Rec.Emb p K → ℤ) {a : K} (h : a ≠ 0) : Rec.algChar k a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((_root_.map_ne_zero τ).2 h)

theorem exists_pow_one {F M : Type} [NormedField F] [ProperSpace F] [Monoid M] (f : F → M) (mul : ∀ a b, f (a * b) = f a * f b)
    (h : ∀ᶠ a in 𝓝 1, f a = 1) : ∃ n > 0, ∀ a, ‖a‖ = 1 → f a ^ n = 1 := by
  let g : Metric.sphere (0 : F) 1 →* M := ⟨⟨fun a => f a, h.self_of_nhds⟩, fun a b => mul a b⟩
  have := g.ker.quotient_finite_of_isOpen (g.ker.isOpen_of_mem_nhds (g := 1) ((continuous_subtype_val.tendsto (1 : Metric.sphere (0 : F) 1)).eventually h))
  exact ⟨g.ker.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun a ha =>
    (map_pow g ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ _).symm.trans (g.ker.pow_index_mem _)⟩

theorem exists_crys (k : Rec.Emb p K → ℤ) : ∃ n > 0, ∃ η : Rec.Char p 𝒢, ∀ a : K, ‖a‖ = 1 → η.on A.art a = Rec.algChar (fun τ => k τ * (n : ℕ)) a := by
  obtain ⟨η, hη⟩ := A.exists_hasIntegerWeights k
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨n, hn, H⟩ := exists_pow_one (Rec.smooth (η.on A.art) k)
    (fun a b => by simp only [Rec.smooth, Rec.algChar, map_mul, mul_zpow, Finset.prod_mul_distrib, mul_div_mul_comm])
    (by filter_upwards [hη, eventually_ne_nhds (one_ne_zero' K)] with a h a0 using (div_eq_one_iff_eq (algChar_ne k a0)).2 h)
  refine ⟨n, hn, η ^ (n : ℤ), fun a ha => ?_⟩
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have := H a ha
  rw [Rec.smooth, div_pow, Rec.Ops.on_unit _ _ a0] at this
  rw [Rec.Ops.on_unit _ _ a0, Rec.IwasawaFamilies.toC_zpow, map_zpow, zpow_natCast, eq_of_div_eq_one this]
  simp only [Rec.algChar, zpow_mul, zpow_natCast, Finset.prod_pow]

open Rec in
theorem norm_gamma_mul {χ : Rec.Char p 𝒢} {k} (h : ∀ a : K, ‖a‖ = 1 → χ.on A.art a = Rec.algChar k a) (h1 : Rec.smooth (χ.on A.art) k U.π ≠ 1)
    (h2 : Rec.smooth (χ.on A.art) k U.π ≠ ((p : ℂ_[p]) ^ U.f)⁻¹) :
    ‖gammaStar z U (χ.on A.art) k * gammaStar z U ((A.eps / χ).on A.art) (1 - k)‖ = rootDisc p K ^ 2 := by
  have mul {a : K} (a0 : a ≠ 0) (j : ℤ) (hj : ‖a‖ = ‖U.π‖ ^ j) :
      Rec.smooth ((A.eps / χ).on A.art) (1 - k) a * Rec.smooth (χ.on A.art) k a = (((p : ℂ_[p]) ^ U.f) ^ j)⁻¹ := by
    rw [Rec.smooth, Rec.smooth, div_mul_div_comm, ← Ops.on_mul, div_mul_cancel, ← Ops.algChar_add a0, sub_add_cancel, A.epsArtin U a j hj,
      div_div_cancel_left' (algChar_ne 1 a0)]
  have ne {a : K} (ha : ‖a‖ = 1) : a ≠ 0 := by rintro rfl; simp at ha
  have un (a : K) (ha : ‖a‖ = 1) : Rec.smooth (χ.on A.art) k a = 1 := (div_eq_one_iff_eq (algChar_ne k (ne ha))).2 (h a ha)
  have un' (a : K) (ha : ‖a‖ = 1) : Rec.smooth ((A.eps / χ).on A.art) (1 - k) a = 1 := by
    simpa [un a ha] using mul (ne ha) 0 (by rw [ha, zpow_zero])
  obtain ⟨m, hm, H⟩ := Rec.exists_invGamma_unr z U
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← _root_.map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  rw [eq_inv_of_mul_eq_one_left hm, ← inv_pow, ← inv_pow, ← np, ← norm_pow, ← norm_pow]
  have e := mul U.ne 1 (zpow_one _).symm
  have Q0 : (p : ℂ_[p]) ^ U.f ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [zpow_one] at e
  have w0 := mul_ne_zero_iff.1 (e.trans_ne (inv_ne_zero Q0))
  have h3 : Rec.smooth ((A.eps / χ).on A.art) (1 - k) U.π ≠ 1 := fun h => h2 (by rw [← e, h, one_mul])
  rw [gammaStar, gammaStar, mul_mul_mul_comm, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun τ _ => by simp [Nat.factorial_ne_zero, -Int.pred_toNat],
    H _ un w0.2 h1, H _ un' w0.1 h3, ← inv_eq_iff_eq_inv.2 e, inv_pow, mul_pow]
  have := sub_ne_zero.2 h1.symm
  have := sub_ne_zero.2 h3.symm
  obtain ⟨_, _⟩ := w0
  exact congrArg _ (by field_simp)

theorem norm_eq_one {δ} (hδ : δ ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K)) {η : Rec.Char p 𝒢} {k} (hη : ∀ a : K, ‖a‖ = 1 → η.on A.art a = Rec.algChar k a)
    (k0 : k ≠ 0) (k1 : k ≠ 1) (N : ℕ) (H : ∀ χ : Rec.Char p 𝒢, Rec.HasIntegerWeights (χ.on A.art) k → Fine A χ k ∧ Fine A (A.eps / χ) (1 - k) →
      ‖Rec.gammaStar z U (χ.on A.art) k * Rec.gammaStar z U ((A.eps / χ).on A.art) (1 - k)‖ = Rec.rootDisc p K ^ 2 →
      ∀ x y, ‖(χ.toC x - 1) * (χ.toC y - A.eps.toC y)‖ ^ N ≤ ‖δ χ‖) : ∃ χ, ‖δ χ‖ = 1 := by
  have nm (c : Qp p) : ‖c - 1‖ = ‖(c : ℂ_[p]) - 1‖ := by rw [← norm_algebraMap' ℂ_[p], map_sub, map_one]; rfl
  have := fun c => A.exists_unr U (c := c)
  simp only [nm] at this
  choose! u u1 u2 u3 using this
  have η0 := (_root_.map_ne_zero (η.on A.art)).2 U.ne
  have inj := (mul_right_injective₀ η0).comp (UniformSpace.Completion.coe_injective (Qp p))
  have ne (w) := ((mul_left_injective₀ (inv_ne_zero (algChar_ne k U.ne))).comp inj).tendsto_cofinite.eventually (eventually_cofinite_ne w)
  have low : ∀ᶠ c : Qp p in cofinite, ‖(c : ℂ_[p]) - 1‖ < 1 → ∀ x y,
      ‖((η * u c).toC x - 1) * ((η * u c).toC y - A.eps.toC y)‖ ^ N ≤ ‖δ (η * u c)‖ := by
    filter_upwards [inj.tendsto_cofinite.eventually ((eventually_cofinite.1 (eventually_fine A k)).image fun χ => Rec.Char.on χ A.art U.π).eventually_cofinite_notMem,
      ne 1, ne ((p : ℂ_[p]) ^ U.f)⁻¹] with c f a b hc
    simp only [comp_apply, ← u1 c hc, ← Rec.Ops.on_mul, ← div_eq_mul_inv] at f a b
    have cr (a : K) (ha : ‖a‖ = 1) : (η * u c).on A.art a = Rec.algChar k a := by rw [Rec.Ops.on_mul, u2 c hc a ha, mul_one, hη a ha]
    exact H _ (hasWeights_of_eq_on_units cr) (by_contra fun h => f ⟨_, fun g => h (g (hasWeights_of_eq_on_units cr)), rfl⟩) (norm_gamma_mul A z U cr a b)
  have sep {θ : Rec.Char p 𝒢} {l} (w : Rec.HasIntegerWeights (θ.on A.art) l) (ne : k ≠ l) :
      ∃ x, η.toC x - θ.toC x ≠ 0 ∧ ∀ c : Qp p, ‖(c : ℂ_[p]) - 1‖ < 1 → (u c).toC x = 1 := by
    obtain ⟨a, ha, h⟩ : ∃ a : K, ‖a‖ = 1 ∧ θ.on A.art a ≠ Rec.algChar k a := by
      by_contra! h
      obtain ⟨μ, m⟩ := exists_mu A θ
      exact ne (funext ((Rec.emb_surjective K).forall.2 fun s => Int.cast_injective (((A.hasWts_iff m).1 (hasWeights_of_eq_on_units h) s).symm.trans ((A.hasWts_iff m).1 w s))))
    have a0 : a ≠ 0 := by rintro rfl; simp at ha
    use A.art (.mk0 a a0)
    simp only [← Rec.Ops.on_unit _ _ a0, hη a ha]
    exact ⟨sub_ne_zero.2 h.symm, fun c hc => u2 c hc a ha⟩
  obtain ⟨x, x0, hx⟩ := sep (A.hasIntegerWeights_of_finite .one) k0
  obtain ⟨y, y0, hy⟩ := sep A.hasIntegerWeights_eps k1
  obtain ⟨b, b0, hb⟩ : ∃ b > 0, ∀ᶠ c : Qp p in cofinite, ‖(c : ℂ_[p]) - 1‖ < 1 → b ≤ ‖δ (η * u c)‖ :=
    ⟨_, pow_pos (norm_pos_iff.2 (mul_ne_zero x0 y0)) N, low.mono fun c h hc => by simpa [hx c hc, hy c hc] using h hc x y⟩
  refine ⟨η * u 1, (Rec.iwasawaFunctionRing₂.norm_le hδ _).antisymm (le_of_tendsto (x := 𝓝[<] 1) (f := fun r : ℝ => (r * r) ^ N)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_)⟩
  let g := A.art (.mk0 _ U.ne)
  have := Rec.Ser.sub_lt' (η.norm_sub_one g) (A.eps.norm_sub_one g)
  rw [sub_sub_sub_cancel_right] at this
  filter_upwards [Ioo_mem_nhdsLT (η.norm_sub_one g), Ioo_mem_nhdsLT this] with r r1 r2
  have r0 := (norm_nonneg _).trans_lt r1.1
  obtain ⟨w, hw⟩ := Rec.Ser.exists_norm_btwn p r0 r1.2
  obtain ⟨c, ⟨c0, c1⟩, l1, l2⟩ := exists_alg (low.and hb) ((isOpen_Ioo (a := r) (b := 1)).preimage (f := fun x : ℂ_[p] => ‖x - 1‖) (by fun_prop)) (x := w + 1) (by simpa using hw)
  obtain ⟨ρ, ρ0, ρ1⟩ := exists_between c1
  obtain ⟨P, hP⟩ := exists_poly A U hδ η ρ1 (half_pos b0)
  rw [← norm_const (f := fun c => δ (η * u c)) (P := P) (fun c h => by
    rw [← u1 c (h.trans ρ1)]; exact (hP _ (u2 c (h.trans ρ1)) fun g => (u3 c (h.trans ρ1) g).trans h.le).trans_lt (half_lt_self b0))
    (hb.mono fun c h l => h (l.trans ρ1)) ρ0 (l2 c1)]
  have far {w} (h : ‖η.toC g - w‖ < r) : r ≤ ‖(η * u c).toC g - w‖ := by
    have : r < ‖η.toC g * c - η.toC g‖ := by rwa [← mul_sub_one, norm_mul, η.norm_toC, one_mul]
    rw [Rec.IwasawaFamilies.toC_mul, ← Rec.Ops.on_unit (u c) _ U.ne, u1 c c1]
    exact this.le.trans (Rec.IwasawaFamilies.norm_eq (by rw [sub_sub_sub_cancel_left]; exact h.trans this)).ge
  refine le_trans ?_ (l1 c1 g g)
  rw [norm_mul]; gcongr; exacts [far r1.1, far r2.1]

theorem exists_ratio (R : Rec.Char p 𝒢 → ℂ_[p] → ℂ_[p] → Prop) (η) (hη : ∀ θ, IsOfFinOrder θ → ∃ u v, u ≠ 0 ∧ R (η * θ) u v) (N : ℕ)
    (H : ∀ x y, ∃ f ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), ∀ χ u v, R χ u v → f χ * u = ((χ.toC x - 1) * (χ.toC y - A.eps.toC y)) ^ N * v) :
    ∃ δ ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), ∀ χ u v, A.Reg χ → R χ u v → δ χ * u = v := by
  choose f hf H using H
  have mem (x y) := pow_mem (mul_mem (sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa x) (one_mem _)) (sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa y) (Rec.iwasawaFunctionRing₂.const_mem (A.eps_mem y)))) N
  have eq (x y x' y') (χ : Rec.Char p 𝒢) :
      ((χ.toC x - 1) * (χ.toC y - A.eps.toC y)) ^ N * f x' y' χ = ((χ.toC x' - 1) * (χ.toC y' - A.eps.toC y')) ^ N * f x y χ := by
    refine sub_eq_zero.1 (congrFun (Rec.iwasawaFunctionRing₂.eq_zero (sub_mem (mul_mem (mem x y) (hf x' y')) (mul_mem (mem x' y') (hf x y))) η fun θ h => ?_) χ)
    obtain ⟨u, v, u0, r⟩ := hη θ h
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply, sub_eq_zero]
    rw [← mul_left_inj' u0, mul_assoc, mul_assoc, H _ _ _ _ _ r, H _ _ _ _ _ r, mul_left_comm]
  have (x : 𝒢) : ∃ P : (Rec.CompletedUnramifiedIntegers p K)[X], P.Monic ∧ ∀ t : ℂ_[p], aeval t P = ((t - 1) * (t - A.eps.toC x)) ^ N :=
    ⟨_, ((monic_X_sub_C 1).mul (monic_X_sub_C ⟨_, A.eps_mem x⟩)).pow N, fun t => by simp only [map_pow, map_mul, map_sub, aeval_X, aeval_C]; rfl⟩
  choose P mon hP using this
  obtain ⟨γ, hγ⟩ := A.exists_free
  obtain ⟨δ, hδ, e⟩ := Rec.iwasawaFunctionRing₂.hartogs hγ (fun i => mon (γ i)) (fun i => hf (γ i) (γ i)) fun χ => by rw [hP, hP, eq]
  refine ⟨δ, hδ, fun χ u v reg r => ?_⟩
  have zero {u} (hu : u ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K)) (h : ∀ χ : Rec.Char p 𝒢, aeval (χ.toC (γ 0)) (P (γ 0)) * u χ = 0) : u χ = 0 := by
    refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (χ.norm_sub_one (γ 1))) fun n => ?_)
    obtain ⟨g, hg, e⟩ := Rec.iwasawaFunctionRing₂.hartogs hγ (f := ![0, u]) (P := ![P (γ 0), (Polynomial.X - Polynomial.C 1) ^ n])
      (Fin.forall_fin_two.2 ⟨mon _, (monic_X_sub_C _).pow n⟩) (Fin.forall_fin_two.2 ⟨zero_mem _, hu⟩) fun χ => by simpa using h χ
    rw [show u χ = (χ.toC (γ 1) - 1) ^ n * g χ by simpa using e 1 χ, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (Rec.iwasawaFunctionRing₂.norm_le hg χ)
  obtain ⟨x, hx⟩ := exists_ne A reg.1
  obtain ⟨y, hy⟩ := exists_ne A reg.2
  rw [Rec.IwasawaFamilies.toC_one] at hx
  rw [← mul_right_inj' (pow_ne_zero N (mul_ne_zero hx hy)), ← H _ _ _ _ _ r, ← mul_assoc]
  refine congrArg (· * u) (sub_eq_zero.1 (zero (sub_mem (mul_mem (mem (A.gal x) (A.gal y)) hδ) (hf (A.gal x) (A.gal y))) fun χ => ?_))
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply]
  rw [mul_sub, mul_left_comm, ← e 0, hP, eq, sub_self]

end ArtinSoluble.L.CharacterCase.CocycleWedge
