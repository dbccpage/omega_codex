import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ThinOrders
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.MahlerCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrimitiveSymbol
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.RationalCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
noncomputable section
open Filter Topology Function
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Vec.OverconvergentProduct
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {F : Model 𝔈 K}
  {I R : Type} [Fintype I] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R] {ε η δ : ℝ}

theorem map_mahler {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : I → A) (g m) :
    f (mahlerCoefficient z g m) = mahlerCoefficient (fun i => f (z i)) (fun k => f (g k)) m := by
  have h {A : Type} [CommRing A] (g : (I →₀ ℕ) → A) (k a) : pair g (MvPolynomial.monomial k a) = a * g k := by
    rw [show MvPolynomial.monomial k a = a • MvPolynomial.basisMonomials I A k by simp [MvPolynomial.smul_monomial], map_smul, pair,
      Module.Basis.constr_basis, smul_eq_mul]
  have (P : MvPolynomial I A) : f (pair g P) = pair (fun k => f (g k)) (P.map f) := by
    induction P using MvPolynomial.induction_on' <;> simp_all
  simp [mahlerCoefficient, this]

theorem norm_mahler_one_le (h : 0 ≤ δ) (m : I →₀ ℕ) : ‖mahlerCoefficient 1 (fun _ => (1 : R)) m‖ ≤ δ ^ m.degree := by
  induction m using Smooth.ind with
  | zero => simp [Smooth.mahler_zero]
  | succ m i _ =>
    rw [Smooth.mahler_add_single]
    simp only [Pi.one_apply, mul_one, sub_self, mahlerCoefficient, ← Pi.zero_def, map_zero, LinearMap.zero_apply, norm_zero]; positivity

theorem algHom_const (n : ℤ) (u : Kˣ) :
    (algHom (fun _ => n) u : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (Algebra.norm ℚ_[p] (u : K) ^ n) := by
  rw [algHom_apply, Finset.prod_zpow, map_zpow₀, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p),
    Algebra.norm_eq_prod_embeddings, map_prod]; rfl

theorem logNorm_le {u : Kˣ} (h : ‖(u : K) - 1‖ ≤ ε) (k : ε < (p : ℝ)⁻¹) : ‖logNorm (u : K)‖ ≤ ε := by
  have := FarTwistSite.algHom_near ((norm_nonneg _).trans h) (k.trans (Pow.inv_p_lt p)) (fun _ => 1) h
  rw [Pow.mem_nearOne, algHom_const, zpow_one, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap'] at this
  exact (HasLog.norm_padicLog_eq₂ (this.trans_lt k)).trans_le this

theorem tendsto_logNorm (b : Mat K N) :
    Tendsto (fun r : ℚ_[p] => logNorm (1 + r • b).det / r) (𝓝[≠] 0) (𝓝 (Algebra.trace ℚ_[p] K b.trace)) := by
  obtain ⟨w, hw, w0, e⟩ : ∃ w : ℚ_[p] → ℚ_[p], Continuous w ∧ w 0 = Algebra.trace ℚ_[p] K b.trace ∧
      ∀ r : ℚ_[p], Algebra.norm ℚ_[p] (1 + r • b).det - 1 = r * w r := by
    have B := Module.finBasis ℚ_[p] K
    let f := (Matrix.compAlgEquiv (Fin N) _ ℚ_[p] ℚ_[p]).toAlgHom.comp (Algebra.leftMulMatrix B).mapMatrix
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℚ_[p], ∀ r : ℚ_[p], (1 + r • f b).det = 1 + (f b).trace * r + Q.eval r * r ^ 2 :=
      ⟨_, fun r => Matrix.det_one_add_smul r _⟩
    refine ⟨fun r => (f b).trace + Q.eval r * r, by fun_prop, ?_, fun r => ?_⟩
    · rw [show b.trace = ∑ i, b i i from rfl, map_sum]
      simp [Matrix.trace, Algebra.trace_eq_matrix_trace B, f, Fintype.sum_prod_type]
    have : Algebra.norm ℚ_[p] (1 + r • b).det = (f (1 + r • b)).det :=
      (Algebra.norm_eq_matrix_det B _).trans (Matrix.det_det _ (Algebra.leftMulMatrix B).toRingHom)
    rw [this, map_add, map_one, map_smul, hQ]; ring
  refine ((hw.tendsto' 0 _ w0).mono_left nhdsWithin_le_nhds).congr_dist (squeeze_zero' (g := fun r => p * ‖r‖ * ‖w r‖ ^ 2)
    (.of_forall fun _ => dist_nonneg) ?_ ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds))
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [(Continuous.tendsto' (f := fun r => ‖r * w r‖) (by fun_prop) 0 0 (by simp)).eventually_le_const (Pow.inv_p_pos p)]
    with r h (r0 : r ≠ 0)
  have := HasLog.norm_padicLog_sub_le (p := p) ((congrArg norm (e r)).trans_le h)
  rw [e] at this
  rw [dist_eq_norm', div_sub' r0, norm_div, div_le_iff₀ (norm_pos_iff.2 r0)]
  exact this.trans_eq (by rw [norm_mul]; ring)

theorem det_near {b : I → Mat K N} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hb : ∀ i r c, ‖b i r c‖ ≤ ε) (k : I →₀ ℕ) :
    ‖(latPt b k).det - 1‖ ≤ ε := by
  have := CoefficientExtension₂.ultra K
  have := FiniteDimensional.complete ℚ_[p] K
  have := (Smooth.Bd.det h0 (A := fun k : I →₀ ℕ => latPt b k) (Smooth.bd_entry h0 h1 (.id K) hb 2)).osc (by positivity) k
  rwa [Smooth.latPt_zero, Matrix.det_one, one_mul] at this

structure Small (𝔉 : Frame N F) (j : ℕ) (η ε : ℝ) (u : Two N F → Kˣ) : Prop where
  pos : 0 < ε
  le : ε ≤ (p : ℝ)⁻¹ ^ 2
  lt : ε < 1
  ent : ∀ i r c, ‖𝔉.b j i r c‖ ≤ ε
  eq : ∀ i, (u i : K) = (1 + 𝔉.b j i).det
  near : ∀ i, ‖(u i : K) - 1‖ ≤ (p : ℝ)⁻¹
  main : ‖logNorm (u (.inl 𝔉.o) : K) / (p : ℚ_[p]) ^ (2 * j)‖ = 1
  deep : ∀ v : Kˣ, ‖(v : K) - 1‖ ≤ ε ^ 2 → ‖logNorm (v : K)‖ ≤ η * ‖logNorm (u (.inl 𝔉.o) : K)‖
  other : ∀ i ≠ .inl 𝔉.o, ‖logNorm (u i : K)‖ ≤ η * ‖logNorm (u (.inl 𝔉.o) : K)‖

theorem sq_lt : (p : ℝ)⁻¹ ^ 2 < (p : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ (Pow.inv_p_pos p) (Pow.inv_p_lt p) one_lt_two

theorem isUnit_of_near {u : K} (h : ‖u - 1‖ < 1) : IsUnit u := Ne.isUnit fun e => by
  rw [e, zero_sub, norm_neg, norm_one] at h; exact h.false

theorem norm_two (𝔉 : Frame N F) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := 𝔉.isThin.seven
  exact_mod_cast Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 (by omega))

theorem eventually_small (𝔉 : Frame N F) (hη : 0 < η) (hδ : 0 < δ) : ∀ᶠ j in atTop, ∃ ε ≤ δ, ∃ u, Small 𝔉 j η ε u := by
  have r0 (j : ℕ) : (p : ℚ_[p]) ^ (2 * j) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have T : Tendsto (fun j : ℕ => (p : ℚ_[p]) ^ (2 * j)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).comp (tendsto_id.const_mul_atTop' two_pos)
  have h (B : ℝ) {ε : ℝ} (h : 0 < ε) := (T.norm.mul_const B).eventually_le_const (u := ε) (by simpa)
  obtain ⟨B, B0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i r c, ‖𝔉.b₀ i r c‖ ≤ B := Eventually.exists (f := atTop) <|
    (eventually_gt_atTop 0).and (by simp only [eventually_all]; exact fun _ _ _ => eventually_ge_atTop _)
  filter_upwards [h B hδ, h B (pow_pos (Pow.inv_p_pos p) 2), h (B ^ 2) hη, eventually_all.2 fun i =>
    Metric.tendsto_nhds.1 ((tendsto_logNorm (𝔉.b₀ i)).comp (tendsto_nhdsWithin_iff.2 ⟨T, .of_forall r0⟩)) _ (lt_min one_pos hη)]
    with j a b c d
  have rp := norm_pos_iff.2 (r0 j)
  have e0 := mul_pos rp B0
  have ep := b.trans_lt sq_lt
  have e1 := ep.trans (Pow.inv_p_lt p)
  have ent i r c : ‖𝔉.b j i r c‖ ≤ ‖(p : ℚ_[p]) ^ (2 * j)‖ * B :=
    (norm_smul ((p : ℚ_[p]) ^ (2 * j)) (𝔉.b₀ i r c)).trans_le (mul_le_mul_of_nonneg_left (hB i r c) rp.le)
  have near i := det_near e0.le e1.le ent (0 + .single i 1)
  simp only [Smooth.latPt_succ, Smooth.latPt_zero] at near
  choose u hu using fun i => isUnit_of_near ((near i).trans_lt e1)
  have d i : ‖logNorm (u i : K) / (p : ℚ_[p]) ^ (2 * j) - if i = .inl 𝔉.o then 2 else 0‖ < min 1 η := by
    rw [hu, ← 𝔉.trace_b₀, ← dist_eq_norm]; exact d i
  have main := (lt_min_iff.1 (d (.inl 𝔉.o))).1
  rw [if_pos rfl, ← norm_two 𝔉] at main
  have main := (Padic.norm_eq_of_norm_sub_lt_right main).trans (norm_two 𝔉)
  have m := (div_eq_one_iff_eq rp.ne').1 ((norm_div _ _).symm.trans main)
  refine ⟨_, a, u, e0, b, e1, ent, hu, fun i => hu i ▸ (near i).trans ep.le, main, fun v hv => ?_, fun i hi => ?_⟩ <;> rw [m]
  · refine (logNorm_le hv ((pow_le_of_le_one e0.le e1.le two_ne_zero).trans_lt ep)).trans ?_
    linear_combination ‖(p : ℚ_[p]) ^ (2 * j)‖ * c
  · have := (lt_min_iff.1 (d i)).2.le
    rwa [if_neg hi, sub_zero, norm_div, div_le_iff₀ rp] at this

theorem Small.norm_mahler_centre_mul_le {𝔉 : Frame N F} {j u} (h : Small 𝔉 j η ε u) (ψ : Kˣ →* R) (T : R) (d0 : 0 ≤ δ) (d1 : δ < 1)
    (hp : ‖(p : R)‖ ≤ δ ^ 2) (hψ : ∀ v : Kˣ, ‖(v : K) - 1‖ < 1 → ‖ψ v‖ ≤ 1)
    (deep : ∀ v : Kˣ, ‖(v : K) - 1‖ ≤ (p : ℝ)⁻¹ → ‖logNorm (v : K)‖ ≤ η * ‖logNorm (u (.inl 𝔉.o) : K)‖ → ‖ψ v - 1‖ ≤ δ ^ 2)
    (hT : ‖ψ (u (.inl 𝔉.o)) - (1 + T)‖ ≤ δ ^ 2) {g : (Two N F →₀ ℕ) → R} (hg : ∀ m, ‖mahlerCoefficient 1 g m‖ ≤ δ ^ m.degree) (m) :
    ‖mahlerCoefficient (centre 𝔉.o T) (fun k => g k * ext0 ψ (latPt (𝔉.b j) k).det) m‖ ≤ δ ^ m.degree := by
  have d2 := pow_le_of_le_one d0 d1.le two_ne_zero
  have e2 := pow_le_of_le_one h.pos.le h.lt.le two_ne_zero
  have ev (v : Kˣ) : ext0 ψ v = ψ v := Units.val_injective.extend_apply _ _ _
  refine norm_mahler_mul_det_le h.pos h.le h.ent d1 (hp.trans d2) (ext0 ψ) (fun v w a b => ?_) (fun v a => ?_) (fun v a => ?_) (fun i => ?_) hg m
  · obtain ⟨v, rfl⟩ := isUnit_of_near a; obtain ⟨w, rfl⟩ := isUnit_of_near b
    rw [← Units.val_mul, ev, ev, ev, map_mul]
  · obtain ⟨v, rfl⟩ := isUnit_of_near a; exact ev v ▸ hψ v a
  · obtain ⟨v, rfl⟩ := isUnit_of_near ((a.trans e2).trans_lt h.lt)
    exact ev v ▸ deep v (a.trans (e2.trans (h.le.trans sq_lt.le))) (h.deep v a)
  · rw [← h.eq, ev, centre]
    split_ifs with e
    exacts [e ▸ hT.trans d2, (deep _ (h.near i) (h.other i e)).trans d2]

theorem far_root {u : Kˣ} (hu : ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹) (hl : ∀ k : ℕ, logNorm (u ^ k).1 = k * logNorm (u : K)) {j : ℕ}
    (h : ‖logNorm (u : K) / (p : ℚ_[p]) ^ (2 * j)‖ = 1) : ∀ᶠ x in far 𝔈 K, IsAlg x.χ ∧ 1 ≤ x.n / 2 - j ∧
      ∃ a : ℚ_[p], ‖a‖ = 1 ∧ (sm x.χ u : ℂ_[p]) = ex 𝔈 (a / (p : ℚ_[p]) ^ (2 * (x.n / 2 - j))) := by
  have := CoefficientExtension₂.ultra K
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have add a b : ex 𝔈 (a + b) = ex 𝔈 a * ex 𝔈 b := by simp [ex, UniformSpace.Completion.coe_mul]
  have pow a (n : ℕ) : ex 𝔈 a ^ n = ex 𝔈 (n * a) := by
    induction n with
    | zero => simp [FarTwistSite.ex_eq_one.2]
    | succ n ih => simp [pow_succ, ih, add_mul, add]
  refine eventually_far.2 fun k => ⟨2 * (j + k + 1), fun x hn hx => ⟨hx.isAlg, by omega, ?_⟩⟩
  have prim : IsPrimitiveRoot (ex 𝔈 ((p : ℚ_[p]) ^ k)⁻¹) (p ^ k) := by
    refine ⟨by simp [pow, FarTwistSite.ex_eq_one, p0], fun l e => ?_⟩
    rw [pow, FarTwistSite.ex_eq_one, ← div_eq_mul_inv, norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ p0)), Padic.norm_p_pow] at e
    exact_mod_cast (Padic.norm_int_le_pow_iff_dvd (p := p) l k).1 (by exact_mod_cast e)
  have e := hx.sm_eq (u ^ p ^ k) (by
    rw [Units.val_pow_eq_pow_val, pow_succ]
    exact (Pow.pow_p_pow_le p le_rfl (Pow.inv_p_lt p).le hu k).trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  rw [hl, mul_left_comm, mul_div_assoc, ← pow, map_pow, Units.val_pow_eq_pow_val,
    ← div_eq_one_iff_eq (pow_ne_zero _ (FarTwistSite.fin_ex 𝔈 _).isUnit.ne_zero), ← div_pow] at e
  obtain ⟨i, -, e⟩ := prim.eq_pow_of_pow_eq_one e
  rw [eq_div_iff (FarTwistSite.fin_ex 𝔈 _).isUnit.ne_zero, pow, ← add] at e
  obtain ⟨d, e1, e2⟩ : ∃ d, 2 * (x.n / 2 - j) = k + d + 1 ∧ x.n = 2 * j + (k + d + 1) := by
    obtain ⟨r, hr⟩ := hx.even; exact ⟨2 * (r - j) - k - 1, by omega⟩
  have n1 : ‖((x.η : ℤ_[p]) : ℚ_[p]) * (logNorm (u : K) / (p : ℚ_[p]) ^ (2 * j))‖ = 1 := by rw [norm_mul, h]; simp
  refine ⟨(i * p ^ d : ℕ) * p + ((x.η : ℤ_[p]) : ℚ_[p]) * (logNorm (u : K) / (p : ℚ_[p]) ^ (2 * j)),
    (Padic.norm_eq_of_norm_sub_lt_right ?_).trans n1, ?_⟩
  · rw [n1, add_sub_cancel_right, ← Nat.cast_mul]; exact Padic.norm_natCast_lt_one_iff.2 (dvd_mul_left _ _)
  · rw [← e, e1, e2]; congr 1; push_cast; field_simp; ring

theorem norm_smoothPart_sub_le {χ : Kˣ →ₜ* ℂ_[p]ˣ} (h : IsAlg χ) {u : Kˣ} (hu : ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖(sm χ u : ℂ_[p]) - χ u‖ ≤ (p : ℝ)⁻¹ := by
  have := CoefficientExtension₂.ultra K
  rw [show χ u = sm χ u * algHom (integerWeights χ) u from (div_mul_cancel _ _).symm, norm_sub_rev, Units.val_mul, ← mul_sub_one, norm_mul,
    (FarTwistSite.isOfFinOrder_smoothPart h (Pow.norm_of_sub_one (hu.trans_lt (Pow.inv_p_lt p)))).norm_eq_one, one_mul]
  exact FarTwistSite.algHom_near (Pow.inv_p_pos p).le (Pow.inv_p_lt p) _ hu

theorem exists_one_le (𝔉 : Frame N F) {j m : ℕ} {T : ℂ_[p]} (hT : ‖T‖ = cyc p m) {κ}
    (h : IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ) {a : ℚ_[p]} (ha : ‖a‖ = 1)
    (e : ‖ex 𝔈 (a / (p : ℚ_[p]) ^ (2 * m)) - (1 + T)‖ < ‖T‖ ^ (p ^ 3 * (Fintype.card (Two N F) + 1))) : ∃ a, 1 ≤ ‖κ 0 a‖ := by
  have t0 := (cyc_pos m).trans_eq hT.symm
  have t1 := hT.trans_lt (cyc_lt m)
  have hw Γ : weil 𝔈 Γ ∈ (𝔈.disc (Two N F)).int :=
    Disc.holIn_mono (by rintro _ ⟨z, hz, rfl⟩; exact mem_integers_iff_norm_le_one₅.2 ((norm_algebraMap' _ z).trans_le hz.2)) (weil_mem 𝔈 Γ)
  have hn Γ (x : Two N F → 𝔈.X) : ‖weil 𝔈 Γ x‖ = 1 := Pow.norm_of_sub_one (norm_weil_sub_one 𝔈 Γ x)
  have c1 l : ‖𝔉.co 1 l‖ ≤ 1 := by
    have := 𝔉.isThin.left l 𝔉.o
    rw [Matrix.of_apply, 𝔉.B_o, mul_one] at this
    rw [this]; split_ifs <;> simp
  have hx := (𝔉.pt_mem_box_iff m (e := 1) (by norm_num) le_rfl ((a / 2) • 1, 1)).2
    ⟨fun l => by rw [map_smul, Pi.smul_apply, norm_smul, norm_div, ha, norm_two 𝔉, div_one, one_mul]; exact c1 l, c1⟩
  refine IsKernel.exists_one_le h (isRad_radii (by positivity) (Real.rpow_lt_one t0.le t1 (by norm_num)))
    ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ t0.le t1.le)) (fun i => sub_mem (hw _) (Disc.const_mem (mem_integers_iff_norm_le_one₅.2 ?_)))
    (mul_mem (hw _) (prod_mem fun _ _ => hw _)) (fun i => (hx i).trans_lt ?_) (by simp only [Frame.g, Frame.E, WeilPairingCoordinate, Pi.mul_apply,
      Finset.prod_apply, norm_mul, norm_prod, hn, Finset.prod_const_one, mul_one]) fun i => ?_
  · unfold centre; split_ifs
    exacts [Pow.add_le norm_one.le t1.le rfl, norm_one.le]
  · have := hp.out.pos
    rw [← hT]
    cases i <;> exact Real.rpow_lt_rpow (by positivity) (Real.rpow_lt_rpow_of_exponent_gt t0 t1 (by norm_num)) (by positivity)
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_lt_one (by positivity), 𝔉.weilPairingCoordinate_eq_basis, 𝔉.E_pt, mul_one, mul_smul_one, Matrix.trace_smul,
    map_smul, 𝔉.trace_b₀, centre]
  split_ifs
  · rwa [smul_eq_mul, div_mul_cancel₀ _ two_ne_zero]
  · rw [FarTwistSite.ex_eq_one.2 (by simp), sub_self, norm_zero]; positivity

variable (𝒱 : Weight N) (b : I → Mat K N) (C : 𝒱.End K ℂ_[p])

theorem katz_of_eq (χ) {k : I →₀ ℕ} {g : GL (Fin N) K} (h : g.1 = latPt b k) :
    katz 𝒱 b χ C k = algHom (fun _ => -(N : ℤ)) g.det * coef 𝒱 (fun _ => C) g⁻¹ * χ g.det := by
  rw [katz, ← h, ext0, Units.val_injective.extend_apply, coef, inv_inv]
  simp [Weight.twist]; ring

theorem katz_eq (χ k) : katz 𝒱 b χ C k = katz 𝒱 b 1 C k * ext0 (fun u => (χ u : ℂ_[p])) (latPt b k).det := by
  by_cases h : IsUnit (latPt b k)
  · obtain ⟨g, h⟩ := h
    rw [katz_of_eq _ _ _ _ h, katz_of_eq _ _ _ _ h, ← h, ← Matrix.GeneralLinearGroup.val_det_apply, ext0, Units.val_injective.extend_apply]
    simp
  · simp [katz, ext0, extend_apply' _ _ _ h]

theorem katz_zero (χ) : katz 𝒱 b χ C 0 = C.trace := by
  rw [katz_of_eq _ _ _ _ (g := 1) Smooth.latPt_zero.symm]; simp [coef]

variable {𝒱 C}

theorem katz_mem (hC : IsRat 𝒱 C) (k) : katz 𝒱 b 1 C k ∈ RationalInterpolation.F2 p := by
  by_cases h : IsUnit (latPt b k)
  · rw [katz_of_eq _ _ _ _ h.choose_spec, algHom_const]
    exact mul_mem (mul_mem ⟨_, unramifiedQuadraticInclusion.commutes _⟩ (hC _)) (one_mem _)
  · simp [katz, ext0, extend_apply' _ _ _ h]

variable (I) in
theorem exists_factor {𝒱' : Weight N} {C' : 𝒱'.End K ℂ_[p]} (hC : IsRat 𝒱 C) (hC' : IsRat 𝒱' C') (h : ‖C.trace + C'.trace‖ ≤ 1) :
    ∃ ε > 0, ∀ b : I → Mat K N, (∀ i r c, ‖b i r c‖ ≤ ε) → ∃ g : (I →₀ ℕ) → Z2 p,
      (∀ k, inc (g k) = katz 𝒱 b 1 C k + katz 𝒱' b 1 C' k) ∧ ∀ m, (p : Z2 p) ^ m.degree ∣ mahlerCoefficient 1 g m := by
  obtain ⟨ε, e0, H⟩ := norm_mahler_katz_le (I := I) 𝒱 C
  obtain ⟨ε', e0', H'⟩ := norm_mahler_katz_le (I := I) 𝒱' C'
  refine ⟨_, lt_min e0 e0', fun b hb => ?_⟩
  simp only [le_min_iff, forall_and] at hb
  have k m : ‖mahlerCoefficient 1 (katz 𝒱 b 1 C + katz 𝒱' b 1 C') m‖ ≤ 1 * (p : ℝ)⁻¹ ^ m.degree := by
    by_cases e : m = 0
    · simpa [e, Smooth.mahler_zero, katz_zero]
    · rw [one_mul]; exact Pow.add_le (H b hb.1 m e) (H' b hb.2 m e) (by simp [mahlerCoefficient])
  choose g hg using fun n => RationalInterpolation.exists_inc (add_mem (katz_mem b hC n) (katz_mem b hC' n))
    ((Smooth.bd_of_norm_mahler_le k (Pow.inv_p_pos p).le (Pow.inv_p_lt p).le 1).1 n)
  refine ⟨g, hg, fun m => CoefficientExtension₂.pow_dvd.2 ((norm_algebraMap' ℂ_[p] _).ge.trans (show ‖inc (mahlerCoefficient 1 g m)‖ ≤ _ from ?_))⟩
  simp only [map_mahler, hg, Pi.one_apply, map_one]
  exact (k m).trans_eq (one_mul _)

end ArtinSoluble.L.Vec.OverconvergentProduct
