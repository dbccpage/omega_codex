import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.OverconvergentSums
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries

open Filter Topology WittVector

noncomputable section
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}
  {m n : ℕ} {s c : Finset C} {M M' : ℝ} {ω : Type}

theorem ball_level (l : m ≤ n) (h0 : 0 ≤ M') (h : M ^ p ^ m ≤ M' ^ p ^ n) : B.ball m c M ⊆ B.ball n c M' :=
  fun _ ⟨x, k, e⟩ => ⟨x, fun a => ⟨conv_mono l (k a).1, bd_of_pow l (fun i => pow_le_pow_left₀ term_nonneg ((k a).2 i) _) h0 h⟩, e⟩

theorem bounded_level (l : m ≤ n) {t : Set B.F} : B.Bounded m t → B.Bounded n t := fun ⟨c, M, a, h⟩ =>
  ⟨c, max (M ^ p ^ m) 1, a, h.trans (ball_level l (by positivity) (le_sup_left.trans (le_self_pow₀ le_sup_right (NeZero.ne _))))⟩

theorem null_level (l : m ≤ n) {x : ω → B.F} : B.Null m x → B.Null n x := fun ⟨b, c, a, h⟩ =>
  ⟨bounded_level l b, c, a, fun ε e => (h _ (pow_pos e (p ^ (n - m)))).mono fun _ h =>
    ball_level l e.le (by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel l]) h⟩

theorem comb_mem_graph (t : Finset ω) (e : ω → C) {z : ω → WittVector p B.T} (h : ∀ a, B.Conv n (z a)) :
    (∑ a ∈ t, e a • B.wit (z a), ∑ a ∈ t, e a * B.ιW n (z a)) ∈ B.graph n := by
  simpa only [Algebra.smul_def] using sum_mem_graph t e fun a => (gr (h a)).mem

theorem norm_ι_ball {x : B.F} (h : x ∈ B.ball n c M) : x ∈ B.R n ∧ ‖B.ι n x‖ ≤ (∑ a ∈ c, ‖a‖) * M := by
  obtain ⟨z, h, rfl⟩ := h
  obtain ⟨r, e⟩ := mem_graph_iff.1 (comb_mem_graph c (fun a => a) fun a => (h a).1)
  rw [e, Finset.sum_mul]
  exact ⟨r, norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le le_rfl (Bd.norm (h a).2 (gr (h a).1))⟩

theorem continuous_ι (R : B.Banach m) (l : m ≤ n) : Continuous (R.ι n l) := Metric.continuous_iff.2 fun x ε e =>
  ⟨ε ^ p ^ n, by positivity, fun y h => by
    rw [dist_eq_norm] at h ⊢
    rw [← map_sub]; exact lt_of_pow_lt_pow_left₀ _ e.le ((R.norm_ι n l _).trans_lt h)⟩

theorem exists_null_sum [Countable ω] {x : ω → B.F} (h : B.Null m x) :
    ∃ S, B.Bounded m {S} ∧ ∀ n, m ≤ n → HasSum (fun w => B.ι n (x w)) (B.ι n S) := by
  classical
  obtain ⟨⟨c, M, ac, b⟩, d, ad, h⟩ := h
  obtain ⟨f, hf⟩ := exists_injective_nat ω
  let P := fun w (k : ℕ) => x w ∈ B.ball m (c ∪ d) (max M 1 * (p : ℝ)⁻¹ ^ k)
  choose z hz e using fun w => Nat.findGreatest_spec (P := P w) (f w).zero_le (ball_mono Finset.subset_union_left (by simp) (b ⟨w, rfl⟩))
  have t : Tendsto (fun w => Nat.findGreatest (P w) (f w)) cofinite atTop := tendsto_atTop.2 fun k => by
    filter_upwards [h _ (mul_pos (lt_max_of_lt_right one_pos : 0 < max M 1) (pow_pos (q0 (p := p)) k)),
      (Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite).eventually_ge_atTop k] with w a b
    exact Nat.le_findGreatest b (ball_mono Finset.subset_union_right le_rfl a)
  have t := (((tendsto_inv_prime_pow_zero₃ (p := p)).comp t).const_mul (max M 1)).pow (p ^ m)
  rw [mul_zero, zero_pow (NeZero.ne _)] at t
  choose Z hZ using fun a => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (G := BoundaryBanachRing B m)
    (f := fun w => ⟨z w a, (hz w a).1⟩) (squeeze_zero_norm (E := BoundaryBanachRing B m) (fun w => size_pow_le_of_bound (hz w a).2) t)
  refine ⟨∑ a ∈ c ∪ d, a • B.wit (inc (Z a)), ⟨c ∪ d, ∑ a ∈ c ∪ d, sz (Z a), Finset.forall_mem_union.2 ⟨ac, ad⟩, ?_⟩, fun n l => ?_⟩
  · exact Set.singleton_subset_iff.2 (ball_sum (Finset.sum_nonneg fun a _ => (bd_sz _).nonneg) fun a ha =>
      ⟨ha, conv_inc _, (bd_sz _).mono (Finset.single_le_sum (fun a _ => (bd_sz (Z a)).nonneg) ha)⟩)
  rw [ι_of_mem (comb_mem_graph _ _ fun a => conv_mono l (conv_inc _))]
  refine (hasSum_sum fun a _ => (HasSum.map (α := (banach B m).R) (hZ a) _ (continuous_ι (banach B m) l)).mul_left a).congr_fun fun w => ?_
  rw [e w, ι_of_mem (comb_mem_graph _ _ fun a => conv_mono l (hz w a).1)]; rfl

theorem exists_smul_sum (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {y : ω → C} (hy : ∀ w, y w ∈ AdjoinedIntegerSubring B s) (h0 : Tendsto y cofinite (𝓝 0))
    {b : ω → B.F} (hb : B.Bounded n (Set.range b)) :
    ∃ x u, (x, u) ∈ B.graph n ∧ B.Bounded n {x} ∧ HasSum (fun w => y w • b w) x ∧ HasSum (fun w => y w * B.ι n (b w)) u := by
  classical
  have := B.ultraC
  obtain ⟨ι, _, e, o, alg, sp⟩ := exists_lattice hs
  obtain ⟨c, M, ac, hb⟩ := hb
  choose z hz eq using Set.range_subset_iff.1 hb
  choose v hv using fun w => sp _ (hy w)
  have t : ∀ i, Tendsto (fun w => ‖B.j (v w i)‖) cofinite (𝓝 0) := fun i =>
    squeeze_zero (fun _ => norm_nonneg _) (fun w => o.le (emb_boundary_j B) (v w) i) (by simpa [hv] using h0.norm)
  choose Z sw bd cv sι using fun k : C × ι => exists_sum (fun w => (gr_j (v w k.2)).mul (gr (hz w k.1).1))
    (fun w => (bd_j _).mul (Bd.mono (hz w k.1).2 (le_abs_self M))) (by simpa using (t k.2).mul_const |M|)
    (squeeze_zero_norm (fun w => by rw [map_mul, B.witt_map_eq_algebraMap]; exact nmul' (norm_algebraMap' _ _).le (B.norm_witt_le_one _)) (t k.2))
    (abs_nonneg M) fun w => mul_le_of_le_one_left (abs_nonneg M) (B.norm_j _)
  refine ⟨_, _, comb_mem_graph (c ×ˢ .univ) (fun k => k.1 * e k.2) cv, ⟨(c ×ˢ .univ).image fun k : C × ι => k.1 * e k.2, |M|,
    Finset.forall_mem_image.2 fun k h => (ac _ (Finset.mem_product.1 h).1).mul (alg _),
    Set.singleton_subset_iff.2 (ball_sum (abs_nonneg M) fun k h => ⟨Finset.mem_image.2 ⟨k, h, rfl⟩, cv k, bd k⟩)⟩, ?_, ?_⟩
  · refine (hasSum_sum fun k _ => (sw k).const_smul (k.1 * e k.2)).congr_fun fun w => ?_
    rw [eq w, Finset.smul_sum, Finset.sum_product, ← hv, comb_apply]
    simp only [Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def, map_mul, B.witt_map_eq_algebraMap]; ring
  · refine (hasSum_sum fun k _ => (sι k).mul_left (k.1 * e k.2)).congr_fun fun w => ?_
    rw [eq w, ι_of_mem (comb_mem_graph _ _ fun a => (hz w a).1), Finset.mul_sum, Finset.sum_product, ← hv, comb_apply]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem takes_smul_sum (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {y : ω → C} (hy : ∀ w, y w ∈ AdjoinedIntegerSubring B s) (h0 : Tendsto y cofinite (𝓝 0))
    {b : ω → B.F} (hb : B.Bounded m (Set.range b)) : B.Takes atTop (∑' w, y w • b w) fun n => ∑' w, y w * B.ι n (b w) :=
  takes_of_graph <| (eventually_ge_atTop m).mono fun n l => by
    obtain ⟨x, u, g, -, h, k⟩ := exists_smul_sum hs hy h0 (bounded_level l hb)
    rwa [h.tsum_eq, k.tsum_eq]

theorem exists_zeta (B : Boundary p C) (x : ℚ_[p]) :
    ∃ z : B.T, ‖z - 1‖ < 1 ∧ ∀ n, B.tm n z = algebraMap (PadicAlgCl p) C (B.e (.ofAdd (x / p ^ n))) := by
  have := B.ultraC
  let E := fun x : ℚ_[p] => algebraMap (PadicAlgCl p) C (B.e (.ofAdd x))
  have pw : ∀ x (k : ℕ), E x ^ k = E (k * x) := fun x k => by
    simp only [E, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  have tor : ∀ x, ∃ k, E x ^ p ^ k = 1 := fun x => (((tendsto_inv_prime_pow_zero₃ (p := p)).mul_const ‖x‖).eventually_le_const (u := 1) (by simp)).exists.imp fun k h => by
    rw [pw]; simp only [E]; rw [(B.ker _).2 (by simpa using h)]; simp
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  obtain ⟨z, hz⟩ := B.sharp_surj (fun n => E (x / p ^ n)) fun n => by rw [pw]; exact congrArg E (by field_simp; ring)
  have key : ∀ n x y, B.sharp y = E x → B.tm n (y ^ p ^ n) = E x := fun n x => by
    induction n with
    | zero => intro y h; rwa [pow_zero, pow_one]
    | succ n ih =>
      refine B.fr.surjective.forall.2 fun y h => ?_
      rw [← map_pow, teichmuller_succ_frobenius, pow_succ', pow_mul]
      exact ih _ (by rw [map_pow, ← B.sharp_fr, h]; exact (tor x).elim (B.ς_ζ _))
  have tm := fun n => root_pow n z ▸ key n _ _ (hz n)
  obtain ⟨k, hk⟩ := tor (x / p ^ 0)
  rw [← tm, ← map_pow] at hk
  have h : ‖B.tm 0 (z ^ p ^ k) - B.tm 0 1 - B.sharp (z ^ p ^ k - 1)‖ ≤ (p : ℝ)⁻¹ :=
    (B.teich 0).sub' ((norm_tm_le_one_iff (n := 0)).1 (by rw [hk, norm_one])) norm_one.le
  rw [hk, map_one, sub_self, zero_sub, norm_neg, B.norm_sharp] at h
  exact ⟨z, lt_of_pow_lt_pow_left₀ (p ^ k) zero_le_one (by rw [← norm_pow, sub_pow_char_pow, one_pow, one_pow]; exact h.trans_lt q1), tm⟩

theorem ι_teichmuller (z : B.T) : B.wit (teichmuller p z) ∈ B.ball n {1} ‖B.tm n z‖ ∧ B.ι n (B.wit (teichmuller p z)) = B.tm n z :=
  ⟨⟨_, fun _ => ⟨(ConvergentRingGraph.tch z).conv, Bd.tch z⟩, by simp⟩, ι_of_mem (ConvergentRingGraph.tch z).mem⟩

variable {σ : Type} [Fintype σ]

theorem takes_ev {a : MvPowerSeries σ B.F} (h : B.Bounded m (Set.range fun k => a.coeff k)) (χ : Chars p σ) :
    B.Takes atTop (ev a χ) fun n => ev (C := C) (fun k => B.ι n (a.coeff k)) χ := by
  classical
  convert takes_smul_sum (s := Finset.univ.image fun i => algebraMap _ C (coord χ i)) (y := Disc.mon C χ)
    (Finset.forall_mem_image.2 fun i _ => isIntegral_of_le B (Disc.coord_lt χ i).le)
    (fun k => Subring.prod_mem _ fun i _ => pow_mem (Subring.subset_closure (.inr (Finset.mem_image.2 ⟨i, by simp, rfl⟩))) _)
    (squeeze_zero_norm (fun k => (Disc.norm_mon χ k).le) (Disc.summable_wt χ).tendsto_cofinite_zero) h using 1
  · exact (Disc.ev_eq _ _).trans (tsum_congr fun k => by
      simp only [Disc.mon, Algebra.smul_def, map_prod, map_pow, ← IsScalarTower.algebraMap_apply, mul_comm])
  · exact funext fun n => (Disc.ev_eq _ _).trans (tsum_congr fun k => mul_comm _ _)

theorem exists_isTw (ℓ : σ → ℚ_[p]) (hs : ∀ c ∈ s, B.j.IsIntegralElem c) (y : MvPowerSeries σ C) (hy : ∀ k, y.coeff k ∈ AdjoinedIntegerSubring B s) :
    ∃ a, B.IsTw ℓ (ev y) a ∧ (∀ k, a.coeff k ∈ B.O s) ∧ B.Bounded 0 (Set.range fun k => a.coeff k) := by
  classical
  have := B.ultraC; have := B.complete
  obtain ⟨R, J, J1, Jι⟩ : ∃ (R : B.Banach 0) (J : WittVector p B.k → R.R), (∀ w, ‖J w‖ ≤ 1) ∧ ∀ n l w, R.ι n l (J w) = B.j w :=
    ⟨banach B 0, fun w => ⟨_, (gr_j w).conv⟩, fun w => (size_pow_le_of_bound ((bd_j w).mono (B.norm_j w))).trans (one_pow _).le, fun _ _ w => (gr_j w).eq⟩
  choose z z1 zι using fun i => exists_zeta B (ℓ i)
  have u1 := fun i => R.τ.le_one (Phase.none (z1 i)).le
  have t1 : ∀ i, ‖R.τ.tm (z i) - 1‖ < 1 := fun i => by
    simpa only [map_one] using (R.τ.sub_le (Phase.none (z1 i)).le norm_one.le le_sup_left le_sup_right).trans_lt
      (max_lt R.τ.ε_lt (by rw [R.τ.normTeichmuller₂, R.e_eq, Real.rpow_one]; exact z1 i))
  let K := fun k m : σ →₀ ℕ => ∏ i, R.τ.tm (z i) ^ m i * (R.τ.tm (z i) - 1) ^ (k i - m i) * (k i).choose (m i)
  have Kle : ∀ k m, ‖K k m‖ ≤ ∏ i, ‖R.τ.tm (z i) - 1‖ ^ (k i - m i) := fun k m => (Finset.norm_prod_le _ _).trans <|
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => nmul' (nmul (npow (u1 i) _) (norm_pow_le _ _)) (IsUltrametricDist.norm_natCast_le_one _ _)
  have K1 : ∀ k m, ‖K k m‖ ≤ 1 := fun k m => (Kle k m).trans (Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => pow_le_one₀ (norm_nonneg _) (t1 i).le)
  have K0 : ∀ m, Tendsto (‖K · m‖) cofinite (𝓝 0) := fun m => null_of (fun _ => norm_nonneg _) fun ε e => by
    choose N hN using fun i => exists_pow_lt_of_lt_one e (t1 i)
    filter_upwards [(Set.finite_Iic (Finsupp.equivFunOnFinite.symm N + m)).eventually_cofinite_notMem] with k h
    obtain ⟨i, hi⟩ : ∃ i, ¬ k i ≤ N i + m i := not_forall.1 h
    exact (Kle k m).trans ((Disc.prod_le_single (fun _ => by positivity) (fun i => pow_le_one₀ (norm_nonneg _) (t1 i).le) i).trans
      ((pow_le_pow_of_le_one (norm_nonneg _) (t1 i).le (by omega)).trans (hN i).le))
  obtain ⟨int, N, g, hg, sp⟩ := exists_gens hs
  choose w hw using fun k => sp _ (hy k)
  choose b hb using fun m i => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun k => nmul (J1 (w k i)) (le_refl ‖K k m‖)) (K0 m))
  have b1 : ∀ m i, ‖b m i‖ ≤ 1 := fun m i => (hb m i).tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun k => nmul (J1 _) (K1 _ _)
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries σ B.F, ∀ m, a.coeff m = ∑ i, g i • B.wit (R.incl (b m i)) :=
    ⟨fun m => ∑ i, g i • B.wit (R.incl (b m i)), fun _ => rfl⟩
  have le : AdjoinedIntegerSubring B s ≤ (B.O s).comap (algebraMap C B.F) := Subring.closure_le.2 <| by
    rintro x (⟨w, rfl⟩ | h)
    exacts [Subring.subset_closure (.inl ⟨_, B.witt_map_eq_algebraMap w⟩), Subring.subset_closure (.inr ⟨x, h, rfl⟩)]
  have aO : ∀ m, a.coeff m ∈ B.O s := fun m => ha m ▸ sum_mem fun i _ => by
    rw [Algebra.smul_def]; exact mul_mem (le (hg i)) (Subring.subset_closure (.inl ⟨_, rfl⟩))
  have y1 : ∀ k, ‖y.coeff k‖ ≤ 1 := fun k => (norm_algebraMap' B.F _).ge.trans (O_le_one hs _ (le (hy k)))
  have bd : B.Bounded 0 (Set.range fun k => a.coeff k) := ⟨Finset.univ.image g, 1,
    Finset.forall_mem_image.2 fun i _ => IsIntegral.isAlgebraic <| (int _ (hg i)).elim fun P h =>
      ⟨P.map B.j.rangeRestrict, h.1.map _, by rw [Polynomial.eval₂_map]; exact h.2⟩,
    Set.range_subset_iff.2 fun m => ha m ▸ ball_sum zero_le_one fun i _ =>
      ⟨by simp, R.conv _, bd_of_pow le_rfl (R.term_le _) zero_le_one ((b1 m i).trans (one_pow _).ge)⟩⟩
  refine ⟨a, ⟨⟨1, fun m => O_le_one hs _ (aO m)⟩, fun χ => ⟨(takes_ev bd χ).1, (takes_ev bd χ).2.mono fun n h => h.trans ?_⟩⟩, aO, bd⟩
  let f := R.ι n n.zero_le
  obtain ⟨P, hP⟩ : ∃ P : (σ →₀ ℕ) → MvPowerSeries σ C, ∀ k m, (P k).coeff m = f (K k m) := ⟨fun k m => f (K k m), fun _ _ => rfl⟩
  refine (Disc.hasSum_ev_of_coeff (a := fun k => y.coeff k • P k) zero_le_one (fun k m => ?_) (fun m => ?_) χ).unique
    ((Disc.hasSum_ev ⟨1, y1⟩ _).congr_fun fun k => ?_)
  · rw [map_smul, hP]
    exact nmul (y1 k) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 ((R.norm_ι _ _ _).trans (K1 k m)))
  · show HasSum _ (B.ι n (a.coeff m))
    rw [ha, ι_of_mem (comb_mem_graph _ _ fun i => conv_mono n.zero_le (R.conv _))]
    simp only [← R.ι_eq n n.zero_le]
    refine (hasSum_sum fun i _ => ((hb m i).map f (continuous_ι R _)).mul_left (g i)).congr_fun fun k => ?_
    simp only [map_smul, hP, ← hw, comb_apply, smul_eq_mul, Finset.sum_mul, Function.comp_apply, map_mul, f, Jι, mul_assoc]
  · rw [Disc.ev_smul, Disc.ev_binom (a := P k) k (fun i => B.tm n (z i) - 1) (fun i => B.tm n (z i)) fun m => by simp [hP, K, f, R.iota_teichmuller]]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg (· ^ k i) ?_)
    have : B.θ ℓ n (.ofAdd (Pi.single i 1)) = B.e (.ofAdd (ℓ i / p ^ n)) :=
      congrArg (fun x : ℚ_[p] => B.e (.ofAdd (x / p ^ n))) ((Fintype.sum_eq_single i fun j h => by simp [h]).trans (by simp))
    simp only [zι, coord, ContinuousMonoidHom.mul_apply, this, Units.val_mul, map_sub, map_mul, map_one]
    ring

end ArtinSoluble.P.Bdry
