import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
import Gln.ForMathlib.Compatibility.Lemmas

open Filter Topology IsUltrametricDist

namespace ArtinSoluble.P

variable {p : ℕ} [hp : Fact p.Prime] {C σ ι : Type} [NormedField C]

namespace Disc

theorem norm_hasSum_le [IsUltrametricDist C] {f : ι → C} {x : C} (h : HasSum f x) {r : ℝ} (h0 : 0 ≤ r) (hr : ∀ i, ‖f i‖ ≤ r) :
    ‖x‖ ≤ r := h.tsum_eq ▸ norm_tsum_le_of_forall_le_of_nonneg h0 hr

theorem norm_add_of_lt [IsUltrametricDist C] {a b : C} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem norm_hasSum_eq [IsUltrametricDist C] {f : ι → C} {x : C} (h : HasSum f x) (i : ι) (h0 : 0 < ‖f i‖)
    (hi : ∀ k ≠ i, ‖f k‖ < ‖f i‖) : ‖x‖ = ‖f i‖ := by
  classical
  refine tendsto_nhds_unique (Tendsto.norm h) (tendsto_const_nhds.congr' ((eventually_ge_atTop {i}).mono fun s hs => ?_))
  dsimp only
  rw [← Finset.add_sum_erase s f (hs (Finset.mem_singleton_self i)), norm_add_of_lt]
  exact Finset.sum_induction _ (‖·‖ < ‖f i‖) (fun a b ha hb => (norm_add_le_max a b).trans_lt (max_lt ha hb))
    (by simpa using h0) fun k hk => hi k (Finset.ne_of_mem_erase hk)

variable [Fintype σ]

theorem prod_le_single {f : σ → ℝ} (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) (s : σ) : ∏ s, f s ≤ f s := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  exact mul_le_of_le_one_right (h0 s) (Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _)

noncomputable def wt (χ : Chars p σ) (m : σ → ℕ) : ℝ := ∏ s, ‖coord χ s‖ ^ m s

theorem wt_nonneg (χ : Chars p σ) (m) : 0 ≤ wt χ m := by unfold wt; positivity

theorem wt_anti (χ : Chars p σ) : Antitone (wt χ) := fun _ _ h => Finset.prod_le_prod₀ (fun _ _ => by positivity)
  fun s _ => pow_le_pow_of_le_one (norm_nonneg _) (coord_lt χ s).le (h s)

theorem wt_le_one (χ : Chars p σ) (m) : wt χ m ≤ 1 := (wt_anti χ (a := 0) fun _ => Nat.zero_le _).trans (by simp [wt])

theorem summable_wt (χ : Chars p σ) : Summable fun m : σ →₀ ℕ => wt χ m := by
  classical
  refine (summable_of_sum_le (c := ∏ s, ∑' k : ℕ, ‖coord χ s‖ ^ k) (wt_nonneg χ) fun u => ?_).comp_injective
    DFunLike.coe_injective
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun s => u.image (· s))
    (fun m hm => Fintype.mem_piFinset.2 fun s => Finset.mem_image_of_mem _ hm) fun _ _ _ => wt_nonneg χ _).trans ?_
  exact (Finset.prod_univ_sum _ fun s k => ‖coord χ s‖ ^ k).ge.trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun s _ =>
    (summable_geometric_of_lt_one (norm_nonneg _) (coord_lt χ s)).sum_le_tsum _ fun _ _ => by positivity)

variable [NormedAlgebra (PadicAlgCl p) C] {a b : MvPowerSeries σ C}

variable (C) in
noncomputable def mon (χ : Chars p σ) (m : σ →₀ ℕ) : C := ∏ s, algebraMap _ C (coord χ s) ^ m s

@[simp] theorem norm_mon (χ : Chars p σ) (m) : ‖mon C χ m‖ = wt χ m := by simp [mon, wt]

theorem ev_eq (a : MvPowerSeries σ C) (χ : Chars p σ) : ev a χ = ∑' m, a.coeff m * mon C χ m := by
  simp [ev, sumAt, mon]

theorem norm_term_le {M : ℝ} {c : C} (h : ‖c‖ ≤ M) (χ : Chars p σ) (m) : ‖c * mon C χ m‖ ≤ M * wt χ m :=
  norm_mul_le_of_le h (norm_mon χ m).le

theorem summable_norm (ha : Bdd a) (χ : Chars p σ) : Summable fun m => ‖a.coeff m * mon C χ m‖ :=
  let ⟨M, h⟩ := ha; ((summable_wt χ).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => norm_term_le (h m) χ m

theorem norm_ev_le {M : ℝ} (h : ∀ m, ‖a.coeff m‖ ≤ M) (χ : Chars p σ) : ‖ev a χ‖ ≤ M := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  rw [ev_eq]
  exact norm_tsum_le_of_forall_le fun m =>
    (norm_term_le (h m) χ m).trans (mul_le_of_le_one_right ((norm_nonneg _).trans (h 0)) (wt_le_one _ _))

theorem ev_monomial (m : σ →₀ ℕ) (c : C) (χ : Chars p σ) : ev (.monomial m c) χ = c * mon C χ m := by
  classical simp [ev_eq, MvPowerSeries.coeff_monomial]

@[simp] theorem ev_C (c : C) (χ : Chars p σ) : ev (.C c) χ = c := by simpa [mon] using ev_monomial 0 c χ
@[simp] theorem ev_zero (χ : Chars p σ) : ev (0 : MvPowerSeries σ C) χ = 0 := by simp [ev_eq]
@[simp] theorem ev_one (χ : Chars p σ) : ev (1 : MvPowerSeries σ C) χ = 1 := ev_C 1 χ

@[simp] theorem ev_X (s : σ) (χ : Chars p σ) : ev (.X s) χ = algebraMap _ C (coord χ s) := by
  classical exact (ev_monomial _ _ _).trans (by simp [mon, Finsupp.single_apply])

theorem ev_smul (c : C) (a : MvPowerSeries σ C) (χ : Chars p σ) : ev (c • a) χ = c * ev a χ := by
  simp [ev_eq, mul_assoc, tsum_mul_left]

theorem ev_binom (n : σ → ℕ) (t u : σ → C) (h : ∀ m, a.coeff m = ∏ s, u s ^ m s * t s ^ (n s - m s) * (n s).choose (m s))
    (χ : Chars p σ) : ev a χ = ∏ s, (t s + u s * algebraMap _ C (coord χ s)) ^ n s := by
  classical
  simp only [add_comm (t _), add_pow]
  rw [ev_eq, ← Finsupp.equivFunOnFinite.symm.tsum_eq, Finset.prod_univ_sum, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [h, mon, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => by simp; ring
  · intro m hm
    obtain ⟨s, hs⟩ : ∃ s, n s < m s := by simpa using hm
    rw [h, Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Nat.choose_eq_zero_of_lt hs]), zero_mul]

variable [CompleteSpace C]

theorem hasSum_ev (ha : Bdd a) (χ : Chars p σ) : HasSum (fun m => a.coeff m * mon C χ m) (ev a χ) :=
  ev_eq a χ ▸ (summable_norm ha χ).of_norm.hasSum

theorem add_ev (ha : Bdd a) (hb : Bdd b) (χ : Chars p σ) : ev (a + b) χ = ev a χ + ev b χ := by
  rw [← ((hasSum_ev ha χ).add (hasSum_ev hb χ)).tsum_eq]; simp [ev_eq, add_mul]

theorem ev_sub (ha : Bdd a) (hb : Bdd b) (χ : Chars p σ) : ev (a - b) χ = ev a χ - ev b χ := by
  rw [← ((hasSum_ev ha χ).sub (hasSum_ev hb χ)).tsum_eq]; simp [ev_eq, sub_mul]

theorem ev_sum (s : Finset ι) {a : ι → MvPowerSeries σ C} (ha : ∀ i, Bdd (a i)) (χ : Chars p σ) :
    ev (∑ i ∈ s, a i) χ = ∑ i ∈ s, ev (a i) χ := by
  rw [← (hasSum_sum fun i _ => hasSum_ev (ha i) χ).tsum_eq]; simp [ev_eq, Finset.sum_mul]

theorem mul_ev (ha : Bdd a) (hb : Bdd b) (χ : Chars p σ) : ev (a * b) χ = ev a χ * ev b χ := by
  classical
  have h1 := summable_norm ha χ
  have h2 := summable_norm hb χ
  have h3 := summable_mul_of_summable_norm h1 h2
  rw [ev_eq, ev_eq, ev_eq, h1.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2.of_norm h3]
  refine tsum_congr fun m => ?_
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 hk, mon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

@[simps] noncomputable def evHom {A : Type} [CommRing A] (j : A →+* C) (hj : ∀ a, ‖j a‖ ≤ 1) (χ : Chars p σ) :
    MvPowerSeries σ A →+* C where
  toFun a := ev (a.map j) χ
  map_one' := by simp
  map_zero' := by simp
  map_mul' _ _ := by rw [map_mul]; exact mul_ev ⟨1, fun _ => hj _⟩ ⟨1, fun _ => hj _⟩ χ
  map_add' _ _ := by rw [map_add]; exact add_ev ⟨1, fun _ => hj _⟩ ⟨1, fun _ => hj _⟩ χ

theorem tendsto_ev {l : Filter ι} {a : ι → MvPowerSeries σ C} {M : ℝ} (hM : ∀ i m, ‖(a i).coeff m‖ ≤ M)
    (h : ∀ m, Tendsto (fun i => (a i).coeff m) l (𝓝 (b.coeff m))) (χ : Chars p σ) :
    Tendsto (fun i => ev (a i) χ) l (𝓝 (ev b χ)) := by
  simp only [ev_eq]
  exact tendsto_tsum_of_dominated_convergence ((summable_wt χ).mul_left M) (fun m => (h m).mul_const _)
    (.of_forall fun i m => norm_term_le (hM i m) χ m)

theorem hasSum_ev_of_coeff {a : ι → MvPowerSeries σ C} {M : ℝ} (h0 : 0 ≤ M) (hM : ∀ i m, ‖(a i).coeff m‖ ≤ M)
    (h : ∀ m, HasSum (fun i => (a i).coeff m) (b.coeff m)) (χ : Chars p σ) : HasSum (fun i => ev (a i) χ) (ev b χ) := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  refine (tendsto_ev (a := fun s : Finset ι => ∑ i ∈ s, a i) (M := M) (fun s m => ?_) (fun m => ?_) χ).congr
    fun s => ev_sum s (fun i => ⟨M, hM i⟩) χ
  all_goals simp only [map_sum]
  exacts [norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => hM i m, h m]

variable (p C) in
theorem cauchy (m : σ →₀ ℕ) (M : ℝ) {r c : ℝ} (h0 : 0 ≤ r) (hc : r < c) : ∃ (I : Type) (_ : Finite I) (χ : I → Chars p σ),
    ∀ a : MvPowerSeries σ C, (∀ m, ‖a.coeff m‖ ≤ M) → (∀ i, ‖ev a (χ i)‖ ≤ r) → ‖a.coeff m‖ < c := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  have c0 := h0.trans_lt hc
  obtain ⟨u, u1, hu⟩ : ∃ u : PadicAlgCl p, ‖u‖ < 1 ∧ r < c * ‖u‖ ^ ∑ s, m s := by
    obtain ⟨n, hn, n0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one c0).2 hc)).eventually_lt_const
      (pow_pos (show 0 < ‖(p : PadicAlgCl p)‖ by simp [hp.out.ne_zero]) (∑ s, m s))).and (eventually_gt_atTop 0)).exists
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) n0
    refine ⟨u, lt_of_pow_lt_pow_left₀ n zero_le_one (by rw [← norm_pow, hu, one_pow]; exact norm_p_lt),
      (div_lt_iff₀' c0).1 (lt_of_pow_lt_pow_left₀ n (by positivity) ?_)⟩
    rwa [pow_right_comm, ← norm_pow, hu]
  obtain ⟨N, N1, hN, hm⟩ : ∃ N : ℕ, ‖(N : PadicAlgCl p)‖ = 1 ∧ M * ‖u‖ ^ N < c * ‖u‖ ^ ∑ s, m s ∧ ∀ s, m s < N := by
    obtain ⟨k, hk⟩ := eventually_atTop.1 ((((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) u1).const_mul M).eventually_lt_const
      ((mul_zero M).trans_lt (h0.trans_lt hu))).and (eventually_all.2 fun s => eventually_gt_atTop (m s)))
    refine ⟨1 + p * k, ?_, hk _ (by nlinarith [hp.out.pos])⟩
    push_cast
    rw [norm_add_of_lt, norm_one]
    rw [norm_one, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)).trans_lt norm_p_lt
  have N0 : NeZero N := ⟨by rintro rfl; simp at N1⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  have ζ0 := hζ.ne_zero N0.1
  have ζ1 : ‖ζ‖ = 1 := (hζ.isOfFinOrder N0.1).norm_eq_one
  choose χ hχ using fun v : σ → Fin N => (unique_char (fun s => ζ ^ (v s).1 * u) (by simp [ζ1, u1])).exists
  refine ⟨_, inferInstance, χ, fun a hM hr => not_le.1 fun hm' => ?_⟩
  let G (i k : ℕ) := ∑ v : Fin N, (ζ ^ k / ζ ^ i) ^ v.1 * u ^ k
  have G1 (i k) : ‖G i k‖ ≤ ‖u‖ ^ k := norm_sum_le_of_forall_le_of_nonneg (by positivity) (by simp [ζ1])
  have H : HasSum (fun k => a.coeff k * algebraMap _ C (∏ s, G (m s) (k s)))
      (∑ v, ev a (χ v) * algebraMap _ C (∏ s, (ζ ^ m s)⁻¹ ^ (v s).1)) := by
    refine (hasSum_sum fun v _ => (hasSum_ev ⟨M, hM⟩ (χ v)).mul_right _).congr_fun fun k => ?_
    simp only [G, Fintype.prod_sum, map_sum, Finset.mul_sum, mon, ← map_pow, ← map_prod, mul_assoc, ← map_mul,
      ← Finset.prod_mul_distrib, hχ]
    refine Finset.sum_congr rfl fun v _ => congrArg (_ * algebraMap _ C ·) (Finset.prod_congr rfl fun s _ => ?_)
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have main : c * ‖u‖ ^ ∑ s, m s ≤ ‖a.coeff m * algebraMap _ C (∏ s, G (m s) (m s))‖ := by
    have e (i) : ‖G i i‖ = ‖u‖ ^ i := by simp [G, ζ0, N1]
    simp only [norm_mul, norm_algebraMap', norm_prod, e, Finset.prod_pow_eq_pow_sum]
    gcongr
  refine (hu.trans_le main).not_ge ?_
  rw [← norm_hasSum_eq H m (by linarith) fun k hk => ?_]
  · exact norm_sum_le_of_forall_le_of_nonneg h0 fun v _ => by simpa [ζ1] using hr v
  obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 hk
  refine (norm_mul_le_of_le (hM k) ?_).trans_lt (hN.trans_le main)
  rw [norm_algebraMap', norm_prod]
  refine (prod_le_single (fun _ => norm_nonneg _) (fun _ => (G1 _ _).trans (pow_le_one₀ (norm_nonneg _) u1.le)) s).trans ?_
  rcases le_or_gt N (k s) with h | h
  · exact (G1 _ _).trans (pow_le_pow_of_le_one (norm_nonneg _) u1.le h)
  have ne : ζ ^ k s / ζ ^ m s ≠ 1 := fun e => hs (hζ.pow_inj h (hm s) (eq_of_div_eq_one e))
  simp only [G, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (_ ^ ·), geom_sum_eq ne, div_pow, pow_right_comm, pow_right_comm ζ (m s), hζ.pow_eq_one]
  simp

theorem norm_coeff_le (ha : Bdd a) {r : ℝ} (h : ∀ χ : Chars p σ, ‖ev a χ‖ ≤ r) (m) : ‖a.coeff m‖ ≤ r :=
  not_lt.1 fun hc => let ⟨M, hM⟩ := ha; let ⟨_, _, _, H⟩ := cauchy p C m M ((norm_nonneg _).trans (h 1)) hc
    (H a hM fun _ => h _).false

theorem norm_one_add_coord (χ : Chars p σ) (s) : ‖1 + coord χ s‖ = 1 := by
  rw [norm_add_of_lt (by simpa using coord_lt χ s), norm_one]

theorem exists_translate {M : ℝ} (hM : ∀ m, ‖a.coeff m‖ ≤ M) (θ : Chars p σ) : ∃ b : MvPowerSeries σ C,
    (∀ m, ‖b.coeff m‖ ≤ M) ∧ (∀ m, ‖a.coeff m‖ = M → ‖b.coeff m‖ = M) ∧ ∀ χ, ev b χ = ev a (θ * χ) := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  have M0 := (norm_nonneg _).trans (hM 0)
  obtain ⟨P, hP⟩ : ∃ P : (σ →₀ ℕ) → MvPowerSeries σ C, ∀ n m, (P n).coeff m =
    ∏ s, algebraMap _ C (1 + coord θ s) ^ m s * algebraMap _ C (coord θ s) ^ (n s - m s) * (n s).choose (m s) :=
    ⟨fun n m => ∏ s, algebraMap _ C (1 + coord θ s) ^ m s * algebraMap _ C (coord θ s) ^ (n s - m s) * (n s).choose (m s),
      fun _ _ => rfl⟩
  have P0 {n m} (h : ¬ m ≤ n) : (P n).coeff m = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, n s < m s := by simpa [Finsupp.le_def] using h
    rw [hP, Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Nat.choose_eq_zero_of_lt hs])]
  have P1 (n m) : ‖a.coeff n * (P n).coeff m‖ ≤ M * wt θ ⇑(n - m) := by
    refine norm_mul_le_of_le (hM n) ?_
    simp only [hP, norm_prod, norm_mul, norm_pow, norm_algebraMap', norm_one_add_coord, one_pow, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun s _ => mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)
  have P2 (n m) := (P1 n m).trans (mul_le_of_le_one_right M0 (wt_le_one _ _))
  have hs (m) : Summable fun n => a.coeff n * (P n).coeff m := by
    rw [← (add_left_injective m).summable_iff fun n hn => by rw [P0 fun h => hn ⟨_, tsub_add_cancel_of_le h⟩, mul_zero]]
    exact .of_norm_bounded ((summable_wt θ).mul_left M) fun n => (P1 _ _).trans (by rw [add_tsub_cancel_right])
  obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries σ C, ∀ m, HasSum (fun n => a.coeff n * (P n).coeff m) (b.coeff m) :=
    Classical.skolem.1 hs
  have b1 (m) := norm_hasSum_le (hb m) M0 (P2 · m)
  refine ⟨b, b1, fun m hm => ?_, fun χ => (hasSum_ev_of_coeff (a := fun n => a.coeff n • P n) M0 P2 hb χ).unique
    ((hasSum_ev ⟨M, hM⟩ _).congr_fun fun n => by rw [ev_smul, ev_binom _ _ _ (hP n)]; simp [mon, coord_mul])⟩
  rcases M0.eq_or_lt with h | h
  · exact (b1 m).antisymm (h ▸ norm_nonneg _)
  have e : ‖a.coeff m * (P m).coeff m‖ = M := by simp [hP, -map_add, norm_one_add_coord, hm]
  refine (norm_hasSum_eq (hb m) m (e ▸ h) fun n hn => ?_).trans e
  rw [e]
  by_cases le : m ≤ n
  · obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 hn
    exact (P1 n m).trans_lt (mul_lt_of_lt_one_right h ((prod_le_single (fun _ => by positivity)
      (fun s => pow_le_one₀ (norm_nonneg _) (coord_lt θ s).le) s).trans_lt
        (pow_lt_one₀ (norm_nonneg _) (coord_lt θ s) (by have := le s; rw [Finsupp.tsub_apply]; omega))))
  · simpa [P0 le] using h

end Disc
end ArtinSoluble.P
