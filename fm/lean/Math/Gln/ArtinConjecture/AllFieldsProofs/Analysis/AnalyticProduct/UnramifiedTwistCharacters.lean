import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.UnramifiedTwistFamily
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

section Norms
variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem tw_norm_pow_sub_one_le {y : F} (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖y ^ n - 1‖ ≤ ‖y - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : y ^ (n + 1) - 1 = y * (y ^ n - 1) + (y - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    calc ‖y‖ * ‖y ^ n - 1‖ ≤ 1 * ‖y - 1‖ := mul_le_mul hy ih (norm_nonneg _) zero_le_one
      _ = ‖y - 1‖ := one_mul _

theorem tw_norm_le_one {z : F} (h : ‖z - 1‖ < 1) : ‖z‖ ≤ 1 := by
  have e : z = (z - 1) + 1 := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le (by simp))

theorem tw_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem tw_norm_pow_p_sub_one {p : ℕ} {z : F} (h : ‖z - 1‖ < 1) :
    ‖z ^ p - 1‖ ≤ ‖z - 1‖ * max ‖(p : F)‖ ‖z - 1‖ := by
  have hz := tw_norm_le_one h
  have e : z ^ p - 1 = (∑ i ∈ Finset.range p, z ^ i) * (z - 1) := (geom_sum_mul z p).symm
  have e2 : ∑ i ∈ Finset.range p, z ^ i = (p : F) + ∑ i ∈ Finset.range p, (z ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
  exact tw_norm_sum_le _ _ (norm_nonneg _) fun i _ => tw_norm_pow_sub_one_le hz i

theorem tw_tendsto_pow_p_pow {p : ℕ} (hp : ‖(p : F)‖ < 1) {z : F} (h : ‖z - 1‖ < 1) :
    Tendsto (fun m : ℕ => z ^ (p ^ m)) atTop (𝓝 1) := by
  have hc : max ‖(p : F)‖ ‖z - 1‖ < 1 := max_lt hp h
  have hc0 : 0 ≤ max ‖(p : F)‖ ‖z - 1‖ := le_max_of_le_right (norm_nonneg _)
  have key : ∀ m : ℕ, ‖z ^ (p ^ m) - 1‖ ≤ (max ‖(p : F)‖ ‖z - 1‖) ^ m * ‖z - 1‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : ‖z ^ (p ^ m) - 1‖ ≤ ‖z - 1‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc.le))
      have hlt : ‖z ^ (p ^ m) - 1‖ < 1 := hm.trans_lt h
      rw [pow_succ, pow_mul]
      calc ‖(z ^ p ^ m) ^ p - 1‖ ≤ ‖z ^ p ^ m - 1‖ * max ‖(p : F)‖ ‖z ^ p ^ m - 1‖ :=
            tw_norm_pow_p_sub_one hlt
        _ ≤ ((max ‖(p : F)‖ ‖z - 1‖) ^ m * ‖z - 1‖) * max ‖(p : F)‖ ‖z - 1‖ :=
            mul_le_mul ih (max_le_max le_rfl hm) (le_max_of_le_right (norm_nonneg _))
              (mul_nonneg (pow_nonneg hc0 m) (norm_nonneg _))
        _ = (max ‖(p : F)‖ ‖z - 1‖) ^ (m + 1) * ‖z - 1‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) key ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const ‖z - 1‖

end Norms

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem tw_norm_p_K : ‖((p : ℕ) : K)‖ < 1 := by
  have e : ((p : ℕ) : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [e, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem tw_norm_pow_factorial_sub_one [IsUltrametricDist K] {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q)
    {u : K} (hu : ‖u‖ = 1) : ‖u ^ q.factorial - 1‖ < 1 := by
  obtain ⟨r, -, hr⟩ := hϖ.exists_reps
  have hpow : ∀ i : ℕ, ‖u ^ i‖ = 1 := fun i => by rw [norm_pow, hu, one_pow]
  choose f hf using fun i : Fin (q + 1) => (hr (u ^ (i : ℕ)) (hpow i).le).exists
  obtain ⟨i, j, hij, hfe⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have key : ∀ a b : Fin (q + 1), (a : ℕ) < b → f a = f b → ‖u ^ ((b : ℕ) - a) - 1‖ < 1 := by
    intro a b hab he
    have h1 := hf a
    have h2 := hf b
    rw [he] at h1
    have h3 : ‖u ^ (b : ℕ) - u ^ (a : ℕ)‖ < 1 := by
      have e : u ^ (b : ℕ) - u ^ (a : ℕ) = (u ^ (b : ℕ) - r (f b)) + (r (f b) - u ^ (a : ℕ)) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 (by rw [norm_sub_rev]; exact h1))
    have e : u ^ (b : ℕ) - u ^ (a : ℕ) = u ^ (a : ℕ) * (u ^ ((b : ℕ) - a) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
    rw [e, norm_mul, hpow, one_mul] at h3
    exact h3
  have hd : ∃ d : ℕ, 0 < d ∧ d ≤ q ∧ ‖u ^ d - 1‖ < 1 := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(j : ℕ) - i, by omega, by omega, key i j h hfe⟩
    · exact ⟨(i : ℕ) - j, by omega, by omega, key j i h hfe.symm⟩
  obtain ⟨d, hd0, hdq, hd1⟩ := hd
  obtain ⟨n, hn⟩ := Nat.dvd_factorial hd0 hdq
  rw [hn, pow_mul]
  exact (tw_norm_pow_sub_one_le (by rw [norm_pow, hu, one_pow]) n).trans_lt hd1

theorem tw_norm_unif_lt {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) : ‖(ϖ : K)‖ < 1 := (hϖ.lt _).2 le_rfl

theorem tw_norm_unif_pos (ϖ : Kˣ) : 0 < ‖(ϖ : K)‖ := norm_pos_iff.2 ϖ.ne_zero

theorem tw_exists_norm_eq_zpow {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (z : Kˣ) :
    ∃ n : ℤ, ‖(z : K)‖ = ‖(ϖ : K)‖ ^ n := by
  have r0 := tw_norm_unif_pos ϖ
  have r1 := tw_norm_unif_lt hϖ
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 z.ne_zero) ((one_lt_inv₀ r0).2 r1)
  refine ⟨-(n + 1), ?_⟩
  have hw : ‖(z : K) * (ϖ : K) ^ (n + 1)‖ = ‖(z : K)‖ * ‖(ϖ : K)‖ ^ (n + 1) := by
    rw [norm_mul, norm_zpow]
  have hw1 : ‖(z : K) * (ϖ : K) ^ (n + 1)‖ ≤ 1 := by
    rw [hw]
    calc ‖(z : K)‖ * ‖(ϖ : K)‖ ^ (n + 1) ≤ ‖(ϖ : K)‖⁻¹ ^ (n + 1) * ‖(ϖ : K)‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hn2 (zpow_nonneg r0.le _)
      _ = 1 := by rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ r0.ne')]
  have hw2 : ‖(ϖ : K)‖ < ‖(z : K) * (ϖ : K) ^ (n + 1)‖ := by
    rw [hw]
    calc ‖(ϖ : K)‖ = ‖(ϖ : K)‖⁻¹ ^ n * ‖(ϖ : K)‖ ^ (n + 1) := by
          rw [inv_zpow, zpow_add_one₀ r0.ne', ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ r0.ne'), one_mul]
      _ < ‖(z : K)‖ * ‖(ϖ : K)‖ ^ (n + 1) := mul_lt_mul_of_pos_right hn1 (zpow_pos r0 _)
  have hw3 : ‖(z : K) * (ϖ : K) ^ (n + 1)‖ = 1 := by
    by_contra hne
    have := (hϖ.lt _).1 (lt_of_le_of_ne hw1 hne)
    exact absurd hw2 (not_lt.2 this)
  rw [hw] at hw3
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left hw3

def vv (ϖ : Kˣ) (z : Kˣ) : ℤ :=
  open Classical in if h : ∃ n : ℤ, ‖(z : K)‖ = ‖(ϖ : K)‖ ^ n then h.choose else 0

theorem norm_eq_zpow_uniformizerValuation {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (z : Kˣ) : ‖(z : K)‖ = ‖(ϖ : K)‖ ^ vv ϖ z := by
  have h := tw_exists_norm_eq_zpow hϖ z
  unfold vv
  rw [dif_pos h]
  exact h.choose_spec

theorem uniformizerValuation_eq {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) {z : Kˣ} {n : ℤ} (h : ‖(z : K)‖ = ‖(ϖ : K)‖ ^ n) :
    vv ϖ z = n :=
  zpow_right_injective₀ (tw_norm_unif_pos ϖ) (tw_norm_unif_lt hϖ).ne ((norm_eq_zpow_uniformizerValuation hϖ z).symm.trans h)

theorem uniformizerValuation_mul₂ {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (z w : Kˣ) : vv ϖ (z * w) = vv ϖ z + vv ϖ w :=
  uniformizerValuation_eq hϖ (by rw [Units.val_mul, norm_mul, norm_eq_zpow_uniformizerValuation hϖ z, norm_eq_zpow_uniformizerValuation hϖ w,
    ← zpow_add₀ (tw_norm_unif_pos ϖ).ne'])

theorem vv_eq_zero_of_norm_eq_one {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) {z : Kˣ} (h : ‖(z : K)‖ = 1) : vv ϖ z = 0 :=
  uniformizerValuation_eq hϖ (by rw [h, zpow_zero])

theorem vv_one_eq_zero {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) : vv ϖ (1 : Kˣ) = 0 :=
  vv_eq_zero_of_norm_eq_one hϖ (by simp)

def unramifiedChar {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (c : ℂ_[p]ˣ) : Kˣ →* ℂ_[p]ˣ where
  toFun z := c ^ vv ϖ z
  map_one' := by simp only [vv_one_eq_zero hϖ, zpow_zero]
  map_mul' z w := by simp only [uniformizerValuation_mul₂ hϖ, zpow_add]

theorem unramifiedChar_of_norm {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (c : ℂ_[p]ˣ) {z : Kˣ} (hz : ‖(z : K)‖ = 1) :
    unramifiedChar hϖ c z = 1 := by
  show c ^ vv ϖ z = 1
  rw [vv_eq_zero_of_norm_eq_one hϖ hz, zpow_zero]

def ur {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (c : ℂ_[p]ˣ) : Kˣ →ₜ* ℂ_[p]ˣ :=
  ⟨unramifiedChar hϖ c, continuous_of_continuousAt_one (unramifiedChar hϖ c) (by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [LocalCharacterWeights.eventually_norm p K] with z hz
    rw [unramifiedChar_of_norm hϖ c hz, map_one])⟩

theorem algHom_eq_prod (k : Emb p K → ℤ) : algHom k = ∏ σ : Emb p K, LocalCharacterWeights.char ℂ_[p] σ ^ k σ := by
  refine ContinuousMonoidHom.ext fun u => Units.ext ?_
  rw [algHom_apply, LocalCharacterWeights.coe_prod_char, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [map_zpow₀]
  rfl

theorem wt_algHom (k : Emb p K → ℤ) (σ : Emb p K) : wt (algHom k) σ = (k σ : ℂ_[p]) := by
  rw [algHom_eq_prod]
  exact wt_prod_char k σ

theorem weight_unramifiedCharacter {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (c : ℂ_[p]ˣ) (σ : Emb p K) : wt (ur hϖ c) σ = 0 :=
  wt_of_unramified (fun u hu => by show unramifiedChar hϖ c u = 1; exact unramifiedChar_of_norm hϖ c hu) σ

theorem wts_eq_of_wt_eq_intCast {χ : Kˣ →ₜ* ℂ_[p]ˣ} {σ : Emb p K} {n : ℤ} (h : wt χ σ = (n : ℂ_[p])) : integerWeights χ σ = n := by
  show Function.invFun (Int.cast : ℤ → ℂ_[p]) (wt χ σ) = n
  rw [h]
  exact Function.leftInverse_invFun Int.cast_injective n

def kk (s : Bool) (e : ℕ) (σ : Emb p K) : ℤ := if side σ = s then 0 else 2 * (e : ℤ)

theorem twistWeight_eq_mul (s : Bool) (e : ℕ) (σ : Emb p K) : kk s e σ = kk s 1 σ * (e : ℤ) := by
  unfold kk; split_ifs <;> push_cast <;> ring

def th {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) : Kˣ →ₜ* ℂ_[p]ˣ :=
  algHom (kk s e) * ur hϖ (algHom (kk s e) ϖ)⁻¹

theorem wt_th {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) (σ : Emb p K) :
    wt (th hϖ s e) σ = (kk s e σ : ℂ_[p]) := by
  rw [th, wt_mul, wt_algHom, weight_unramifiedCharacter, add_zero]

theorem wts_th_eq_kk {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) (σ : Emb p K) :
    integerWeights (th hϖ s e) σ = kk s e σ := wts_eq_of_wt_eq_intCast (wt_th hϖ s e σ)

theorem isAlg_th {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) : IsAlg (th hϖ s e) := fun σ => by
  rw [wts_th_eq_kk hϖ s e σ]; exact wt_th hϖ s e σ

theorem th_eq {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) (z : Kˣ) :
    th hϖ s e z = algHom (kk s e) (z * ϖ ^ (-vv ϖ z)) := by
  show algHom (kk s e) z * (algHom (kk s e) ϖ)⁻¹ ^ vv ϖ z = algHom (kk s e) (z * ϖ ^ (-vv ϖ z))
  rw [map_mul, map_zpow, zpow_neg, inv_zpow]

theorem th_unit {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) {z : Kˣ} (hz : ‖(z : K)‖ = 1) :
    th hϖ s e z = algHom (kk s e) z := by
  rw [th_eq, vv_eq_zero_of_norm_eq_one hϖ hz, neg_zero, zpow_zero, mul_one]

theorem norm_algHom (k : Emb p K → ℤ) {w : Kˣ} (hw : ‖(w : K)‖ = 1) : ‖(algHom k w : ℂ_[p])‖ = 1 := by
  rw [algHom_apply, norm_prod]
  refine Finset.prod_eq_one fun σ _ => ?_
  have h1 : ‖embIn ℂ_[p] σ (w : K)‖ = 1 := by
    show ‖algebraMap (PadicAlgCl p) ℂ_[p] (σ w)‖ = 1
    rw [norm_algebraMap', LocalCharacterWeights.norm_emb, hw]
  rw [norm_zpow, h1, one_zpow]

theorem norm_ac {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (z : Kˣ) : ‖((z * ϖ ^ (-vv ϖ z) : Kˣ) : K)‖ = 1 := by
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, norm_eq_zpow_uniformizerValuation hϖ z,
    ← zpow_add₀ (tw_norm_unif_pos ϖ).ne', add_neg_cancel, zpow_zero]

theorem norm_th {ϖ : Kˣ} {q : ℕ} (hϖ : IsUnif ϖ q) (s : Bool) (e : ℕ) (z : Kˣ) :
    ‖(th hϖ s e z : ℂ_[p])‖ = 1 := by
  rw [th_eq]; exact norm_algHom _ (norm_ac hϖ z)

theorem algHom_twistWeight (s : Bool) (e : ℕ) (z : Kˣ) : algHom (kk s e) z = (algHom (kk s 1) z) ^ e := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, algHom_apply, algHom_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [twistWeight_eq_mul s e σ, zpow_mul, zpow_natCast]

theorem tw_tendsto_algHom (k : Emb p K → ℤ) : Tendsto (fun z : Kˣ => (algHom k z : ℂ_[p])) (𝓝 1) (𝓝 1) := by
  have h := (Units.continuous_val.comp (map_continuous (algHom k))).tendsto 1
  simpa [Function.comp_def] using h

theorem exists_twists_aux (s : Bool) : ∃ θ : ℕ → Chars Kˣ ℂ_[p], Chars.Affinoid (Set.range θ) ∧ (∀ m, IsAlg (θ m)) ∧
    (∀ m, ∀ σ ∈ cmType K s, integerWeights (θ m) σ = 0) ∧ (∀ B : Emb p K → ℤ, ∀ᶠ m in atTop, ∀ σ ∈ cmType K (!s), B σ ≤ integerWeights (θ m) σ) ∧
    ∀ u : Kˣ, ‖(u : K)‖ = 1 → Tendsto (fun m => (θ m u : ℂ_[p])) atTop (𝓝 1) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨ϖ, f, hϖ⟩ := exists_isUnif K
  generalize p ^ (f + 1) = q at hϖ
  refine ⟨fun m => th hϖ s (q.factorial * p ^ m), ⟨fun g => ⟨1, ?_⟩, fun ε hε => ?_⟩, fun m => isAlg_th hϖ s _, ?_, ?_, ?_⟩
  · rintro χ ⟨m, rfl⟩
    exact (norm_th hϖ s _ g).le
  · filter_upwards [LocalCharacterWeights.eventually_norm p K, Metric.tendsto_nhds.1 (tw_tendsto_algHom (kk s 1)) ε hε] with z hz1 hz2
    rintro χ ⟨m, rfl⟩
    show ‖(th hϖ s (q.factorial * p ^ m) z : ℂ_[p]) - 1‖ ≤ ε
    rw [th_unit hϖ s _ hz1, algHom_twistWeight, Units.val_pow_eq_pow_val]
    refine (tw_norm_pow_sub_one_le (norm_algHom _ hz1).le _).trans ?_
    rw [← dist_eq_norm]
    exact hz2.le
  · intro m σ hσ
    show integerWeights (th hϖ s (q.factorial * p ^ m)) σ = 0
    rw [wts_th_eq_kk]
    have hs : side σ = s := by simpa [cmType] using hσ
    simp [kk, hs]
  · intro B
    have hev : ∀ σ : Emb p K, ∀ᶠ m in atTop, σ ∈ cmType K (!s) →
        B σ ≤ integerWeights (th hϖ s (q.factorial * p ^ m)) σ := by
      intro σ
      filter_upwards [eventually_ge_atTop (B σ).toNat] with m hm hσ
      rw [wts_th_eq_kk]
      have hs : side σ ≠ s := by
        have h' : side σ = !s := by simpa [cmType] using hσ
        rw [h']; cases s <;> decide
      rw [kk, if_neg hs]
      have h1 : m ≤ q.factorial * p ^ m :=
        (Nat.lt_pow_self (n := m) (Fact.out : p.Prime).one_lt).le.trans
          (Nat.le_mul_of_pos_left _ (Nat.factorial_pos q))
      have h2 := Int.self_le_toNat (B σ)
      have h3 : ((B σ).toNat : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have h4 : (m : ℤ) ≤ ((q.factorial * p ^ m : ℕ) : ℤ) := by exact_mod_cast h1
      have h5 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      linarith
    filter_upwards [Filter.eventually_all.2 hev] with m hm σ hσ
    exact hm σ hσ
  · intro u hu
    have hw : ‖((u ^ q.factorial : Kˣ) : K) - 1‖ < 1 := by
      rw [Units.val_pow_eq_pow_val]; exact tw_norm_pow_factorial_sub_one hϖ hu
    have hT : Tendsto (fun m : ℕ => (u ^ q.factorial) ^ (p ^ m)) atTop (𝓝 (1 : Kˣ)) := by
      rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
      have h := tw_tendsto_pow_p_pow tw_norm_p_K hw
      simpa [Function.comp_def, Units.val_pow_eq_pow_val] using h
    refine ((tw_tendsto_algHom (kk s 1)).comp hT).congr fun m => ?_
    show (algHom (kk s 1) ((u ^ q.factorial) ^ (p ^ m)) : ℂ_[p]) = (th hϖ s (q.factorial * p ^ m) u : ℂ_[p])
    rw [th_unit hϖ s _ hu, algHom_twistWeight s (q.factorial * p ^ m), map_pow, map_pow, ← pow_mul]

end ArtinAllFieldsProofs.DistributionProduct.UnramifiedTwistFamily
