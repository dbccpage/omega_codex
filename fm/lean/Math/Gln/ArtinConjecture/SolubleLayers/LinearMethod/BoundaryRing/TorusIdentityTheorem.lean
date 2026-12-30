import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Taylor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars
open Laurent
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] {f : Chars G C → C}
  {X Y : Set (Chars G C)} {r ε M : ℝ} {χ₀ : Chars G C}

variable (G C) in
def tiny : Filter (Chars G C) := ⨅ (ε : ℝ) (_ : 0 < ε), 𝓟 (ball C .univ ε)

theorem tiny_basis : (tiny G C).HasBasis (0 < ·) (ball C .univ) :=
  hasBasis_biInf_principal' (fun _ a _ b => ⟨_, lt_min a b, ball_mono (min_le_left _ _), ball_mono (min_le_right _ _)⟩) ⟨1, one_pos⟩

theorem Approx.tendsto_tiny {V : Type} [NormedAddCommGroup V] [NormedSpace C V] {f : Chars G C → V}
    (hf : Approx (ball C .univ r) f) (h0 : 0 < r) : Tendsto f (tiny G C) (𝓝 (f 1)) :=
  hf.tendsto (χ := id) (tiny_basis.mem_of_mem h0) (one_mem_ball h0.le) fun g =>
    (tiny_basis.tendsto_iff Metric.nhds_basis_closedBall).2 fun ε hε => ⟨ε, hε, fun _ h => mem_closedBall_iff_norm.2 (h g trivial)⟩

theorem GermDense.mono (h : GermDense X) (e : X ⊆ Y) : GermDense Y := fun ε a f b c => h ε a f b fun χ k => c χ (e k)

theorem GermDense.inter_ball (h : GermDense X) (hr : 0 < r) : GermDense (X ∩ ball C .univ r) := fun ε a f b c =>
  h _ (lt_min a hr) f (b.mono (ball_mono (min_le_left _ _))) fun χ h k =>
    c χ ⟨h, ball_mono (min_le_right _ _) k⟩ (ball_mono (min_le_left ε r) k)

theorem GermDense.of_mem (h : X ∈ tiny G C) : GermDense X := fun _ a _ _ c =>
  tiny_basis.eventually_iff.1 (by filter_upwards [h, tiny_basis.mem_of_mem a] using c)

protected theorem GermDense.ball (hr : 0 < r) : GermDense (ball C (.univ : Set G) r) := .of_mem (tiny_basis.mem_of_mem hr)

variable [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
include hp

theorem exists_ball_le {χ : Chars G C} (h0 : 0 < r) (h : χ₀ ∈ ball C .univ r) (k : χ ∈ ball C .univ r) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ≤ r ∧ χ₀ ∈ ball C .univ s ∧ χ ∈ ball C .univ s := by
  obtain ⟨s, s0, s1, hs⟩ := ((Affinoid.singleton χ₀).union (.singleton χ)).subset_ball
  exact ⟨min r s, lt_min h0 s0, min_lt_of_right_lt s1, min_le_left _ _, fun g e => le_min (h g e) (hs (.inl rfl) g e),
    fun g e => le_min (k g e) (hs (.inr rfl) g e)⟩

theorem Approx.translate_ball (hf : Approx (ball C .univ r) f) (h1 : r < 1) (h : χ₀ ∈ ball C .univ r) :
    Approx (ball C .univ r) fun χ => f (χ₀ * χ) := hf.affine (affinoid_ball h1) χ₀ (.id G) fun _ k => mul_mem_ball h1 h k

variable [CompleteSpace C]

theorem exists_cpow {η : Chars G C} (h1 : r < (p : ℝ)⁻¹) (hη : η ∈ ball C .univ r) {t : C} (ht : ‖t‖ ≤ 1) :
    ∃ ψ ∈ ball C .univ r, ∀ g, padicLogarithm (ψ g : C) = t * padicLogarithm (η g : C) := by
  have key (g) : ‖t * padicLogarithm (η g : C)‖ ≤ r := one_mul r ▸
    norm_mul_le_of_le ht ((HasLog.norm_padicLog_eq₂ ((hη g trivial).trans_lt h1)).trans_le (hη g trivial))
  obtain ⟨ψ, h⟩ := exists_char_padicLog_eq_of_norm_lt p (l := fun g => t * padicLogarithm (η g : C)) (continuous_const.mul (continuous_padicLog_char p η))
    (fun _ _ => by rw [padicLog_char_apply_mul p, mul_add]) fun g => (key g).trans_lt h1
  exact ⟨ψ, fun g _ => (h g).1.trans_le (key g), fun g => (h g).2⟩

theorem padicLog_zpow_apply (η : Chars G C) (k : ℤ) (g : G) : padicLogarithm ((η ^ k) g : C) = k * padicLogarithm (η g : C) := by
  simpa using (HasLog.of_compact p η g).padicLog_zpow₂ k

variable [IsAlgClosed C]

theorem Approx.strassmann_circle (hf : Approx (ball C .univ r) f) (h1 : r < (p : ℝ)⁻¹) {η ψ : Chars G C} (hη : η ∈ ball C .univ r)
    (h : {k : ℤ | f (η ^ k) = 0}.Infinite) (hψ : ψ ∈ ball C .univ r) {t : C} (ht : ‖t‖ ≤ 1)
    (e : ∀ g, padicLogarithm (ψ g : C) = t * padicLogarithm (η g : C)) : f ψ = 0 := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  choose! κ κ1 κ2 using fun t => exists_cpow (t := t) h1 hη
  have key {ψ t} (hψ : ψ ∈ ball C .univ r) (ht : ‖t‖ ≤ 1) (e : ∀ g, padicLogarithm (ψ g : C) = t * padicLogarithm (η g : C)) : ψ = κ t :=
    ext_val fun g => HasLog.eq_of_padicLog_eq ((hψ g trivial).trans_lt h1) ((κ1 t ht g trivial).trans_lt h1) (by rw [e, κ2 t ht])
  have hB : UnifLim.Bdd (pows C) {x | ‖x‖ ≤ 1} := bdd_pows fun _ h => h
  rw [key hψ ht e]
  refine strassmann_disc (hf.unif.comp hB κ κ1 ?_) ((h.image (Int.cast_injective (α := C)).injOn).mono ?_) ht
  · rintro _ ⟨g, rfl⟩
    refine (UnifLim.tsum (fun n : ℕ => (unif_id.pow hB n).mul hB (.const (padicLogarithm (η g : C) ^ n / n.factorial))) fun ε hε =>
      (small (HasLog.hasSum_exp_padicLog ((hη g trivial).trans_lt h1)) hε).mono fun n h x hx => one_mul ε ▸
        norm_mul_le_of_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) h).congr fun t ht => ?_
    simpa only [κ2 t ht, mul_pow, mul_div_assoc] using (HasLog.hasSum_exp_padicLog ((κ1 t ht g trivial).trans_lt h1)).tsum_eq
  · rintro _ ⟨k, hk, rfl⟩
    have := IsUltrametricDist.norm_intCast_le_one C k
    exact ⟨this, by rwa [← key (zpow_mem_ball (h1.trans (Pow.inv_p_lt p)) hη k) this (padicLog_zpow_apply η k)]⟩

protected theorem GermDense.positive [Finite ι] {c : ι → G →₀ C} (h : LinearIndependent C fun i => logForm (c i)) (K : ℕ) :
    GermDense (positive c K) := fun ε hε f hf k => by
  classical
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨r, r0, hr⟩ := exists_between (lt_min hε (Pow.inv_p_pos p))
  obtain ⟨rε, rp⟩ := lt_min_iff.1 hr
  have r1 := rp.trans (Pow.inv_p_lt p)
  have dual (i) : ∃ q : ℕ, 0 < q ∧ ∃ η ∈ ball C .univ r, ∀ j, logForm (c j) η = q * (Pi.single i 1 : ι → C) j := by
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((Pow.norm_p p C).trans_lt (Pow.inv_p_lt p))).zero_smul_const
      (Pi.single i 1 : ι → C)).eventually (eventually_logForm_eq p h r0)).exists
    exact ⟨p ^ n, pow_pos hp.out.pos _, by simpa using hn⟩
  choose q q0 η η1 η2 using dual
  have key (s : Finset ι) : ∀ χ ∈ ball C .univ r, (∀ i ∈ s, ‖logForm (c i) χ / q i‖ ≤ 1) →
      (∀ i ∉ s, ∃ k : ℕ, K ≤ k ∧ logForm (c i) χ = k) → f χ = 0 := by
    induction s using Finset.induction with
    | empty => exact fun χ a _ b => k χ (fun i => b i (by simp)) (ball_mono rε.le a)
    | insert i s hi ih =>
      intro χ hχ a b
      obtain ⟨ψ, hψ, e⟩ := exists_cpow rp (η1 i) (a i (by simp))
      have hm := mul_mem_ball r1 hχ (inv_mem_ball r1 hψ)
      rw [← inv_mul_cancel_right χ ψ]
      refine ((hf.mono (ball_mono rε.le)).translate_ball r1 hm).strassmann_circle rp (η1 i)
        (((Set.Ici_infinite K).image (Nat.cast_injective (R := ℤ)).injOn).mono ?_) hψ (a i (by simp)) e
      rintro _ ⟨n, hn, rfl⟩
      have w (j) : logForm (c j) (χ * ψ⁻¹ * η i ^ (n : ℤ)) = if j = i then ((n * q i : ℕ) : C) else logForm (c j) χ := by
        have : logForm (c j) ψ = logForm (c i) χ / q i * logForm (c j) (η i) := by
          simp only [logForm.eq_1 (c j), e, Finsupp.mul_sum, mul_left_comm]
        rw [logForm_mul p, logForm_mul p, logForm_inv p, logForm_zpow p, this, η2]
        split_ifs with h <;> simp [h, (q0 i).ne']
      refine ih _ (mul_mem_ball r1 hm (zpow_mem_ball r1 (η1 i) _)) (fun j hj => ?_) fun j hj => ?_ <;> rw [w]
      · rw [if_neg (ne_of_mem_of_not_mem hj hi)]; exact a j (by simp [hj])
      · split_ifs with h
        exacts [⟨_, le_mul_of_le_of_one_le hn (q0 i), rfl⟩, b j (by simp [h, hj])]
  have := Fintype.ofFinite ι
  refine tiny_basis.eventually_iff.1 ?_
  filter_upwards [tiny_basis.mem_of_mem r0, eventually_all.2 fun i =>
    (((hol_logForm p (c i) _ (affinoid_ball r1)).tendsto_tiny r0).div_const (q i : C)).norm.eventually_le_const (u := 1) (by simp)]
    with χ a b using key .univ χ a (fun i _ => b i) (by simp)

theorem Hol.strassmann_circle (hf : Hol f) (χ : Chars G C) {η : Chars G C} (hη : η ∈ ball C .univ ((p : ℝ)⁻¹ ^ 2))
    (h : {k : ℤ | f (χ * η ^ k) = 0}.Infinite) (k : ℤ) : f (χ * η ^ k) = 0 :=
  have rp := pow_lt_self_of_lt_one₀ (Pow.inv_p_pos p) (Pow.inv_p_lt p) one_lt_two
  have r1 := rp.trans (Pow.inv_p_lt p)
  (hf.translate χ _ (affinoid_ball r1)).strassmann_circle rp hη h (zpow_mem_ball r1 hη k) (IsUltrametricDist.norm_intCast_le_one C k)
    (padicLog_zpow_apply η k)

variable [IsMulTorsionFree G]

theorem Approx.eq_zero (hf : Approx (ball C .univ r) f) (h0 : 0 < r) (hX : GermDense X) (hχ : χ₀ ∈ ball C .univ r)
    (h : ∀ η ∈ X, η ∈ ball C .univ r → f (χ₀ * η) = 0) : ∀ χ ∈ ball C .univ r, f χ = 0 := fun χ k => by
  obtain ⟨s, s0, s1, sr, hχ, k⟩ := exists_ball_le h0 hχ k
  obtain ⟨n, g, hg⟩ := exists_torusBasis (p := p) G
  have hf := (hf.mono (ball_mono sr)).translate_ball s1 hχ
  obtain ⟨δ, δ0, hδ⟩ := hX s s0 _ hf fun η a b => h η a (ball_mono sr b)
  obtain ⟨a, -, ha⟩ := (hg.approx_iff s0 s1).1 hf
  obtain rfl : a = 0 := hg.unique s0 δ0 ha fun χ h => by simp [hδ χ h]
  simpa using (ha _ (mul_mem_ball s1 (inv_mem_ball s1 hχ) k)).tsum_eq.symm

theorem Hol.eq_zero (hf : Hol f) (hX : GermDense X) (χ₀ : Chars G C) (h : ∀ η ∈ X, f (χ₀ * η) = 0) (χ) : f χ = 0 := by
  obtain ⟨s, s0, s1, hs⟩ := ((Affinoid.singleton χ₀).union (.singleton χ)).subset_ball
  exact (hf _ (affinoid_ball s1)).eq_zero s0 hX (hs (.inl rfl)) (fun η k _ => h η k) χ (hs (.inr rfl))

theorem Approx.eq_zero_of_mul {g : Chars G C → C} (hf : Approx (ball C .univ r) f) (hg : Approx (ball C .univ r) g)
    (h0 : 0 < r) (hχ : χ₀ ∈ ball C .univ r) (ne : g χ₀ ≠ 0) (h : ∀ χ ∈ ball C .univ r, g χ ≠ 0 → f χ = 0) :
    ∀ χ ∈ ball C .univ r, f χ = 0 := fun χ k => by
  obtain ⟨s, s0, s1, sr, hχ, k⟩ := exists_ball_le h0 hχ k
  exact (hf.mono (ball_mono sr)).eq_zero s0
    (.of_mem ((((hg.mono (ball_mono sr)).translate_ball s1 hχ).tendsto_tiny s0).eventually_ne (b₂ := 0) (by simpa))) hχ
    (fun η a b => h _ (ball_mono sr (mul_mem_ball s1 hχ b)) a) χ k

theorem Hol.eq_zero_of_mul {g : Chars G C → C} (hf : Hol f) (hg : Hol g) (ne : g χ₀ ≠ 0)
    (h : ∀ χ, g χ ≠ 0 → f χ = 0) (χ) : f χ = 0 := by
  obtain ⟨s, s0, s1, hs⟩ := ((Affinoid.singleton χ₀).union (.singleton χ)).subset_ball
  exact (hf _ (affinoid_ball s1)).eq_zero_of_mul (hg _ (affinoid_ball s1)) s0 (hs (.inl rfl)) ne (fun η _ => h η) χ (hs (.inr rfl))

variable (G C) in
theorem isDomain_holAlg : IsDomain (holAlg G C C) := by
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {a b} h => or_iff_not_imp_left.2 fun k => ?_⟩
  obtain ⟨χ, ne⟩ := Function.ne_iff.1 (Subtype.val_injective.ne k)
  exact Subtype.ext (funext (Hol.eq_zero_of_mul b.2 a.2 ne fun χ => (mul_eq_zero.1 congr(($h).1 χ)).resolve_left))

theorem Hol.exists_forall_ne [Countable ι] {f : ι → Chars G C → C} (hf : ∀ i, Hol (f i)) (h : ∀ i, ∃ χ, f i χ ≠ 0)
    (χ₀ : Chars G C) (hε : 0 < ε) : ∃ η ∈ ball C .univ ε, ∀ i, f i (χ₀ * η) ≠ 0 := by
  obtain ⟨n, g, hg⟩ := exists_torusBasis (p := p) G
  have := (IsUltrametricDist.isClosed_ball (0 : C) 1).completeSpace_coe
  choose φ φ1 φ2 using fun x : Fin n → Metric.ball (0 : C) 1 => hg.existsUnique (fun i => (x i).1) fun i => mem_ball_zero_iff.1 (x i).2
  have surj (χ) : ∃ x, φ x = χ := ⟨fun i => ⟨_, mem_ball_zero_iff.2 (norm_sub_one_lt χ (g i))⟩, (φ2 _ χ fun _ => rfl).symm⟩
  have key (x y) {δ : ℝ} (h0 : 0 < δ) : (φ x)⁻¹ * φ y ∈ ball C .univ δ ↔ dist y x ≤ δ := by
    rw [hg.mem_ball h0.le, dist_pi_le_iff h0.le]
    simp [Subtype.dist_eq, dist_eq_norm, ← φ1 x, ← φ1 y, inv_mul_eq_div, div_sub_one, norm_eq_one]
  have : Dense (⋂ i, {x | f i (φ x) ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun i => Metric.isOpen_iff.2 fun x hx => ?_) fun i x =>
      (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun δ h0 => ?_
    · obtain ⟨δ, h0, h⟩ := tiny_basis.eventually_iff.1 ((((hf i).translate (φ x) _ (affinoid_ball one_half_lt_one)).tendsto_tiny
        one_half_pos).eventually_ne (b₂ := 0) (by simpa using hx))
      exact ⟨δ, h0, fun y hy => by simpa using h ((key x y h0).2 (le_of_lt hy))⟩
    · obtain ⟨χ, h⟩ := h i
      contrapose! h
      refine (hf i).eq_zero (.ball h0) (φ x) (fun η hη => ?_) χ
      obtain ⟨y, hy⟩ := surj (φ x * η)
      exact hy ▸ not_not.1 fun k => h y k ((key x y h0).1 (by simpa [hy]))
  obtain ⟨x, rfl⟩ := surj χ₀
  obtain ⟨y, hy, h⟩ := (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).1 (this x) ε hε
  exact ⟨_, (key x y hε).2 h, by simpa using hy⟩

theorem Hol.exists_div [Fintype ι] {g : ι → G} (hf : Hol f) (hg : IsFreeFamily p g) (χ₀ : Chars G C)
    (h : ∀ χ : Chars G C, (∀ i, χ (g i) = χ₀ (g i)) → f χ = 0) :
    ∃ q : ι → Chars G C → C, (∀ i, Hol (q i)) ∧ ∀ χ, f χ = ∑ i, ((χ (g i) : C) - χ₀ (g i)) * q i χ := by
  classical
  obtain ⟨n, b, hb⟩ := exists_torusBasis_sum hg
  obtain ⟨a, ha⟩ := hb.hol_iff.1 (hf.translate χ₀)
  choose ρ hρ _ using fun χ : Chars G C => hb.existsUnique (Sum.elim 0 fun j => (χ (b j) : C) - 1) (by simp [norm_sub_one_lt χ])
  have one (m) : ∃ q : ι → Chars G C → C, (∀ i, Hol (q i)) ∧ (∀ i (r : ℝ), 0 ≤ r → ∀ χ ∈ ball C .univ r, ‖q i χ‖ * r ≤ r ^ ∑ j, m j) ∧
      ∀ χ, mon (Sum.elim g b) m χ - mon (Sum.elim g b) m (ρ χ) = ∑ i, ((χ (g i) : C) - 1) * q i χ := by
    by_cases! k : ∀ i, m (.inl i) = 0
    · exact ⟨fun _ _ => 0, fun _ => .const 0, fun _ r h _ _ => by simp [h], fun χ => by simp only [mon, hρ]; simp [k]⟩
    obtain ⟨i, hi⟩ := k
    obtain ⟨m, rfl⟩ : ∃ l : ι ⊕ Fin n → ℕ, m = l + Pi.single (Sum.inl i) 1 := ⟨m - Pi.single (Sum.inl i) 1, funext fun j => by
      by_cases e : j = .inl i <;> simp [e]; omega⟩
    have e (χ : Chars G C) (j) : mon (Sum.elim g b) (Pi.single j 1) χ = χ (Sum.elim g b j) - 1 := by simp [mon, Pi.single_apply]
    refine ⟨fun j χ => if j = i then mon (Sum.elim g b) m χ else 0, fun j => ?_, fun j r h χ k => ?_, fun χ => ?_⟩ <;> dsimp only
    · split_ifs; exacts [hol_mon _ _, .const 0]
    · split_ifs
      · simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', pow_succ]
        gcongr; exact norm_mon_le _ m k
      · simp [h]
    · simp only [mon_add, e, hρ]; simp [mul_comm]
  choose q q1 q2 q3 using one
  have key (i U) (hU : Affinoid U) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in cofinite, ∀ χ ∈ U, ‖a m * q m i χ‖ ≤ ε := by
    obtain ⟨r, r0, r1, hr⟩ := hU.subset_ball
    obtain ⟨x, -, x1, x2⟩ := exists_norm_btwn p C one_pos r1
    obtain ⟨ψ, -, k⟩ := hb.exists_diag x2 le_rfl
    refine (small (ha ψ) (mul_pos hε (r0.trans x1))).mono fun m h χ hχ => le_of_mul_le_mul_right (le_trans ?_ h) (r0.trans x1)
    rw [k, norm_mul, norm_mul, norm_pow, mul_assoc]
    gcongr
    exact q2 m i _ (norm_nonneg x) χ (ball_mono x1.le (hr hχ))
  refine ⟨_, fun i => (Hol.const (χ₀ (g i) : C)⁻¹).mul ((Hol.tsum (fun m => (Hol.const (a m)).mul (q1 m i)) (key i)).translate χ₀⁻¹),
    (mul_left_surjective χ₀).forall.2 fun χ => ?_⟩
  have := ((ha χ).sub (ha (ρ χ))).unique ((hasSum_sum (s := .univ) fun i _ => (summable fun ε hε =>
    (key i _ (.singleton χ) ε hε).mono fun _ h => h χ rfl).hasSum.mul_left ((χ (g i) : C) - 1)).congr_fun fun m => by
      simp only [← mul_sub, q3, Finset.mul_sum, mul_left_comm])
  rw [h (χ₀ * ρ χ) fun i => by simpa [sub_eq_zero] using hρ χ (.inl i), sub_zero] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [inv_mul_cancel_left, mul_apply, Units.val_mul]
  field_simp

end ArtinSoluble.L.Chars
