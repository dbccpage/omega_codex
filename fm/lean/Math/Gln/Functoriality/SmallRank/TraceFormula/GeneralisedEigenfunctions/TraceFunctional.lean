import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace G
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι : Type}

def τ (Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K)
    (g : (Fin m → ℂ) → ℝ) : ℝ := ∑' i, R Ψ g (J (b i))

def Gd (Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K) (k : ι) (c : ℝ)
    (g : (Fin m → ℂ) → ℝ) (z : Fin m → ℂ) (r : ℝ) : Prop :=
  Continuous g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ 1) ∧ tsupport g ⊆ Metric.closedBall z r ∧
    0 < R Ψ g (J (b k)) ∧ c * τ Ψ J b g ≤ R Ψ g (J (b k))

theorem R_le (hF : IsJointFunctionalCalculus N Ψ) {g : (Fin m → ℂ) → ℝ} (hg : Continuous g) (h1 : ∀ y, g y ≤ 1) (y : H) :
    R Ψ g y ≤ ‖y‖ ^ 2 := by
  have := R_mono hF hg continuous_const h1 y
  rwa [R_const hF, one_mul] at this

theorem summable_trace_functional (hF : IsJointFunctionalCalculus N Ψ) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K) (hb : Summable fun i => ‖J (b i)‖ ^ 2)
    {g : (Fin m → ℂ) → ℝ} (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1) :
    Summable fun i => R Ψ g (J (b i)) :=
  Summable.of_nonneg_of_le (fun i => R_nonneg hF hg h0 _) (fun i => R_le hF hg h1 _) hb

theorem refine (hF : IsJointFunctionalCalculus N Ψ) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K)
    (hb : Summable fun i => ‖J (b i)‖ ^ 2) (k : ι) {c : ℝ} (hc : 0 < c)
    {g : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hG : Gd Ψ J b k c g z r) :
    ∃ g' z', Gd Ψ J b k c g' z' (r / 2) ∧ tsupport g' ⊆ tsupport g := by
  obtain ⟨hgc, hg0, hg1, hgs, hpos, hrat⟩ := hG
  have hs : IsCompact (tsupport g) :=
    (isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport g) hgs
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact hs (half_pos hr)
  haveI : Fintype t := htf.fintype
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_tsupport g)
    (fun q : t => Metric.ball q.1 (r / 2)) (fun _ => Metric.isOpen_ball)
    (by intro y hy; have := hcov hy; simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨q, hq, hy⟩ := this; exact ⟨⟨q, hq⟩, hy⟩)
  set gl : t → (Fin m → ℂ) → ℝ := fun l => g * (p l : (Fin m → ℂ) → ℝ) with hgl
  have hglc : ∀ l, Continuous (gl l) := fun l => hgc.mul (p l).continuous
  have hgl0 : ∀ l y, 0 ≤ gl l y := fun l y => mul_nonneg (hg0 y) (p.nonneg l y)
  have hgl1 : ∀ l y, gl l y ≤ 1 := fun l y => mul_le_one₀ (hg1 y) (p.nonneg l y) (p.le_one l y)
  have hsum : g = ∑ l, gl l := by
    funext y
    simp only [hgl, Finset.sum_apply, Pi.mul_apply, ← Finset.mul_sum]
    by_cases hy : y ∈ tsupport g
    · have := p.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at this
      rw [this, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hRk : R Ψ g (J (b k)) = ∑ l, R Ψ (gl l) (J (b k)) := by
    conv_lhs => rw [hsum]
    exact R_sum hF _ _ hglc _
  have hτ : τ Ψ J b g = ∑ l, τ Ψ J b (gl l) := by
    unfold τ
    conv_lhs => rw [hsum]
    simp_rw [R_sum hF _ _ hglc]
    exact Summable.tsum_finsetSum fun l _ => summable_trace_functional hF J b hb (hglc l) (hgl0 l) (hgl1 l)
  have hτ0 : ∀ l, 0 ≤ τ Ψ J b (gl l) := fun l => tsum_nonneg fun i => R_nonneg hF (hglc l) (hgl0 l) _
  have key : ∃ l, 0 < R Ψ (gl l) (J (b k)) ∧ c * τ Ψ J b (gl l) ≤ R Ψ (gl l) (J (b k)) := by
    by_contra hno
    push_neg at hno
    have hle : ∀ l ∈ Finset.univ, R Ψ (gl l) (J (b k)) ≤ c * τ Ψ J b (gl l) := by
      intro l _
      by_cases h : 0 < R Ψ (gl l) (J (b k))
      · exact (hno l h).le
      · exact (not_lt.mp h).trans (mul_nonneg hc.le (hτ0 l))
    obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, 0 < R Ψ (gl l) (J (b k)) := by
      by_contra h2
      push_neg at h2
      have := Finset.sum_nonpos h2
      linarith
    have hlt := Finset.sum_lt_sum hle ⟨l, Finset.mem_univ _, hno l hl⟩
    rw [← hRk, ← Finset.mul_sum, ← hτ] at hlt
    linarith
  obtain ⟨l, hl1, hl2⟩ := key
  refine ⟨gl l, l.1, ⟨hglc l, hgl0 l, hgl1 l, ?_, hl1, hl2⟩, tsupport_mul_subset_left⟩
  exact tsupport_mul_subset_right.trans ((hp l).trans Metric.ball_subset_closedBall)

end G
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace G
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι : Type}

theorem meets (hF : IsJointFunctionalCalculus N Ψ) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K) {k : ι} {c : ℝ}
    {g : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} {r : ℝ} (hG : Gd Ψ J b k c g z r) :
    (tsupport g ∩ JointApproxPointSpectrum₂ N).Nonempty := by
  obtain ⟨hgc, hg0, -, -, hpos, -⟩ := hG
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : Ψ (L fun y => Real.sqrt (g y)) = 0 := by
    refine psi_eq_zero hF (cL hgc.sqrt) (fun y hy => ?_)
    have : y ∉ tsupport g := fun h => (Set.eq_empty_iff_forall_notMem.mp hne) y ⟨h, hy⟩
    simp [L, image_eq_zero_of_notMem_tsupport this]
  rw [R_eq hF hgc hg0, h0] at hpos
  simp at hpos

theorem nest (hF : IsJointFunctionalCalculus N Ψ) (hJS : IsClosed (JointApproxPointSpectrum₂ N)) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K)
    (hb : Summable fun i => ‖J (b i)‖ ^ 2) (k : ι) {c : ℝ} (hc : 0 < c)
    {g₀ : (Fin m → ℂ) → ℝ} {z₀ : Fin m → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hG : Gd Ψ J b k c g₀ z₀ r₀) :
    ∃ x' ∈ JointApproxPointSpectrum₂ N, x' ∈ tsupport g₀ ∧ ∃ g : ℕ → (Fin m → ℂ) → ℝ, ∀ n,
      (∃ z, Gd Ψ J b k c (g n) z (r₀ * (1 / 2) ^ n)) ∧
        ∀ y ∈ tsupport (g n), dist y x' ≤ 2 * r₀ * (1 / 2) ^ n := by
  have hstep : ∀ (n : ℕ) (s : ((Fin m → ℂ) → ℝ) × (Fin m → ℂ)), ∃ s' : ((Fin m → ℂ) → ℝ) × (Fin m → ℂ),
      Gd Ψ J b k c s.1 s.2 (r₀ * (1 / 2) ^ n) →
        Gd Ψ J b k c s'.1 s'.2 (r₀ * (1 / 2) ^ (n + 1)) ∧ tsupport s'.1 ⊆ tsupport s.1 := by
    intro n s
    by_cases h : Gd Ψ J b k c s.1 s.2 (r₀ * (1 / 2) ^ n)
    · obtain ⟨g', z', h1, h2⟩ := refine hF J b hb k hc (by positivity) h
      refine ⟨(g', z'), fun _ => ⟨?_, h2⟩⟩
      rw [pow_succ, ← mul_assoc, mul_one_div]; exact h1
    · exact ⟨s, fun h' => absurd h' h⟩
  choose F hF' using hstep
  let seq : ℕ → ((Fin m → ℂ) → ℝ) × (Fin m → ℂ) := fun n => Nat.recOn n (g₀, z₀) fun n s => F n s
  have hseq : ∀ n, Gd Ψ J b k c (seq n).1 (seq n).2 (r₀ * (1 / 2) ^ n) := by
    intro n; induction n with
    | zero => simpa [seq] using hG
    | succ n ih => exact (hF' n (seq n) ih).1
  have hsub : ∀ n, tsupport (seq (n + 1)).1 ⊆ tsupport (seq n).1 := fun n => (hF' n (seq n) (hseq n)).2
  set T : ℕ → Set (Fin m → ℂ) := fun n => tsupport (seq n).1 ∩ JointApproxPointSpectrum₂ N with hT
  have hne : (⋂ n, T n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun n => Set.inter_subset_inter_left _ (hsub n)) (fun n => meets hF J b (hseq n)) ?_
      (fun n => (isClosed_tsupport _).inter hJS)
    exact (isCompact_closedBall _ _).of_isClosed_subset ((isClosed_tsupport _).inter hJS)
      (Set.inter_subset_left.trans (hseq 0).2.2.2.1)
  obtain ⟨x', hx'⟩ := hne
  rw [Set.mem_iInter] at hx'
  refine ⟨x', (hx' 0).2, (hx' 0).1, fun n => (seq n).1, fun n => ⟨⟨_, hseq n⟩, fun y hy => ?_⟩⟩
  have h1 := (hseq n).2.2.2.1 hy
  have h2 := (hseq n).2.2.2.1 (hx' n).1
  rw [Metric.mem_closedBall] at h1 h2
  calc dist y x' ≤ dist y (seq n).2 + dist x' (seq n).2 := dist_triangle_right _ _ _
    _ ≤ 2 * r₀ * (1 / 2) ^ n := by linarith

end G
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace G
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
  {N : Fin m → H →L[ℂ] H} {Ψ : ((Fin m → ℂ) → ℂ) → H →L[ℂ] H}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type}

theorem psi_w (hF : IsJointFunctionalCalculus N Ψ) {s : (Fin m → ℂ) → ℝ} (hs : Continuous s) (i : Fin m) (w : ℂ) (y : H) :
    Ψ (fun z => L s z * (star (z i) - w)) y = Ψ (L s) (star (N i) y) - w • Ψ (L s) y := by
  have hc : Continuous (star fun z : Fin m → ℂ => z i) := (continuous_apply i).star
  rw [show (fun z => L s z * (star (z i) - w)) = L s * star (fun z : Fin m → ℂ => z i) + (-w) • L s by
      funext z; simp [sub_eq_add_neg]; ring,
    hF.add _ _ ((cL hs).mul hc) ((cL hs).const_smul _), hF.mul _ _ (cL hs) hc,
    hF.star _ (continuous_apply i), hF.coord, hF.smul _ _ (cL hs)]
  simp [sub_eq_add_neg]

theorem limit [TopologicalSpace.SeparableSpace K] (hF : IsJointFunctionalCalculus N Ψ) (J : K →L[ℂ] H) (b : HilbertBasis ι ℂ K)
    (hb : Summable fun i => ‖J (b i)‖ ^ 2) (k : ι) {c : ℝ} (hc : 0 < c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (x' : Fin m → ℂ) (g : ℕ → (Fin m → ℂ) → ℝ)
    (hg : ∀ n, (∃ z, Gd Ψ J b k c (g n) z (r₀ * (1 / 2) ^ n)) ∧
        ∀ y ∈ tsupport (g n), dist y x' ≤ 2 * r₀ * (1 / 2) ^ n)
    (M : Fin m → K →L[ℂ] K) (hM : ∀ i, (star (N i)).comp J = J.comp (M i)) :
    ∃ f : K →L[ℂ] ℂ, f (b k) = 1 ∧ (∀ a, J a = 0 → f a = 0) ∧ ∀ i a, f (M i a) = star (x' i) * f a := by
  have hgd : ∀ n, Gd Ψ J b k c (g n) (hg n).1.choose (r₀ * (1 / 2) ^ n) := fun n => (hg n).1.choose_spec
  set Q : ℕ → H →L[ℂ] H := fun n => Ψ (L fun y => Real.sqrt (g n y)) with hQ
  set v : ℕ → H := fun n => Q n (J (b k)) with hv
  set q : ℕ → ℝ := fun n => R Ψ (g n) (J (b k)) with hq
  have hqv : ∀ n, q n = ‖v n‖ ^ 2 := fun n => R_eq hF (hgd n).1 (hgd n).2.1 _
  have hqpos : ∀ n, 0 < q n := fun n => (hgd n).2.2.2.2.1
  have hbound : ∀ n a, ‖Q n (J a)‖ ≤ ‖a‖ * Real.sqrt (q n / c) := by
    intro n a
    have hT : ∀ i, ‖(Q n).comp J (b i)‖ ^ 2 = R Ψ (g n) (J (b i)) := fun i =>
      (R_eq hF (hgd n).1 (hgd n).2.1 _).symm
    have hsum : Summable fun i => ‖(Q n).comp J (b i)‖ ^ 2 := by
      simp_rw [hT]; exact summable_trace_functional hF J b hb (hgd n).1 (hgd n).2.1 (hgd n).2.2.1
    have h1 := hs_bound b ((Q n).comp J) hsum a
    simp_rw [hT] at h1
    have h2 : τ Ψ J b (g n) ≤ q n / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact (hgd n).2.2.2.2.2
    calc ‖Q n (J a)‖ ≤ Real.sqrt (τ Ψ J b (g n)) * ‖a‖ := h1
      _ ≤ Real.sqrt (q n / c) * ‖a‖ := by gcongr
      _ = _ := mul_comm _ _
  have aux : ∀ n (y : H) (B : ℝ), ‖y‖ ≤ B * Real.sqrt (q n / c) →
      ‖(q n : ℂ)⁻¹ * ⟪v n, y⟫_ℂ‖ ≤ B / Real.sqrt c := by
    intro n y B hy
    have hvn : ‖v n‖ = Real.sqrt (q n) := by rw [hqv n, Real.sqrt_sq (norm_nonneg _)]
    have hsq : Real.sqrt (q n / c) = Real.sqrt (q n) / Real.sqrt c := Real.sqrt_div (hqpos n).le c
    have hqq : Real.sqrt (q n) * Real.sqrt (q n) = q n := Real.mul_self_sqrt (hqpos n).le
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hqpos n).le]
    calc (q n)⁻¹ * ‖⟪v n, y⟫_ℂ‖ ≤ (q n)⁻¹ * (‖v n‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (inv_nonneg.mpr (hqpos n).le)
      _ ≤ (q n)⁻¹ * (Real.sqrt (q n) * (B * (Real.sqrt (q n) / Real.sqrt c))) := by
          rw [hvn, ← hsq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
            (inv_nonneg.mpr (hqpos n).le)
      _ = (Real.sqrt (q n) * Real.sqrt (q n)) * (q n)⁻¹ * (B / Real.sqrt c) := by ring
      _ = B / Real.sqrt c := by rw [hqq, mul_inv_cancel₀ (hqpos n).ne', one_mul]
  let f : ℕ → K →L[ℂ] ℂ := fun n => ((q n : ℂ)⁻¹) • (innerSL ℂ (v n)).comp ((Q n).comp J)
  have hfa : ∀ n a, f n a = (q n : ℂ)⁻¹ * ⟪v n, Q n (J a)⟫_ℂ := fun n a => rfl
  have hfn : ∀ n, ‖f n‖ ≤ 1 / Real.sqrt c := fun n =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => by
      rw [hfa]; have := aux n _ _ (hbound n a); rw [div_mul_eq_mul_div, one_mul]; exact this
  let W : ℕ → WeakDual ℂ K := fun n => StrongDual.toWeakDual (f n)
  have hWs : ∀ n, W n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ K) (1 / Real.sqrt c) := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, W,
      StrongDual.toStrongDual_toWeakDual]
    exact hfn n
  obtain ⟨F, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall (𝕜 := ℂ) (E := K) 0 (1 / Real.sqrt c) hWs
  have hev : ∀ a, Tendsto (fun n => f (φ n) a) atTop (𝓝 (F a)) := fun a =>
    ((WeakDual.eval_continuous a).tendsto F).comp hlim
  refine ⟨WeakDual.toStrongDual F, ?_, ?_, ?_⟩
  · have h1 : ∀ n, f n (b k) = 1 := by
      intro n
      have hne : (‖v n‖ : ℂ) ^ 2 ≠ 0 := by
        have := hqpos n; rw [hqv n] at this; exact_mod_cast this.ne'
      rw [hfa]; show (q n : ℂ)⁻¹ * ⟪v n, v n⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, hqv n]; push_cast
      exact inv_mul_cancel₀ hne
    exact tendsto_nhds_unique ((hev (b k)).congr fun n => h1 (φ n)) tendsto_const_nhds
  · intro a ha
    have h1 : ∀ n, f n a = 0 := fun n => by rw [hfa, ha]; simp
    exact tendsto_nhds_unique ((hev a).congr fun n => h1 (φ n)) tendsto_const_nhds
  · intro i a
    have hd : ∀ n, ‖f n (M i a) - star (x' i) * f n a‖ ≤ (2 * r₀ * (1 / 2) ^ n * ‖a‖) / Real.sqrt c := by
      intro n
      have hJ : J (M i a) = star (N i) (J a) := (congrArg (fun T => T a) (hM i)).symm
      have e1 : f n (M i a) - star (x' i) * f n a = (q n : ℂ)⁻¹ *
          ⟪v n, Ψ (fun z => L (fun y => Real.sqrt (g n y)) z * (star (z i) - star (x' i))) (J a)⟫_ℂ := by
        rw [psi_w hF (hgd n).1.sqrt, hfa, hfa, hJ, inner_sub_right, inner_smul_right]; ring
      rw [e1]
      refine aux n _ _ ?_
      have hδ : 0 ≤ 2 * r₀ * (1 / 2) ^ n := by positivity
      refine (norm_le hF (show Continuous (fun z => L (fun y => Real.sqrt (g n y)) z * (star (z i) - star (x' i)))
        from (cL (hgd n).1.sqrt).mul ((continuous_apply i).star.sub continuous_const)) (cL (hgd n).1.sqrt) hδ (fun z => ?_) (J a)).trans ?_
      · by_cases hz : z ∈ tsupport (g n)
        · rw [norm_mul, mul_comm, ← star_sub, norm_star]
          gcongr
          rw [← dist_eq_norm]
          exact (dist_le_pi_dist z x' i).trans ((hg n).2 z hz)
        · simp [L, image_eq_zero_of_notMem_tsupport hz]
      · calc 2 * r₀ * (1 / 2) ^ n * ‖Q n (J a)‖ ≤ 2 * r₀ * (1 / 2) ^ n * (‖a‖ * Real.sqrt (q n / c)) := by
              gcongr; exact hbound n a
          _ = _ := by ring
    have h0 : Tendsto (fun n => (2 * r₀ * (1 / 2) ^ n * ‖a‖) / Real.sqrt c) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
        (2 * r₀)).mul_const ‖a‖ |>.div_const (Real.sqrt c)
      simpa using this
    have hz := squeeze_zero_norm (fun n => hd (φ n)) (h0.comp hφ.tendsto_atTop)
    have hl := (hev (M i a)).sub ((hev a).const_mul (star (x' i)))
    exact sub_eq_zero.mp (tendsto_nhds_unique hl hz)

end G
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula
namespace S

theorem genEig_of (hj : JointFunctionalCalculusExists) : GenEig := by
  intro H K _ _ _ _ _ _ _ m N J M hCN hHS hdense hM x hx ε hε
  obtain ⟨hcomp, -, -, Ψ, hF⟩ := hj H m N hCN
  obtain ⟨ι, b, hb⟩ := hHS
  have hr₀ : 0 < ε / 2 := by positivity
  set σ := G.bump x (ε / 2) with hσ
  have hσc : Continuous σ := G.bump_cont x _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => le_max_left _ _
  have hσ1 : ∀ z, σ z ≤ 1 := fun z => by
    show max 0 (1 - (∑ i, ‖z i - x i‖ ^ 2) / (ε / 2) ^ 2) ≤ 1
    have : 0 ≤ (∑ i, ‖z i - x i‖ ^ 2) / (ε / 2) ^ 2 := by positivity
    exact max_le zero_le_one (by linarith)
  set g₀ : (Fin m → ℂ) → ℝ := σ * σ with hg₀
  have hg0c : Continuous g₀ := hσc.mul hσc
  have hg00 : ∀ z, 0 ≤ g₀ z := fun z => mul_nonneg (hσ0 z) (hσ0 z)
  have hg01 : ∀ z, g₀ z ≤ 1 := fun z => mul_le_one₀ (hσ1 z) (hσ0 z) (hσ1 z)
  have hne := G.bump_ne hF hx hr₀
  have hk : ∃ k, Ψ (G.L σ) (J (b k)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply hne
    have h1 : (Ψ (G.L σ)).comp J = 0 :=
      ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
        (fun y hy => by obtain ⟨k, rfl⟩ := hy; simp [hno k])
    exact ContinuousLinearMap.ext_on (Dense.mono Submodule.subset_span hdense)
      (fun y hy => by obtain ⟨a, rfl⟩ := hy; simpa using congrArg (fun T => T a) h1)
  obtain ⟨k, hk⟩ := hk
  have hLs : (G.L fun y => Real.sqrt (g₀ y)) = G.L σ := by
    funext z; simp [G.L, hg₀, Real.sqrt_mul_self (hσ0 z)]
  have hRk : 0 < G.R Ψ g₀ (J (b k)) := by
    rw [G.R_eq hF hg0c hg00, hLs]; exact pow_pos (norm_pos_iff.mpr hk) 2
  have hτ : G.R Ψ g₀ (J (b k)) ≤ G.τ Ψ J b g₀ :=
    (G.summable_trace_functional hF J b hb hg0c hg00 hg01).le_tsum k (fun j _ => G.R_nonneg hF hg0c hg00 _)
  have hτp : 0 < G.τ Ψ J b g₀ := hRk.trans_le hτ
  have hc : 0 < G.R Ψ g₀ (J (b k)) / G.τ Ψ J b g₀ := div_pos hRk hτp
  have hG : G.Gd Ψ J b k (G.R Ψ g₀ (J (b k)) / G.τ Ψ J b g₀) g₀ x (ε / 2) :=
    ⟨hg0c, hg00, hg01, tsupport_mul_subset_left.trans (G.bump_tsupport x hr₀), hRk,
      (div_mul_cancel₀ _ hτp.ne').le⟩
  obtain ⟨x', hx'JS, hx'0, g, hg⟩ := G.nest hF hcomp.isClosed J b hb k hc hr₀ hG
  obtain ⟨f, hf1, hfker, hfe⟩ := G.limit hF J b hb k hc hr₀ x' g hg M hM
  refine ⟨x', hx'JS, ?_, f, fun h => by simp [h] at hf1, hfker, hfe⟩
  have := hG.2.2.2.1 hx'0
  rw [Metric.mem_closedBall, dist_eq_norm] at this
  linarith

end S
end TwistedTraceFormula
end
end
