import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

namespace Abel.SegmentChainIntegration

variable {S : Surf}

private lemma seg_mem {c z w : ℂ} {r t : ℝ} (hz : z ∈ ball c r) (hw : w ∈ ball c r)
    (ht : t ∈ Icc (0 : ℝ) 1) : z + (t : ℂ) * (w - z) ∈ ball c r := by
  simpa [Complex.real_smul] using (convex_ball c r).add_smul_sub_mem hz hw ht

private lemma isOpen_line {c z w : ℂ} {r : ℝ} :
    IsOpen {t : ℝ | z + (t : ℂ) * (w - z) ∈ ball c r} :=
  isOpen_ball.preimage (by fun_prop)

private lemma convex_line {c z w : ℂ} {r : ℝ} :
    Convex ℝ {t : ℝ | z + (t : ℂ) * (w - z) ∈ ball c r} := by
  intro s hs t ht a b ha hb hab
  have h := convex_ball c r hs ht ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul, Complex.real_smul] at h ⊢
  convert h using 1
  push_cast
  linear_combination (-z) * hab'

private lemma continuousOn_pull {ψ : ℂ → S.C} {U : Set ℂ} {p q : ℤ} {a : S.C → ℂ}
    (hψ : S.Param ψ U) (ha : S.IsSmoothEverywhere p q a) : ContinuousOn (S.pull p q a ψ) U := fun _ hz =>
  ((hψ.smoothAt_iff hz).1 (ha _)).self_of_nhds.continuousAt.continuousWithinAt

private lemma continuousOn_integrand {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} {a b : S.C → ℂ}
    (hψ : S.Param ψ (ball c r)) (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) :
    ContinuousOn (fun t : ℝ => S.pull 1 0 a ψ (z + t * (w - z)) * (w - z) +
      S.pull 0 1 b ψ (z + t * (w - z)) * conj (w - z)) {t : ℝ | z + (t : ℂ) * (w - z) ∈ ball c r} := by
  have hγ : Continuous fun t : ℝ => z + (t : ℂ) * (w - z) := by fun_prop
  exact (((continuousOn_pull hψ ha).comp hγ.continuousOn fun _ ht => ht).mul continuousOn_const).add
    (((continuousOn_pull hψ hb).comp hγ.continuousOn fun _ ht => ht).mul continuousOn_const)

private lemma intervalIntegrable_integrand {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} {a b : S.C → ℂ}
    (hψ : S.Param ψ (ball c r)) (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) (hz : z ∈ ball c r)
    (hw : w ∈ ball c r) :
    IntervalIntegrable (fun t : ℝ => S.pull 1 0 a ψ (z + t * (w - z)) * (w - z) +
      S.pull 0 1 b ψ (z + t * (w - z)) * conj (w - z)) volume 0 1 :=
  ((continuousOn_integrand hψ ha hb).mono fun _ ht =>
    seg_mem hz hw (by rwa [uIcc_of_le zero_le_one] at ht)).intervalIntegrable

private lemma seg_swap (ψ : ℂ → S.C) (z w : ℂ) : S.seg ψ w z = -S.seg ψ z w := by
  funext a b
  have key : ∀ F : ℝ → ℂ, ∫ t in (0 : ℝ)..1, F (1 - t) = ∫ t in (0 : ℝ)..1, F t := fun F => by
    simp [intervalIntegral.integral_comp_sub_left F 1]
  simp only [Surf.seg, Pi.neg_apply]
  rw [← key, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : w + ((1 - t : ℝ) : ℂ) * (z - w) = z + (t : ℂ) * (w - z) := by push_cast; ring
  simp only [e, map_sub]
  ring

private lemma seg_conj (ψ : ℂ → S.C) (z w : ℂ) (a b : S.C → ℂ) :
    S.seg ψ z w (fun R => conj (b R)) (fun R => conj (a R)) = conj (S.seg ψ z w a b) := by
  simp only [Surf.seg]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  congr 1
  funext t
  simp only [Surf.pull_conj, map_add, map_mul, Complex.conj_conj]
  ring

private lemma seg_linear {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} (hψ : S.Param ψ (ball c r))
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) {a b a' b' : S.C → ℂ} (s : ℂ) (ha : S.IsSmoothEverywhere 1 0 a)
    (hb : S.IsSmoothEverywhere 0 1 b) (ha' : S.IsSmoothEverywhere 1 0 a') (hb' : S.IsSmoothEverywhere 0 1 b') :
    S.seg ψ z w (s • a + a') (s • b + b') = s * S.seg ψ z w a b + S.seg ψ z w a' b' := by
  simp only [Surf.seg]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((intervalIntegrable_integrand hψ ha hb hz hw).const_mul s)
    (intervalIntegrable_integrand hψ ha' hb' hz hw)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Surf.pull, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma exp_integral_div {J : Set ℝ} {φ φ' : ℝ → ℂ} (hJ : IsOpen J) (hc : Convex ℝ J)
    (h01 : Icc (0 : ℝ) 1 ⊆ J) (hd : ∀ t ∈ J, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' J)
    (h0 : ∀ t ∈ J, φ t ≠ 0) : exp (∫ t in (0 : ℝ)..1, φ' t / φ t) = φ 1 / φ 0 := by
  have hJ0 : (0 : ℝ) ∈ J := h01 ⟨le_rfl, zero_le_one⟩
  have hJ1 : (1 : ℝ) ∈ J := h01 ⟨zero_le_one, le_rfl⟩
  have hφ : ContinuousOn φ J := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun t => φ' t / φ t) J := hφ'.div hφ h0
  have hsub : ∀ s ∈ J, uIcc 0 s ⊆ J := fun s hs => hc.ordConnected.uIcc_subset hJ0 hs
  set G : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, φ' t / φ t with hG
  have hGd : ∀ s ∈ J, HasDerivAt G (φ' s / φ s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right ((hh.mono (hsub s hs)).intervalIntegrable)
      (hh.stronglyMeasurableAtFilter hJ s hs) (hh.continuousAt (hJ.mem_nhds hs))
  have hKd : ∀ s ∈ J, HasDerivAt (fun s => φ s * exp (-G s)) 0 s := by
    intro s hs
    have h := (hd s hs).mul (hGd s hs).neg.cexp
    convert h using 1
    field_simp [h0 s hs]
    ring
  have hK := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => φ s * exp (-G s)) (f' := fun _ => (0 : ℂ))
    (fun s hs => hKd s (hsub 1 hJ1 hs)) intervalIntegrable_const
  have hG0 : G 0 = 0 := by simp [hG]
  simp only [intervalIntegral.integral_zero, hG0, neg_zero, exp_zero, mul_one] at hK
  have h1 : G 1 = ∫ t in (0 : ℝ)..1, φ' t / φ t := rfl
  rw [← h1, eq_div_iff (h0 0 hJ0)]
  rw [exp_neg] at hK
  have he := exp_ne_zero (G 1)
  field_simp at hK
  linear_combination hK

private lemma hasDerivAt_line {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} {u : S.C → ℂ}
    (hψ : S.Param ψ (ball c r)) (hu : S.IsSmoothEverywhere 0 0 u) {t : ℝ} (ht : z + (t : ℂ) * (w - z) ∈ ball c r) :
    HasDerivAt (fun s : ℝ => u (ψ (z + s * (w - z))))
      (S.pull 1 0 (S.del 0 u) ψ (z + t * (w - z)) * (w - z) +
        S.pull 0 1 (S.delBar₂ 0 u) ψ (z + t * (w - z)) * conj (w - z)) t := by
  have hF : ContDiffAt ℝ ∞ (S.pull 0 0 u ψ) (z + t * (w - z)) :=
    ((hψ.smoothAt_iff ht).1 (hu _)).self_of_nhds
  have hγ : HasDerivAt (fun s : ℝ => z + (s : ℂ) * (w - z)) (w - z) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (w - z)).const_add z
  have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  rw [Surf.pull_zero] at h
  rw [hψ.pull_del ht, hψ.pull_delBar ht, Surf.pull_zero, ← fderiv_eq_dz_add_dzBar]
  exact h

private lemma seg_del {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} (hψ : S.Param ψ (ball c r))
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) {u : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) :
    S.seg ψ z w (S.del 0 u) (S.delBar₂ 0 u) = u (ψ w) - u (ψ z) := by
  have hint := intervalIntegrable_integrand hψ (fun P => (hu P).del) (fun P => (hu P).delBar_smoothAt) hz hw
  rw [Surf.seg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => u (ψ (z + s * (w - z))))
    (fun t ht => hasDerivAt_line hψ hu (seg_mem hz hw (by rwa [uIcc_of_le zero_le_one] at ht))) hint]
  simp

private lemma seg_exp {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} (hψ : S.Param ψ (ball c r))
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) {u : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (hne : ∀ R, u R ≠ 0) :
    exp (S.seg ψ z w (S.del 0 u / u) (S.delBar₂ 0 u / u)) = u (ψ w) / u (ψ z) := by
  have e : S.seg ψ z w (S.del 0 u / u) (S.delBar₂ 0 u / u) = ∫ t in (0 : ℝ)..1,
      (S.pull 1 0 (S.del 0 u) ψ (z + t * (w - z)) * (w - z) +
        S.pull 0 1 (S.delBar₂ 0 u) ψ (z + t * (w - z)) * conj (w - z)) / u (ψ (z + t * (w - z))) := by
    simp only [Surf.seg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Surf.pull, Pi.div_apply, zpow_one, zpow_zero, mul_one]
    ring
  rw [e, exp_integral_div (φ := fun s : ℝ => u (ψ (z + s * (w - z)))) isOpen_line convex_line
    (fun _ ht => seg_mem hz hw ht) (fun _ ht => hasDerivAt_line hψ hu ht)
    (continuousOn_integrand hψ (fun P => (hu P).del) (fun P => (hu P).delBar_smoothAt)) fun _ _ => hne _]
  simp

private lemma joins_symm {P Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I) :
    S.Joins Q P (-I) := by
  induction h with
  | step hψ hz hw => rw [← seg_swap]; exact Surf.Joins.step hψ hw hz
  | trans _ _ ih1 ih2 => rw [neg_add_rev]; exact ih2.trans ih1

private lemma joins_linear {P Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I)
    {a b a' b' : S.C → ℂ} (s : ℂ) (ha : S.IsSmoothEverywhere 1 0 a) (hb : S.IsSmoothEverywhere 0 1 b) (ha' : S.IsSmoothEverywhere 1 0 a')
    (hb' : S.IsSmoothEverywhere 0 1 b') : I (s • a + a') (s • b + b') = s * I a b + I a' b' := by
  induction h with
  | step hψ hz hw => exact seg_linear hψ hz hw s ha hb ha' hb'
  | trans _ _ ih1 ih2 => simp only [Pi.add_apply]; rw [ih1, ih2]; ring

private lemma joins_conj {P Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I)
    (a b : S.C → ℂ) : I (fun R => conj (b R)) (fun R => conj (a R)) = conj (I a b) := by
  induction h with
  | step => exact seg_conj _ _ _ a b
  | trans _ _ ih1 ih2 => simp only [Pi.add_apply, map_add]; rw [ih1, ih2]

private lemma joins_del {P Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I)
    {u : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) : I (S.del 0 u) (S.delBar₂ 0 u) = u Q - u P := by
  induction h with
  | step hψ hz hw => exact seg_del hψ hz hw hu
  | trans _ _ ih1 ih2 => simp only [Pi.add_apply]; rw [ih1, ih2]; ring

private lemma joins_exp {P Q : S.C} {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I)
    {u : S.C → ℂ} (hu : S.IsSmoothEverywhere 0 0 u) (hne : ∀ R, u R ≠ 0) :
    exp (I (S.del 0 u / u) (S.delBar₂ 0 u / u)) = u Q / u P := by
  induction h with
  | step hψ hz hw => exact seg_exp hψ hz hw hu hne
  | @trans P Q R _ _ _ _ ih1 ih2 =>
    have := hne P
    have := hne Q
    simp only [Pi.add_apply]
    rw [exp_add, ih1, ih2]
    field_simp

private lemma exists_nhds_joins (R : S.C) :
    ∃ N ∈ 𝓝 R, ∀ R' ∈ N, (∃ I, S.Joins R R' I) ∧ ∃ I, S.Joins R' R I := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (chartAt ℂ R).open_target (S.pt R) (Surf.pt_mem R)
  have hψ : S.Param (S.loc R) (ball (S.pt R) ε) := (Surf.param_loc R).mono isOpen_ball hsub
  refine ⟨S.loc R '' ball (S.pt R) ε,
    hψ.isOpen_image.mem_nhds ⟨S.pt R, mem_ball_self hε, Surf.loc_pt R⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 := Surf.Joins.step hψ (mem_ball_self hε) hz
  have h2 := Surf.Joins.step hψ hz (mem_ball_self hε)
  rw [Surf.loc_pt] at h1 h2
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

private lemma joins_exists (P Q : S.C) : ∃ I, S.Joins P Q I := by
  have hA : IsClopen {R | ∃ I, S.Joins P R I} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun R hR => ?_),
      isOpen_iff_mem_nhds.2 fun R ⟨I, hI⟩ => ?_⟩
    · obtain ⟨N, hN, hN'⟩ := exists_nhds_joins R
      refine mem_of_superset hN fun R' hR' hR'A => hR ?_
      obtain ⟨I, hI⟩ := hR'A
      obtain ⟨J, hJ⟩ := (hN' R' hR').2
      exact ⟨_, hI.trans hJ⟩
    · obtain ⟨N, hN, hN'⟩ := exists_nhds_joins R
      refine mem_of_superset hN fun R' hR' => ?_
      obtain ⟨J, hJ⟩ := (hN' R' hR').1
      exact ⟨_, hI.trans hJ⟩
  obtain ⟨N, hN, hN'⟩ := exists_nhds_joins P
  have hQ : Q ∈ {R | ∃ I, S.Joins P R I} := by
    rw [hA.eq_univ ⟨P, (hN' P (mem_of_mem_nhds hN)).1⟩]
    trivial
  exact hQ

end Abel.SegmentChainIntegration

open Abel.SegmentChainIntegration in
theorem Abel.joinLaws_proof [UptoEnergy] : JoinLaws := fun _ =>
  ⟨joins_exists, fun _ _ _ h => ⟨joins_symm h, fun _ _ _ _ s ha hb ha' hb' =>
    joins_linear h s ha hb ha' hb', joins_conj h, fun _ hu =>
      ⟨joins_del h hu, joins_exp h hu⟩⟩⟩

end AbcNumberFields.Torelli
