import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DiagonalExistence
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Filter Topology Metric
open Capelli (leafForms)
open scoped ContDiff

variable {n m : ℕ}

theorem bdd_remainder {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set X} (o : IsOpen U) (t : ℂ) {F : X × ℂ → E}
    (s : ∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z) : Bdd U (fun h : closedBall t 1 => ‖h.1 - t‖ ^ 2) fun h x => F (x, h) - F (x, t) - fderiv ℝ F (x, t) (0, h - t) := by
  refine Bdd.coind (α := {F : X × ℂ → E // ∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z}) (fun F (h : closedBall t 1) x => F.1 (x, h) - F.1 (x, t) - fderiv ℝ F.1 (x, t) (0, h - t))
    (fun ⟨F, s⟩ => ?_) (fun ⟨F, s⟩ v => ?_) ⟨F, s⟩
  all_goals have d z (m : z.1 ∈ U) : ContDiffAt ℝ ∞ (fderiv ℝ F) z := (s z m).fderiv_right (by simp)
  · refine ⟨o, fun h x m => by have := s (x, h) m; have := s (x, t) m; have := d (x, t) m; dsimp only; fun_prop, fun K c sub => ?_⟩
    obtain ⟨C, le⟩ := (c.prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ F))
      fun z m => ((d z (sub m.1)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    refine ⟨|C|, abs_nonneg _, fun h x m => ?_⟩
    have cv := (convex_singleton (𝕜 := ℝ) x).prod (convex_closedBall t ‖h.1 - t‖)
    have inside : {x} ×ˢ closedBall t ‖h.1 - t‖ ⊆ K ×ˢ closedBall t 1 := Set.prod_mono (by simpa) (closedBall_subset_closedBall (mem_closedBall_iff_norm.1 h.2))
    simpa [sq, mul_assoc] using cv.norm_image_sub_le_of_norm_fderiv_le' (f := F) (φ := fderiv ℝ F (x, t)) (C := |C| * ‖h.1 - t‖) (x := (x, t)) (y := (x, h))
      (fun z i => (s z (sub (inside i).1)).differentiableAt (by simp)) (fun z i => (cv.norm_image_sub_le_of_norm_fderiv_le (x := (x, t))
        (fun z i => (d z (sub (inside i).1)).differentiableAt (by simp)) (fun z i => (le z (inside i)).trans (le_abs_self C)) (by simp) i).trans
          (mul_le_mul_of_nonneg_left (max_le (by simp [show z.1 = x from i.1]) (mem_closedBall_iff_norm.1 i.2)) (abs_nonneg _))) (by simp) (by simp [dist_eq_norm])
  refine ⟨⟨(fderiv ℝ F · (v, 0)), fun z m => (d z m).clm_apply contDiffAt_const⟩, fun h x m => ?_⟩
  have a (t : ℂ) := ((s (x, t) m).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have b := ((d (x, t) m).differentiableAt (by simp)).hasFDerivAt
  refine (DFunLike.congr_fun (((a h).fun_sub (a t)).fun_sub ((b.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).clm_apply (hasFDerivAt_const (0, h.1 - t) x))).fderiv v).trans ?_
  simp [(b.clm_apply (hasFDerivAt_const (v, 0) _)).fderiv, (s (x, t) m).isSymmSndFDerivAt (by simpa using ENat.LEInfty.out) (v, 0)]

def Keeps (B : FormOperator n) : Prop := ∀ {ι : Type} {w} {U : ι → Forms n}, Bdd (dom n) w (U ·) → Bdd (dom n) w fun i => B (U i)

variable {B : FormOperator n} {Φ : ℂ → Forms n}

theorem exists_slope (s : SmoothFam Φ) : ∃ Ψ : ℂ → ℂ → Forms n, (∀ h, SmoothFam (Ψ h)) ∧ ∀ {B : FormOperator n}, Keeps B → ∀ t, ∀ x ∈ dom n, ∃ L : _ →L[ℝ] _,
    HasFDerivAt (fun z : Point n × ℂ => B (Φ z.2) z.1) L (x, t) ∧ ∀ u, L u = fderiv ℝ (B (Φ t)) x u.1 + B (Ψ u.2 t) x := by
  have d (h : ℂ) z m : ContDiffAt ℝ ∞ (fderiv ℝ (fun z : Point n × ℂ => Φ z.2 z.1) · (0, h)) z := ((s z m).fderiv_right (by simp)).clm_apply contDiffAt_const
  obtain ⟨Ψ, e⟩ : ∃ Ψ : ℂ → ℂ → Forms n, ∀ h t, ∀ x ∈ dom n, Ψ h t x = fderiv ℝ (fun z : Point n × ℂ => Φ z.2 z.1) (x, t) (0, h) :=
    ⟨fun h t => .of _ fun x m => (d h (x, t) m).comp x (contDiffAt_id.prodMk contDiffAt_const), fun _ _ _ m => Forms.of_apply m⟩
  refine ⟨Ψ, fun h z m => (d h z m).congr_of_eventuallyEq (mem_of_superset ((isOpen_dom.preimage continuous_fst).mem_nhds m) fun _ => e h _ _), fun {B} keeps t x m => ?_⟩
  have split (h : ℂ) : Ψ h t = (h.re : ℂ) • Ψ 1 t + (h.im : ℂ) • Ψ .I t := Forms.ext fun x m => by
    simp only [Forms.add_apply, Forms.smul_apply, e _ _ x m]; simpa using clm_csmul (fderiv ℝ (fun z : Point n × ℂ => Φ z.2 z.1) (x, t)) h (0, 1)
  obtain ⟨K, near, sub, c⟩ := local_compact_nhds (isOpen_dom.mem_nhds m)
  obtain ⟨C, pC, le⟩ := (keeps (U := fun h : closedBall t 1 => Φ h - Φ t - Ψ (h - t) t) ((bdd_remainder isOpen_dom t s).congr fun h x m => by simp [e _ _ x m])).base.le K c sub
  have rest : HasFDerivAt (fun z : Point n × ℂ => B (Φ z.2 - Φ t - Ψ (z.2 - t) t) z.1) (0 : _ →L[ℝ] _) (x, t) :=
    Asymptotics.IsBigO.hasFDerivAt (.of_bound C (mem_of_superset (prod_mem_nhds near (closedBall_mem_nhds t one_pos)) fun z i => (le ⟨_, i.2⟩ _ i.1).trans (by
      simp only [abs_pow, norm_pow, abs_norm, norm_norm]; gcongr; exact norm_snd_le (z - (x, t))))) one_lt_two
  have first (W : Forms n) := (W.smooth.diff m).hasFDerivAt.comp (x, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, t)))
  have term (l : ℂ →L[ℝ] ℝ) W := (l.hasFDerivAt.comp (x, t) ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, t))).sub_const t)).smul (first W)
  refine ⟨_, (((rest.add (first (B (Φ t)))).add (term Complex.reCLM (B (Ψ 1 t)))).add (term Complex.imCLM (B (Ψ .I t)))).congr_of_eventuallyEq (.of_forall fun z => ?_), fun u => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply', Function.comp, split (z.2 - t), B.map_sub, B.map_add, B.map_smul, Forms.sub_apply, Forms.add_apply, Forms.smul_apply]
    simp only [Complex.coe_smul, Complex.reCLM_apply, Complex.imCLM_apply]; abel
  simp only [split u.2, B.map_add, B.map_smul, Forms.add_apply, Forms.smul_apply]; simp [add_assoc]

theorem Keeps.fam (keeps : Keeps B) : B ∈ fam n := by
  have o := (isOpen_dom (n := n)).preimage (continuous_fst (Y := ℂ))
  have diff {B : FormOperator n} {Φ : ℂ → Forms n} (k : Keeps B) (s : SmoothFam Φ) : DifferentiableOn ℝ (fun z : Point n × ℂ => B (Φ z.2) z.1) (Prod.fst ⁻¹' dom n) := fun z m =>
    ((exists_slope s).choose_spec.2 k z.2 z.1 m).choose_spec.1.differentiableAt.differentiableWithinAt
  have smooth (k : ℕ) {B : FormOperator n} {Φ : ℂ → Forms n} (keeps : Keeps B) (s : SmoothFam Φ) : ContDiffOn ℝ k (fun z : Point n × ℂ => B (Φ z.2) z.1) (Prod.fst ⁻¹' dom n) := by
    induction k generalizing B Φ with
    | zero => exact contDiffOn_zero.2 (diff keeps s).continuousOn
    | succ k ih =>
      obtain ⟨Ψ, s', der⟩ := exists_slope s
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_fderiv_of_isOpen o).2 ⟨diff keeps s, by simp, contDiffOn_clm_apply.2 fun u => ?_⟩
      let v : SmoothVectorField n := ⟨fun _ => u.1, fun _ _ => contDiffAt_const⟩
      have mem e : wd e v ∈ diffOps n := Algebra.subset_adjoin (.inr (.inr ⟨e, v, rfl⟩))
      have next {A : FormOperator n} (a : A ∈ diffOps n) : Keeps (A * B) := fun {_ _ U} b => Bdd.op (U := fun i => B (U i)) (keeps b) a
      refine ((ih (next (add_mem (mem false) (mem true))) s).add (ih keeps (s' u.2))).congr fun z (m : z.1 ∈ dom n) => ?_
      obtain ⟨L, has, e⟩ := der keeps z.2 z.1 m
      rw [has.fderiv, e, fderiv_eq_wirtinger_add]; simp [wd_apply m, v]
  refine fun Φ s => ⟨fun z m => (contDiffOn_infty.2 (smooth · keeps s)).contDiffAt (o.mem_nhds m), fun e Θ d t => ?_⟩
  obtain ⟨Ψ, -, der⟩ := exists_slope s
  have value {B : FormOperator n} (k : Keeps B) {x} (m : x ∈ dom n) : wirtingerDeriv e (fun t => B (Φ t) x) t 1 = B ((2⁻¹ : ℂ) • (Ψ 1 t - tw e .I • Ψ .I t)) x := by
    obtain ⟨L, has, eq⟩ := der k t x m
    have : fderiv ℝ (fun t => B (Φ t) x) t = _ := (has.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).fderiv
    simp [wirtingerDeriv, this, eq]
  exact fun x m => (value keeps m).trans (congrArg (B · x) (Forms.ext fun x m => (value (B := 1) id m).symm.trans (d t x m)))

theorem primitive_linear (c : ℂ) (X Y : Forms (m + 2)) : primitive (c • X + Y) = c • primitive X + primitive Y := Forms.ext fun x hx => by
  have a x : density (c • X + Y) x = c * density X x + density Y x := by simp [density_apply, topOf_eq, topAt]; ring
  have b d : berezinMean (density (c • X + Y)) d x = c * berezinMean (density X) d x + berezinMean (density Y) d x := by
    simp only [berezinMean, Coef.smul_apply, mean_apply, a, add_mul, mul_assoc]
    rw [MeasureTheory.integral_add ((integrable_mean _ hx d).const_mul c) (integrable_mean _ hx d), MeasureTheory.integral_const_mul]; ring
  have sum φ : Summable fun d => poissonWeight m d • berezinMean φ (d + 1) x :=
    (((bdd_berezinMean φ).scale (poissonWeight m)).index (w' := fun a : Unit × ℕ => (1 : Unit → ℝ) a.1 * poissonWeight m a.2) Prod.snd 1 (by simp)).summable summable_poisson () hx
  have : solve (density (c • X + Y)) x = c * solve (density X) x + solve (density Y) x := by
    simp only [solve_apply, b, smul_add, ← mul_smul_comm, ((sum _).mul_left c).tsum_add (sum _), tsum_mul_left]
  simp only [primitive, Forms.add_apply, Forms.smul_apply, mul_apply, this]; module

noncomputable def potential : FormOperator (m + 2) := ⟨⟨primitive, fun X Y => by simpa using primitive_linear 1 X Y⟩, fun c X => by
  simpa [show primitive (0 : Forms (m + 2)) = 0 by simpa using primitive_linear (m := m) 1 0 0] using primitive_linear c X 0⟩

theorem potential_apply (X : Forms (m + 2)) : potential X = primitive X := rfl

theorem potential_fam : potential ∈ fam (m + 2) := Keeps.fam fun {_ w U} b k => by
  obtain ⟨A, a, e⟩ := exists_topOf (m + 2)
  have s : BoundedUpToOrder (dom _) w k fun i => density (U i) :=
    ((((b.op (ops_le a)).clm (.proj ∅) k).comp (Bdd.const (f := zoom 0) isOpen_dom (fun _ _ => ((zoom 0).restrictScalars ℝ).contDiff.contDiffAt) k) fun K c s =>
      ⟨_, c.image (zoom 0).continuous, by rintro _ ⟨x, m, rfl⟩; exact (zoom_mem ..).2 (s m), fun _ => Set.mapsTo_image _ _⟩).times
      fun x hx => (Coef.smooth _ x hx).fun_inv (topOf_ne hx)).congr fun i x _ => by rw [density_apply, e (U i)]; rfl
  exact (BoundedUpToOrder.bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip (Bdd.const isOpen_dom (etaPow _ _).smooth k) s.solve).times (cut 1).smooth

theorem enough_potential {B : FormOperator (m + 2)} (b : B ∈ ops _) : ∀ᶠ S in enough (m + 2), ∀ {ι : Type} {N ht} {c : ι → ℝ} {U : ι → Forms (m + 2)}, IsModerate N ht → (∀ i, 0 < c i) →
    (∀ B ∈ S, B ∈ under (fun i g => c i * ht g) U) → B ∈ under (fun i g => c i * ht g) fun i => d₁ (d₂ (potential (U i))) := by
  filter_upwards [enough_primitive (mul_mem b IsDifferentialOfDegree.both.mem)] with S h ι N ht c U mod pos bdd M
  by_contra! bad
  choose i x hx size lt using fun k : ℕ => bad k
  obtain ⟨C, le⟩ := (h (U := fun k => (c (i k) : ℂ)⁻¹ • U (i k)) mod fun B o M => (bdd B o M).imp fun C l k x hx s => by
    simpa [abs_of_pos (pos _), inv_mul_le_iff₀ (pos _), mul_left_comm] using l (i k) x hx s).1 M
  replace le := le ⌈C⌉₊ _ (hx ⌈C⌉₊) (size _)
  simp only [← potential_apply, map_smul, Forms.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pos _).le, inv_mul_le_iff₀ (pos _)] at le
  exact (lt _).not_ge (le.trans ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (mul_nonneg (pos _).le (mod.nonneg _)))))

theorem primitive_zero {X : Forms (m + 2)} {b} (h : ∀ x, detAt x = b → X x = 0) (x) (e : detAt x = b) : primitive X x = 0 := by
  have zero (v) : density X (x.1, v) = 0 := by simp [density_apply, topOf_eq, topAt, dil_apply, h (zoom 0 (x.1, v)) e]
  simp [primitive, solve_apply, berezinMean, mean_apply, zero]

noncomputable def round (n : ℕ) : Submodule ℂ (Forms n) where
  carrier := {X | ∀ g, ∃ c : ℂ, ∀ x ∈ dom n, x.1 = g → dil 0 X x = c • etaPow n (n - 1) x}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' a b g := let ⟨c, a⟩ := a g; let ⟨d, b⟩ := b g; ⟨c + d, fun x m e => by simp [a x m e, b x m e, add_smul]⟩
  smul_mem' t _ a g := let ⟨c, a⟩ := a g; ⟨t * c, fun x m e => by simp [a x m e, mul_smul]⟩

theorem dil_harmonic (X : Forms (m + 2)) {x} (hx : x ∈ dom _) : dil 0 (harmonic X) x = berezinMean (density X) 0 x • etaPow _ (m + 1) x := by
  rw [Thom.harmonic, dil_apply, mul_apply, cut_one (by simp [rho_zoom]), one_smul, mul_apply, map_smul, ← dil_apply, dil_etaPow, ← berezinMean_projective _ _ x hx 1 one_ne_zero 0]
  simp [zoom_apply]

theorem mem_round {X : Forms (m + 2)} (l : X ∈ leafForms _ (2 * (m + 1))) : X + d₁ (d₂ (potential X)) ∈ round _ := fun g =>
  ⟨berezinMean (density X) 0 (g, 0), fun x hx e => by
    rw [potential_apply, sub_eq_zero.1 ((map_sub ..).symm.trans (dil_primitive l)), dil_harmonic X hx]; simp [berezinMean, mean_apply, e]⟩

theorem dil_round {X : Forms (m + 2)} (h : X ∈ round _) : dil 0 (X - harmonic X) = 0 := Forms.ext fun x hx => by
  obtain ⟨c, h⟩ := h x.1
  have const (v : Euc m) : density X (x.1, (unitDirection v).ofLp, 0) = c := by
    have hy : (x.1, (unitDirection v).ofLp, 0) ∈ dom _ := ⟨by simpa using norm_ne_zero_iff.1 ((norm_unitDirection v).trans_ne one_ne_zero), hx.2⟩
    rw [density_apply, inv_mul_eq_iff_eq_mul₀ (topOf_ne hy), topOf_eq, topOf_eq, h _ hy rfl, dil_etaPow]; simp [topAt, mul_comm]
  have : mean (density X) 0 x = c * moment m 0 := by rw [← mean_one hx]; simp [mean_apply, const, mul_comm]
  simp [dil_harmonic X hx, h x hx rfl, berezinMean, this, mul_comm c, (moment_pos m 0).ne']

end FormsAsCovers.Infinity.True.Single
