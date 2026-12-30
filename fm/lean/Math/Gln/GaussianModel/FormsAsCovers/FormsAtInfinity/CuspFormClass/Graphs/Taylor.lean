import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.NewtonPoisson

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Finset Filter Topology Complex
open FormsAsCovers.Infinity.Norm (Size by₁ Jet)
open Capelli (extend Mat)

noncomputable section

variable {n : ℕ} {B : FormOperator n} {x : Point n} (e : Bool)

theorem dif_diag (b : B ∈ fam n) (U) :
    (cond e d₁ d₂ : FormOperator n) (diag B U) = diag (cond e d₁ d₂ * B) U + (cond e 1 (-1) : ℂ) • wedgeDy e (diag B (vary e U)) := Forms.ext fun x _ => by
  have a {A} (a : A ∈ ops n) := diag_apply (mul_mem (ops_fam a) b)
  rw [Forms.add_apply, a (dif_mem e)]
  cases e <;> simp [d₁, d₂, del_diag _ b, theta_diag _ b, a (del_mem _), a (theta_mem _)] <;> abel

theorem differential_dY_anticomm (X : Forms n) : (cond (!e) d₁ d₂ : FormOperator n) (wedgeDy e X) = -wedgeDy e ((cond (!e) d₁ d₂ : FormOperator n) X) := Forms.ext fun x hx => by
  have key (e' v) (Y : Forms n) (z : wirtingerDeriv (e' != e) (detCoef : Coef n) x v = 0) : wirtingerDeriv e' (mul (detCoef.bar e) Y) x v = tw e (detAt x) • wirtingerDeriv e' Y x v := by
    refine (wirtingerDeriv_smul (h := fun y => tw e ((detCoef : Coef n) y)) ((detCoef.bar e).smooth.diff hx) (Y.smooth.diff hx) e' v).trans ?_
    rw [wirtinger_tw, z]; simp
  have a (Y : Forms n) : del e (mul (detCoef.bar e) Y) x = tw e (detAt x) • del e Y x := by
    simp [del_eq, differential_apply₂ _ _ _ hx, fun a => key e (dir a) Y (by simp [wirtinger_det_dir _ hx]), smul_sum]
  have b (Y : Forms n) : theta (!e) (mul (detCoef.bar e) Y) x = tw e (detAt x) • theta (!e) Y x := by
    simp [theta_eq, differential_apply₂ _ _ _ hx, fun a => key (!e) (slide x a) Y (by simp [wirtinger_det_slide _ hx]), smul_sum]
  have : (cond (!e) d₁ d₂ : FormOperator n) (dyWedgeOperator e X) x = -dyWedgeOperator e ((cond (!e) d₁ d₂ : FormOperator n) X) x := by cases e <;> simp [d₁, d₂, del_dyWedgeOperator, theta_dyWedgeOperator] <;> abel
  refine smul_right_injective _ ((map_ne_zero (tw e)).2 hx.2) (Eq.trans ?_ (this.trans (by simp [dyWedgeOperator_eq])))
  cases e <;> simp only [Bool.not_false, Bool.not_true] at b <;> simp [d₁, d₂, dyWedgeOperator_eq, a, b, smul_sub]

def toward (h : ℂ) : FormOperator n := ∑ e, tw e h • vary e

theorem norm_taylor (b : B ∈ fam n) (hx : x ∈ dom n) (Λ : ExteriorFockSpace (Idx n) →L[ℂ] ℂ) {d : ℂ} (ne : d ≠ 0) (h : ℂ) (U : Forms n) {C}
    (le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Λ (B (extend (d * exp (s * h)) (toward h (toward h (toward h U)))) x)‖ ≤ C) :
    ‖Λ (B (extend (d * exp h) U - extend d (U + toward h U + (2⁻¹ : ℂ) • toward h (toward h U))) x)‖ ≤ C := by
  have der U (s : ℝ) : HasDerivAt (fun s : ℝ => Λ (B (extend (d * exp (s * h)) U) x)) (Λ (B (extend (d * exp (s * h)) (toward h U)) x)) s := by
    obtain ⟨smooth, k⟩ := b _ (smoothFam_extend U)
    have := (Λ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (((smooth.contDiff hx).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).ofReal_comp.mul_const h).const_add (log d)))
    rw [show ((1 : ℝ) * h : ℂ) = h • 1 by simp, fderiv_eq_wirtinger_add, wirtinger_smul_right, wirtinger_smul_right, k _ _ (der_extend _ U) _ x hx, k _ _ (der_extend _ U) _ x hx] at this
    simpa [Function.comp_def, exp_add, exp_log ne, toward, add_comm (h * _)] using this
  have rest (s : ℝ) := (hasDerivAt_id s).ofReal_comp.const_sub 1
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C) (fun s _ =>
    (((der U s).fun_add ((rest s).fun_mul (der (toward h U) s))).fun_add ((((rest s).fun_pow 2).const_mul 2⁻¹).fun_mul (der (toward h (toward h U)) s))).hasDerivWithinAt)
    fun s m => le_of_eq_of_le (congrArg _ (by simp; ring)) ((norm_mul_le_of_le (a₁ := ((2⁻¹ * (1 - s) ^ 2 : ℝ) : ℂ)) (r₁ := 1)
      (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith [m.1, m.2]) (le s ⟨m.1, m.2.le⟩)).trans (one_mul C).le)

def HasTaylor (S : Set (Idx n → ℂ)) (x : Point n) (ω : Jet n) (Δ : ℂ → ExteriorFockSpace (Idx n)) (C : ℝ) : Prop := ∃ (a : Bool → _) (b : Bool → Bool → _),
  ω.2 = (by₁ (dyCovector true x) (a true), -by₁ (dyCovector false x) (a false), -(2⁻¹ : ℂ) • by₁ (dyCovector true x) (by₁ (dyCovector false x) (b true false + b false true))) ∧
  (∀ e, Size S (2 * (n - 1)) (a e) C) ∧ (∀ e f, Size S (2 * (n - 1)) (b e f) C) ∧
  ∀ h : ℂ, ‖h‖ ≤ 1 → Size S (2 * (n - 1)) (Δ h - (∑ e, tw e h • a e + ∑ e, ∑ f, (2⁻¹ * (tw e h * tw f h)) • b e f)) (8 * C * ‖h‖ ^ 3)

theorem HasTaylor.smul {S ω Δ C D} (h : HasTaylor S x ω Δ C) (c : ℂ) (le : ‖c‖ * C ≤ D) : HasTaylor S x (c • ω) (c • Δ) D := by
  obtain ⟨a, b, e, p, q, r⟩ := h
  refine ⟨c • a, c • b, ?_, fun e => ((p e).smul c).of_le le, fun e f => ((q e f).smul c).of_le le, fun h l => ?_⟩
  · simp [e, smul_comm c]
  convert ((r h l).smul c).of_le (d := 8 * D * ‖h‖ ^ 3) (by grw [← le]; linarith) using 1
  simp only [Fintype.sum_bool, Pi.smul_apply]; module

set_option maxHeartbeats 800000 in
theorem enough_taylor (n κ : ℕ) : ∀ᶠ S in enough n, ∀ {ht μ O U}, Solves S ht μ O → IsInput ht μ (2 * (n - 1)) U → (∀ g, 0 ≤ ht g) → ∃ C ≥ 0, ∀ {T x Q}, Plain T x Q →
    size x ≤ 9 → ‖detAt x‖ ∈ Set.Icc 3⁻¹ 3 → ∀ {ω : Jet n} {Δ : ℂ → _}, Tendsto (fun j => (jetOf x (diag (O j) U)).2) atTop (𝓝 ω.2) →
      (∀ h, Tendsto (fun j => (O j (extend (detAt x * exp h) U) - diag (O j) U) x) atTop (𝓝 (Δ h))) →
        HasTaylor T x ω Δ (C * (Q ^ (2 * (n - 1))) ^ 2 * (ht x.1 / bulk x ^ κ)) := by
  filter_upwards [enough_coeffs (one_mem (ops n)) κ, enough_geometric (one_mem (ops n)), eventually_all.2 fun e => enough_geometric (dif_mem (n := n) e)]
    with S coeffs geo geo' ht μ O U sol input pos
  let L := (fun a : ℂ × ℂ => a.1 * exp a.2) '' ((norm ⁻¹' Set.Icc 3⁻¹ 3) ×ˢ Metric.closedBall 0 1)
  have compact : IsCompact L := (((isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ m => mem_closedBall_zero_iff.2 m.2).prod
    (isCompact_closedBall ..)).image (by fun_prop)
  replace coeffs {U} u := coeffs (fun _ => pos) (sol.bdd U u L compact (Set.forall_mem_image.2 fun a m => mul_ne_zero (norm_pos_iff.1 (lt_of_lt_of_le (by simp) m.1.1)) (exp_ne_zero _))) 9
  have u₁ e := input_vary e input; have u₂ e f := input_vary f (u₁ e); have u₃ e f g := input_vary g (u₂ e f)
  obtain ⟨C, pC, c₁, c₂, c₃⟩ := ((eventually_ge_atTop 0).and ((eventually_all.2 fun e => coeffs (u₁ e)).and ((eventually_all.2 fun e => eventually_all.2 fun f => coeffs (u₂ e f)).and
    (eventually_all.2 fun e => eventually_all.2 fun f => eventually_all.2 fun g => coeffs (u₃ e f g))))).exists
  refine ⟨Fintype.card (Finset (Idx n)) * C, by positivity, fun {T x Q} plain small det ω Δ lim value => ?_⟩
  have hx := plain.mem
  have mem {h : ℂ} (l : ‖h‖ ≤ 1) : detAt x * exp h ∈ L := ⟨(_, h), ⟨det, by simpa⟩, rfl⟩
  have self : detAt x ∈ L := by simpa using mem (h := 0)
  have error k {U} u B b := under_comp (sol.small k U u {detAt x} isCompact_singleton (by simpa using hx.2) B b) fun j : ℕ => (j, ⟨_, rfl⟩)
  have conv {U} (u : IsInput ht μ (2 * (n - 1)) U) : ∃ a, Tendsto (fun j => O j (extend (detAt x) U) x) atTop (𝓝 a) := (geo pos (error none u) x hx).elim fun C l =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric 2⁻¹ C (by norm_num) fun j => by simpa [dist_eq_norm', errors] using l j)
  have zero {v : ℕ → ExteriorFockSpace (Idx n)} (h : ∃ C, ∀ j, ‖v j‖ ≤ C * 2⁻¹ ^ j) : Tendsto v atTop (𝓝 0) := h.elim fun C l => squeeze_zero_norm l (hasSum_scale.summable.mul_left C).tendsto_atTop_zero
  choose a la using fun e => conv (u₁ e)
  choose b lb using fun e f => conv (u₂ e f)
  have fam e j := sol.error (some e) j
  have first e : Tendsto (fun j => (cond e d₁ d₂ : FormOperator n) (diag (O j) U) x) atTop (𝓝 (0 + (cond e 1 (-1) : ℂ) • by₁ (dyCovector e x) (a e))) :=
    ((zero (geo pos (error (some e) input) x hx)).add ((((by₁ (dyCovector e x)).continuous_of_finiteDimensional.tendsto _).comp (la e)).const_smul _)).congr fun j => by
      rw [dif_diag e (sol.fam j), Forms.add_apply, Forms.smul_apply, dY_eq_dyCovector, diag_apply (sol.fam j)]; exact congrArg (· + _) (diag_apply (fam e j) ..).symm
  have second e : Tendsto (fun j => (cond (!e) d₁ d₂ : FormOperator n) ((cond e d₁ d₂ : FormOperator n) (diag (O j) U)) x) atTop (𝓝 (by₁ (dyCovector e x) (by₁ (dyCovector (!e) x) (b e (!e))))) := by
    have w e v := (by₁ (dyCovector e x)).continuous_of_finiteDimensional.tendsto v
    have := (((zero (geo' (!e) pos (error (some e) input) x hx)).add (((w (!e) _).comp (zero (geo pos (error (some e) (u₁ (!e))) x hx))).const_smul (cond (!e) 1 (-1) : ℂ))).sub
      (((w e _).comp (zero (geo pos (error (some (!e)) (u₁ e)) x hx))).const_smul (cond e 1 (-1) : ℂ))).add ((w e _).comp ((w (!e) _).comp (lb e (!e))))
    simp only [map_zero, smul_zero, add_zero, sub_zero, zero_add] at this
    refine this.congr fun j => ?_
    have k e : cond e d₁ d₂ * O j ∈ Thom.fam n := fam e j
    simp only [dif_diag _ (sol.fam j), dif_diag _ (k _), map_add, map_smul, differential_dY_anticomm, Forms.add_apply, Forms.smul_apply, Forms.neg_apply, dY_eq_dyCovector, diag_apply (sol.fam j),
      diag_apply (k _), diag_apply (mul_mem (ops_fam (dif_mem _)) (k _)), errors, Option.elim, Function.comp, Module.End.mul_apply, Module.End.one_apply]
    cases e <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] <;> module
  have hor {X : Forms n} (l : X ∈ Capelli.leafForms n (2 * (n - 1))) : IsHorizontalForm (2 * (n - 1)) X := (isDifferentialOfDegree_partOp 0).hor l
  refine ⟨a, b, Prod.ext (by simpa using tendsto_nhds_unique lim.fst_nhds (first true)) (Prod.ext (by simpa using tendsto_nhds_unique lim.snd_nhds.fst_nhds (first false)) ?_),
    fun e => (plain.limit (fun j => hor (sol.leaf j (u₁ e) hx.2)) (la e) (by omega) fun j => (c₁ e (j, ⟨_, self⟩) x hx small).1).of_le (le_of_eq (by ring)),
    fun e f => (plain.limit (fun j => hor (sol.leaf j (u₂ e f) hx.2)) (lb e f) (by omega) fun j => (c₂ e f (j, ⟨_, self⟩) x hx small).1).of_le (le_of_eq (by ring)), fun h le => ?_⟩
  · have p := tendsto_nhds_unique lim.snd_nhds.snd_nhds (second false)
    have q := tendsto_nhds_unique lim.snd_nhds.snd_nhds.neg ((second true).congr fun j => by simp [jetOf, d₂_d₁_apply])
    have swap := Norm.by₁_twice (dyCovector true x + dyCovector false x) (b false true)
    simp only [map_add, LinearMap.add_apply, Norm.by₁_twice, Bool.not_false, Bool.not_true] at swap p q ⊢
    linear_combination (norm := module) (2⁻¹ : ℂ) • (p - q + swap)
  refine (plain.limit (c := 8 * (C * ht x.1 / bulk x ^ κ) * ‖h‖ ^ 3) (V := fun j => O j (extend (detAt x * exp h) U) - O j (extend (detAt x) U) -
    (∑ e, tw e h • O j (extend (detAt x) (vary e U)) + ∑ e, ∑ f, (2⁻¹ * (tw e h * tw f h)) • O j (extend (detAt x) (vary f (vary e U)))))
    (fun j => hor (sub_mem (sub_mem (sol.leaf j input (mul_ne_zero hx.2 (exp_ne_zero _))) (sol.leaf j input hx.2))
      (add_mem (sum_mem fun e _ => Submodule.smul_mem _ _ (sol.leaf j (u₁ e) hx.2)) (sum_mem fun e _ => sum_mem fun f _ => Submodule.smul_mem _ _ (sol.leaf j (u₂ e f) hx.2)))))
    (((value h).sub ((tendsto_finsetSum _ fun e _ => (la e).const_smul _).add (tendsto_finsetSum _ fun e _ => tendsto_finsetSum _ fun f _ => (lb e f).const_smul _))).congr
      fun j => by simp [diag_apply (sol.fam j)]) (by omega) fun j d l => ?_).of_le (le_of_eq (by ring))
  refine le_of_eq_of_le (congrArg _ (by simp [toward]; ring)) (norm_taylor (sol.fam j) hx (coeffAt x l) hx.2 h U fun s m => ?_)
  have bound e f g := (c₃ e f g (j, ⟨_, mem (h := s * h) (by simpa [abs_of_nonneg m.1] using (mul_le_of_le_one_left (norm_nonneg h) m.2).trans le)⟩) x hx small).1 d l
  have step {U : Bool → Forms n} {c} (k : ∀ e, ‖coeffAt x l (O j (extend (detAt x * exp (s * h)) (U e)) x)‖ ≤ c) :
      ‖coeffAt x l (O j (extend (detAt x * exp (s * h)) (∑ e, tw e h • U e)) x)‖ ≤ 2 * ‖h‖ * c := by
    simp only [Fintype.sum_bool, map_add, map_smul, Forms.add_apply, Forms.smul_apply]
    grw [norm_add_le, norm_smul, norm_smul, k, k, norm_tw, norm_tw]; linarith
  refine le_of_eq_of_le (congrArg _ ?_) ((step fun e => step fun f => step (bound e f)).trans_eq (by ring))
  simp [toward]; ring

end

end FormsAsCovers.Infinity.True.Single
