import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜]
theorem ode {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (h : SmoothG f) {X s} (e : lD X f = s • f) (g t) :
    f (g * matrixExpGL X t) = Complex.exp (t * s) * f g := by
  have d (r : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (-(t * s)) * f (g * matrixExpGL X t)) 0 r := by
    have a : HasDerivAt (fun t => f (g * matrixExpGL X t)) (s * f (g * matrixExpGL X r)) r := by
      have := HasDerivAt.comp_sub_const r r ((sub_self r).symm ▸ hasDerivAt_lD_of_smoothG h X (g * matrixExpGL X r))
      simp only [mul_assoc, ← expG_add, add_sub_cancel, e] at this
      exact this
    refine ((((hasDerivAt_id r).ofReal_comp.mul_const s).fun_neg.cexp).mul a).congr_deriv ?_
    simp; ring
  have := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) t 0
  simp only [expG_zero, mul_one, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at this
  rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
theorem comm1 (a b : Matrix (Fin 1) (Fin 1) 𝕜) : a * b = b * a := by
  ext i j; simp [mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
theorem gl_one_mul_comm₂ (a b : GL (Fin 1) 𝕜) : a * b = b * a := Units.ext (comm1 _ _)
variable {M : Submodule ℂ (GL (Fin 1) 𝕜 → ℂ)}
theorem op_sc (h : IsIrreducibleAdmissibleLieKModule M) {i} {c : ℂ} {m : M} (m0 : m ≠ 0) (e : opM h.1 i m = c • m)
    (cm : ∀ j x, opM h.1 i (opM h.1 j x) = opM h.1 j (opM h.1 i x)) (x : M) : opM h.1 i x = c • x := by
  have := (eq_bot_or_top_of_opM_stable h (Module.End.eigenspace (opM h.1 i) c) fun j y hy => by
    rw [Module.End.mem_eigenspace_iff] at *
    rw [cm, hy, map_smul]).resolve_left fun z => m0 (z.le (Module.End.mem_eigenspace_iff.2 e))
  exact Module.End.mem_eigenspace_iff.1 (this.ge trivial)
theorem gl_one_maximalCompact_acts_by_scalar (h : IsIrreducibleAdmissibleLieKModule M) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin 1)) : ∃ c : ℂ, ∀ f ∈ M, rt k f = c • f := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  let W := Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin 1))
  have : FiniteDimensional ℂ W := (h.1 f hf).2.1
  have le : W ≤ M := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact (h.1 f hf).2.2.1 k hk)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 fun z => f0 (z.le (Submodule.subset_span
    ⟨1, one_mem _, funext fun g => by simp [rt]⟩))
  have st : W ≤ W.comap (rtL k) := Submodule.span_le.2 (by
    rintro _ ⟨k', hk', rfl⟩
    exact Submodule.subset_span ⟨k * k', mul_mem hk hk', funext fun g => by simp [rt, rtL, mul_assoc]⟩)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((rtL k).restrict st)
  obtain ⟨y, y1, y0⟩ := hc.exists_hasEigenvector
  refine ⟨c, fun x hx => congrArg Subtype.val (op_sc h (i := .inl ⟨k, hk⟩) (m := ⟨y, le y.2⟩)
    (fun z => y0 (Subtype.ext (congrArg Subtype.val z :)))
    (Subtype.ext (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 y1) :)) ?_ ⟨x, hx⟩)⟩
  rintro (j | X) x <;> apply Subtype.ext
  · exact funext fun g => congrArg x.1 (show g * k * j = g * j * k by rw [mul_assoc, mul_assoc, gl_one_mul_comm₂ k])
  · exact (rt_lD_eq_lD_conj X k).trans (by rw [comm1 k.val, mul_assoc, Units.mul_inv, mul_one]; rfl)
theorem gl_one_finiteDimensional_of_irreducible (h : IsIrreducibleAdmissibleLieKModule M) : FiniteDimensional ℂ M := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  obtain ⟨W, _, hW⟩ := h.2.2.2 (ℂ ∙ f) ((Submodule.span_singleton_le_iff_mem _ _).2 hf) inferInstance fun k hk x hx => by
    obtain ⟨c, hc⟩ := gl_one_maximalCompact_acts_by_scalar h hk
    rw [hc x ((Submodule.span_singleton_le_iff_mem _ _).2 hf hx)]
    exact Submodule.smul_mem _ _ hx
  refine Submodule.finiteDimensional_of_le (S₂ := W) fun p hp => ?_
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f0
  have := hW ((LinearMap.proj g).smulRight ((f g)⁻¹ • p)) (fun x _ => M.smul_mem _ (M.smul_mem _ hp)) (fun k hk x hx => by
    obtain ⟨c, hc⟩ := gl_one_maximalCompact_acts_by_scalar h hk
    rw [hc x ((Submodule.span_singleton_le_iff_mem _ _).2 hf hx), map_smul, hc]
    exact M.smul_mem _ (M.smul_mem _ hp)) f (Submodule.mem_span_singleton_self f)
  simpa [smul_inv_smul₀ (show f g ≠ 0 from hg)] using this
def ImaginaryUnitMatrix (𝕜 : Type) [RCLike 𝕜] : Matrix (Fin 1) (Fin 1) 𝕜 := diagonal fun _ => RCLike.I
theorem expG_imaginaryUnitMatrix_mem_unitaryMaximalCompact (t : ℝ) : matrixExpGL (ImaginaryUnitMatrix 𝕜) t ∈ UnitaryMaximalCompact 𝕜 (Fin 1) := mem_unitaryMaximalCompact.2 (by
  have e : ((t : 𝕜) • ImaginaryUnitMatrix 𝕜)ᴴ = ((-t : ℝ) : 𝕜) • ImaginaryUnitMatrix 𝕜 := by
    ext i j; simp [ImaginaryUnitMatrix, Subsingleton.elim i 0, Subsingleton.elim j 0, RCLike.real_smul_eq_coe_mul]
  rw [expG_val, ← exp_conjTranspose, e, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add, neg_add_cancel,
    expG_zero, Units.val_one])
theorem gl_one_imaginaryUnitMatrix_acts_by_scalar (h : IsIrreducibleAdmissibleLieKModule M) : ∃ c : ℂ, ∀ f ∈ M, lD (ImaginaryUnitMatrix 𝕜) f = c • f := by
  choose c hc using fun t => gl_one_maximalCompact_acts_by_scalar h (expG_imaginaryUnitMatrix_mem_unitaryMaximalCompact t)
  refine ⟨deriv c 0, fun f hf => funext fun g => ?_⟩
  have : (fun t => f (g * matrixExpGL (ImaginaryUnitMatrix 𝕜) t)) = fun t => c t * f g := funext fun t => congrFun (hc t f hf) g
  exact (congrArg (deriv · 0) this).trans (deriv_mul_const_field _)
theorem gl_one_identityMatrix_acts_by_scalar (h : IsIrreducibleAdmissibleLieKModule M) : ∃ c : ℂ, ∀ f ∈ M, lD (diagonal fun _ => 1) f = c • f := by
  have := gl_one_finiteDimensional_of_irreducible h
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 h.2.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (opM h.1 (.inr (diagonal fun _ => 1)))
  obtain ⟨y, y1, y0⟩ := hc.exists_hasEigenvector
  refine ⟨c, fun x hx => congrArg Subtype.val (op_sc h y0 (Module.End.mem_eigenspace_iff.1 y1) ?_ ⟨x, hx⟩)⟩
  rintro (j | X) x
  · obtain ⟨d, hd⟩ := gl_one_maximalCompact_acts_by_scalar h j.2
    have (y : M) : opM h.1 (.inl j) y = d • y := Subtype.ext (hd y y.2)
    rw [this, this, map_smul]
  · obtain ⟨d, hd⟩ := gl_one_imaginaryUnitMatrix_acts_by_scalar h
    have (y : M) : opM h.1 (.inr X) y = (RCLike.re (X 0 0) : ℂ) • opM h.1 (.inr (diagonal fun _ => 1)) y +
        ((RCLike.im (X 0 0) : ℂ) * d) • y := Subtype.ext (by
      have e : X = RCLike.re (X 0 0) • diagonal (fun _ => 1) + RCLike.im (X 0 0) • ImaginaryUnitMatrix 𝕜 := by
        ext i j; simp [ImaginaryUnitMatrix, Subsingleton.elim i 0, Subsingleton.elim j 0, RCLike.real_smul_eq_coe_mul]
      refine (congrArg (lX (h.1 y y.2).1) e).trans ?_
      rw [map_add, map_smul, map_smul, show lX _ (ImaginaryUnitMatrix 𝕜) = _ from hd y y.2, mul_smul]
      rfl)
    rw [this, this, map_add, map_smul, map_smul]
theorem gl_one_equiv_character_of_apply_eq (h : IsIrreducibleAdmissibleLieKModule M) (χ : 𝕜 →* ℂ) (e : ∀ f ∈ M, ∀ g, f g = χ (g.val 0 0) * f 1) : Eqv ⟨1, M⟩ (chM χ) :=
  eqv_iff.2 (maps_le h.1 h.2.1 fun f hf => Submodule.subset_span ⟨(h.1 f hf).1, (h.1 f hf).2.1, fun b g _ => by
    rw [e f hf, e f hf g]; simp [rhoB, mul_apply, mul_assoc]⟩)
theorem expG_diagonal_val_zero_zero (z : 𝕜) (t : ℝ) : (matrixExpGL (diagonal fun _ : Fin 1 => z) t).val 0 0 = NormedSpace.exp (t * z) := by
  rw [expG_val, ← diagonal_smul, exp_diagonal]; simp [Pi.exp_def, RCLike.real_smul_eq_coe_mul]
theorem ext1 {a b : GL (Fin 1) 𝕜} (h : a.val 0 0 = b.val 0 0) : a = b := Units.ext (by
  ext i j; rwa [Subsingleton.elim i 0, Subsingleton.elim j 0])
theorem gl_one_entry_ne_zero₄ (g : GL (Fin 1) 𝕜) : g.val 0 0 ≠ 0 := by simpa using g.det_ne_zero
theorem gl_one_complex_irreducible_equiv_character {M : Submodule ℂ (GL (Fin 1) ℂ → ℂ)} (h : IsIrreducibleAdmissibleLieKModule M) : ∃ (k : ℤ) (u : ℂ), Eqv ⟨1, M⟩ (chM (chC k u)) := by
  obtain ⟨c, hc⟩ := gl_one_identityMatrix_acts_by_scalar h
  obtain ⟨d, hd⟩ := gl_one_imaginaryUnitMatrix_acts_by_scalar h
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f0
  have := ode (h.1 f hf).1 (hd f hf) g (2 * Real.pi)
  rw [show matrixExpGL (ImaginaryUnitMatrix ℂ) (2 * Real.pi) = 1 from ext1 (by
    rw [ImaginaryUnitMatrix, expG_diagonal_val_zero_zero, ← Complex.exp_eq_exp_ℂ]; simp), mul_one, right_eq_mul₀ hg, Complex.exp_eq_one_iff] at this
  obtain ⟨k, hk⟩ := this
  have dk : d = k * Complex.I := mul_left_cancel₀ (a := 2 * (Real.pi : ℂ)) (by simp) (by push_cast at hk; rw [hk]; ring)
  refine ⟨k, c / 2, gl_one_equiv_character_of_apply_eq h (complexCharHom k (c / 2)) fun f hf g => ?_⟩
  have g0 := gl_one_entry_ne_zero₄ g
  have n0 : (‖g.val 0 0‖ : ℂ) ≠ 0 := by simpa using g0
  have a : Complex.exp ((g.val 0 0).arg * Complex.I) = g.val 0 0 / ‖g.val 0 0‖ := by
    rw [eq_div_iff n0, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have e : g = 1 * matrixExpGL (ImaginaryUnitMatrix ℂ) (g.val 0 0).arg * matrixExpGL (diagonal fun _ => 1) (Real.log ‖g.val 0 0‖) := ext1 (by
    simp only [one_mul, Units.val_mul, mul_apply, Fin.sum_univ_one, ImaginaryUnitMatrix, expG_diagonal_val_zero_zero, ← Complex.exp_eq_exp_ℂ, mul_one]
    change _ = Complex.exp ((g.val 0 0).arg * Complex.I) * Complex.exp (Real.log _ : ℝ)
    rw [a, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 g0), div_mul_cancel₀ _ n0])
  conv_lhs => rw [e, ode (h.1 f hf).1 (hc f hf), ode (h.1 f hf).1 (hd f hf)]
  change _ = chC _ _ _ * _
  rw [complexChar_eq_zpow_mul_exp _ _ g0, ← a, ← Complex.exp_int_mul, dk]; ring_nf
theorem gl_one_real_irreducible_equiv_character {M : Submodule ℂ (GL (Fin 1) ℝ → ℂ)} (h : IsIrreducibleAdmissibleLieKModule M) :
    ∃ (ε : Bool) (α : ℂ), Eqv ⟨1, M⟩ (chM (chR ε.toNat α)) := by
  obtain ⟨c, hc⟩ := gl_one_identityMatrix_acts_by_scalar h
  obtain ⟨d, hd⟩ := gl_one_maximalCompact_acts_by_scalar h (k := -1) (mem_unitaryMaximalCompact.2 (by simp))
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f0
  have hd' (f) (hf : f ∈ M) (g) : f (-g) = d * f g := by simpa [rt] using congrFun (hd f hf) g
  obtain ⟨ε, rfl⟩ : ∃ ε : Bool, d = (-1) ^ ε.toNat := by
    have := hd' f hf (-g)
    rw [neg_neg, hd' f hf, ← mul_assoc, right_eq_mul₀ hg, mul_self_eq_one_iff] at this
    rcases this with h | h
    exacts [⟨false, by simpa⟩, ⟨true, by simpa⟩]
  refine ⟨ε, c, (funext (realCharHom_apply _ _) :) ▸ gl_one_equiv_character_of_apply_eq h (realCharHom ε.toNat c) fun f hf g => ?_⟩
  have pos (g : GL (Fin 1) ℝ) (p : 0 < g.val 0 0) : f g = ((g.val 0 0 : ℝ) : ℂ) ^ c * f 1 := by
    have e : g = 1 * matrixExpGL (diagonal fun _ => 1) (Real.log (g.val 0 0)) := ext1 (by
      rw [one_mul, expG_diagonal_val_zero_zero, ← Real.exp_eq_exp_ℝ]; simp [Real.exp_log p])
    conv_lhs => rw [e, ode (h.1 f hf).1 (hc f hf)]
    rw [Complex.cpow_def_of_ne_zero (by simpa using p.ne'), Complex.ofReal_log p.le]
  rw [realCharHom_apply, chR]
  rcases (gl_one_entry_ne_zero₄ g).lt_or_gt with p | p
  · rw [← neg_neg g, hd' f hf, pos (-g) (by simpa using p), neg_neg]
    simp [p, abs_of_neg p, mul_assoc]
  · rw [pos g p]; simp [p, abs_of_pos p]
theorem gl_zero_submodule_eq_top_of_ne_bot {P : Submodule ℂ (GL (Fin 0) 𝕜 → ℂ)} (h : P ≠ ⊥) : P = ⊤ := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f0
  refine eq_top_iff.2 fun x _ => ?_
  have : x = (x g / f g) • f := funext fun y => by
    rw [Subsingleton.elim y g]; exact (div_mul_cancel₀ _ hg).symm
  exact this ▸ P.smul_mem _ hf
theorem gk0 : IsGK (⊤ : Submodule ℂ (GL (Fin 0) 𝕜 → ℂ)) := fun f _ =>
  ⟨⟨fun _ => f 1, contDiffOn_const, fun g => by rw [Subsingleton.elim g 1]⟩, finiteUnder_of_rightTranslate_mem ⊤ fun _ _ => trivial,
    fun _ _ => trivial, fun _ => trivial⟩
theorem gl_zero_top_irreducible : IsIrreducibleAdmissibleLieKModule (⊤ : Submodule ℂ (GL (Fin 0) 𝕜 → ℂ)) :=
  ⟨gk0, top_ne_bot, fun _ _ _ => or_iff_not_imp_left.2 gl_zero_submodule_eq_top_of_ne_bot, fun _ _ _ _ => ⟨⊤, inferInstance, fun _ _ _ _ _ => trivial⟩⟩
theorem isEmpty_blocks_zero (β : SymplecticTransfer.Blocks 0) : IsEmpty (Fin β.r) := ⟨fun i => let ⟨a, _⟩ := β.surj i; a.elim0⟩
theorem gl_zero_maps_of_irreducible (D : SD 𝕜 0) {M} (h : IsIrreducibleAdmissibleLieKModule M) : Maps (MonoidHom.id _) D.lam M := by
  have := isEmpty_blocks_zero D.β
  have : D.lam = ⊤ := gl_zero_submodule_eq_top_of_ne_bot fun z => by
    have : (1 : GL (Fin 0) 𝕜 → ℂ) ∈ D.lam := Submodule.subset_span ⟨(gk0 _ trivial).1, (gk0 _ trivial).2.1, fun k _ =>
      ⟨_, Submodule.subset_span ⟨fun _ => 0, fun i => isEmptyElim i, rfl⟩, fun l p _ => by simp⟩⟩
    exact one_ne_zero (z.le this)
  rw [this, gl_zero_submodule_eq_top_of_ne_bot h.2.1]
  exact maps_le gk0 top_ne_bot le_rfl
theorem archimedeanLanglandsClassification_of_unique_bijective (h1 : StandardModuleUniqueQuotient 𝕜) (h3 : LanglandsQuotientBijective 𝕜) : ArchimedeanLanglandsClassification₃ 𝕜 := fun n => by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨fun D => ⟨_, gl_zero_top_irreducible, gl_zero_maps_of_irreducible D gl_zero_top_irreducible⟩, fun D D' M M' a b _ _ => iff_of_true ?_ ?_, fun M a =>
      ⟨⟨⟨0, id, monotone_id, Function.surjective_id⟩, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩, gl_zero_maps_of_irreducible _ a⟩⟩
    · rw [gl_zero_submodule_eq_top_of_ne_bot a.2.1, gl_zero_submodule_eq_top_of_ne_bot b.2.1]; exact maps_le gk0 top_ne_bot le_rfl
    · have := isEmpty_blocks_zero D.β
      have := isEmpty_blocks_zero D'.β
      exact ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i⟩
  have lg (D : SD 𝕜 n) : IsIrreducibleAdmissibleLieKModule (LanglandsQuotient₂ D) ∧ Maps (MonoidHom.id _) D.lam (LanglandsQuotient₂ D) :=
    Classical.epsilon_spec (p := fun M => IsIrreducibleAdmissibleLieKModule M ∧ Maps (MonoidHom.id _) D.lam M) ((h1 n D hn).imp fun _ h => ⟨h.1, h.2.1⟩)
  have un (D : SD 𝕜 n) {M} (a : IsIrreducibleAdmissibleLieKModule M) (b : Maps (MonoidHom.id _) D.lam M) : Maps (MonoidHom.id _) (LanglandsQuotient₂ D) M := by
    obtain ⟨N, c, -, d⟩ := h1 n D hn
    exact maps_comp c (maps_symm c (lg D).1 (d _ (lg D).1 (lg D).2)) (d _ a b)
  refine ⟨fun D => ⟨_, lg D⟩, fun D D' M M' a b c d => Iff.trans ⟨fun e => ?_, fun e => ?_⟩ ((h3 n hn).1 D D'), fun M a => ?_⟩
  · exact maps_comp b (maps_comp a (un D a c) e) (maps_symm (lg D').1 b (un D' b d))
  · exact maps_comp (lg D').1 (maps_comp (lg D).1 (maps_symm (lg D).1 a (un D a c)) e) (un D' b d)
  · exact ((h3 n hn).2 M a).imp fun D e => maps_comp (lg D).1 (lg D).2 e
theorem complexDiscreteSeries_classification (h : ComplexDiscreteSeriesRankOne) : ComplexDiscreteSeriesClassification := fun ⟨_, _⟩ e hx => by
  obtain rfl := h _ e hx
  exact gl_one_complex_irreducible_equiv_character hx.2.1
theorem realDiscreteSeries_classification (a : RealDiscreteSeriesRankLeTwo) (c : RealRankTwoDiscreteSeriesMem) (d : RealRankTwoDiscreteSeriesSurj) (e : RealRankTwoDiscreteSeriesSymm) : RealDiscreteSeriesClassification := ⟨c, fun ⟨m, M⟩ r hx => by
  rcases a _ r hx with h | h
  · obtain rfl : m = 1 := h
    exact .inl (gl_one_real_irreducible_equiv_character hx.2.1)
  obtain ⟨α₁, α₂, p, p0, hp, q⟩ := d _ r hx h
  rcases p0.lt_or_gt with l | l
  · have cp : ((p.natAbs : ℕ) : ℂ) = -p := by
      rw [← Int.cast_natCast, (by omega : ((p.natAbs : ℕ) : ℤ) = -p), Int.cast_neg]
    have z : α₂ - α₁ = (p.natAbs : ℕ) := by rw [cp, ← hp]; ring
    have := e α₁ α₂ p p0 hp
    simp only [etaOfIntegralDifference, l.not_gt, if_false, neg_pos.2 l, if_true, Int.natAbs_neg] at this q
    obtain ⟨_, w⟩ := c (p.natAbs + 1) α₂ 0 α₁ _ (by omega) z (by omega)
    exact .inr ⟨α₂, α₁, _, by omega, z, q.trans w.2.1 this⟩
  · rw [etaOfIntegralDifference, if_pos l] at q
    exact .inr ⟨α₁, α₂, _, by omega, hp.trans (by
      rw [← Int.cast_natCast, (by omega : ((p.natAbs : ℕ) : ℤ) = p)]), q⟩⟩
end AutomorphicRepresentationsGL.BadulescuRenardClassification
open AutomorphicRepresentationsGL.BadulescuRenardClassification in
theorem AutomorphicRepresentationsGL.archimedean_classification_of_parts (r1 : StandardModuleUniqueQuotient ℝ) (r3 : LanglandsQuotientBijective ℝ) (c1 : StandardModuleUniqueQuotient ℂ) (c3 : LanglandsQuotientBijective ℂ) (h : ComplexDiscreteSeriesRankOne) (a : RealDiscreteSeriesRankLeTwo) (c : RealRankTwoDiscreteSeriesMem)
    (d : RealRankTwoDiscreteSeriesSurj) (e : RealRankTwoDiscreteSeriesSymm) : AutomorphicRepresentationsGL.ArchimedeanGLClassification := ⟨archimedeanLanglandsClassification_of_unique_bijective r1 r3, archimedeanLanglandsClassification_of_unique_bijective c1 c3, complexDiscreteSeries_classification h, realDiscreteSeries_classification a c d e⟩
