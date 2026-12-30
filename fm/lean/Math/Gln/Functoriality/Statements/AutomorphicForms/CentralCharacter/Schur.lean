import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.Cen
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (hasDerivAt_lD_of_smoothG expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open RamanujanSelberg.CapelliOperatorCalculus (Q RightLieDerivative ElementaryMatrixOperator SmoothFunctionEnd capelliColumnDet_elementaryMatrixOperator_val Q_val dd)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {V : Submodule ℂ (Fa K n)}
def rtL (h : GK K n) : Module.End ℂ (Fa K n) := LinearMap.funLeft ℂ ℂ (· * h)
theorem rtL_apply_adelic (h : GK K n) (φ : Fa K n) : rtL h φ = rt h φ := rfl
theorem rtL_pow_apply (h : GK K n) (m : ℕ) (φ : Fa K n) : (rtL h ^ m) φ = rt (h ^ m) φ := by
  induction m with
  | zero => funext g; simp [rt]
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih]; funext g; simp only [rtL_apply_adelic, rt, pow_succ', mul_assoc]
def IsCentralElement (h : GK K n) : Prop := ∀ g, h * g = g * h
def Scal (V : Submodule ℂ (Fa K n)) (h : GK K n) : Prop := ∃ c : ℂ, ∀ φ ∈ V, rt h φ = c • φ
theorem rt_lieD_of_isCentralElement {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X) {h : GK K n} (c : IsCentralElement h) (φ : Fa K n) :
    rt h (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (rt h φ) := funext fun g => by
  simp only [rt, lieDerivativeAlong, mul_assoc, c _]
theorem lie_smul {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X) (c : ℂ) (φ : Fa K n) :
    lieDerivativeAlong j X (c • φ) = c • lieDerivativeAlong j X φ := funext fun g => by
  simp only [lieDerivativeAlong, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field']
theorem rt_comm_of_isCentralElement {h : GK K n} (c : IsCentralElement h) (x) (φ : Fa K n) : rt h (rt x φ) = rt x (rt h φ) := funext fun g => by
  simp only [rt, mul_assoc, c _]
theorem schur (I : IsIrreducibleAdelicModule V) {h : GK K n} (ch : IsCentralElement h) (e : ∃ φ ∈ V, φ ≠ 0 ∧ ∃ c : ℂ, rtL h φ = c • φ) : Scal V h := by
  obtain ⟨φ, hφ, h0, c, e⟩ := e
  let W := V ⊓ Module.End.eigenspace (rtL h) c
  have m : ∀ ψ, ψ ∈ W ↔ ψ ∈ V ∧ rt h ψ = c • ψ := fun ψ => by
    simp only [W, Submodule.mem_inf, Module.End.mem_eigenspace_iff, rtL_apply_adelic]
  have st : IsAdelicLieCompactSubmodule W := fun ψ hψ => by
    obtain ⟨a, b⟩ := (m ψ).1 hψ
    obtain ⟨⟨p, q⟩, r, s⟩ := I.1 ψ a
    refine ⟨⟨fun w X => (m _).2 ⟨p w X, ?_⟩, fun w => ⟨fun X => (m _).2 ⟨(q w).1 X, ?_⟩, fun X => (m _).2 ⟨(q w).2 X, ?_⟩⟩⟩,
      fun k hk => (m _).2 ⟨r k hk, ?_⟩, fun x => (m _).2 ⟨s x, ?_⟩⟩
    iterate 3 rw [rt_lieD_of_isCentralElement _ _ ch, b, lie_smul]
    all_goals rw [rt_comm_of_isCentralElement ch, b]; rfl
  rcases I.2.2 W inf_le_left st with z | z
  · exact absurd (by have := (m φ).2 ⟨hφ, e⟩; rwa [z] at this) h0
  · exact ⟨c, fun ψ a => ((m ψ).1 (z ▸ a)).2⟩
theorem Scal.mul {h h' : GK K n} (a : Scal V h) (b : Scal V h') : Scal V (h * h') :=
  let ⟨c, a⟩ := a; let ⟨d, b⟩ := b
  ⟨c * d, fun φ hφ => funext fun g => by
    have := congrFun (b φ hφ) (g * h)
    have e := congrFun (a φ hφ) g
    simp only [rt, Pi.smul_apply, smul_eq_mul] at this e ⊢
    rw [← mul_assoc, this, e]; ring⟩
theorem scal_one : Scal V 1 := ⟨1, fun φ _ => funext fun g => by simp [rt]⟩
theorem scal_K (I : IsIrreducibleAdelicModule V) (F : ∀ φ ∈ V, Fin' φ) {k} (hk : k ∈ ArchimedeanMaximalCompactGL K n) (ch : IsCentralElement ((k, 1) : GK K n)) :
    Scal V (k, 1) := by
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot I.2.1
  let N := Submodule.span ℂ ((fun x => rt x φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n))
  have : FiniteDimensional ℂ N := (F φ hφ).kf
  have x0 : φ ∈ N := Submodule.subset_span ⟨_, ⟨1, one_mem _, rfl⟩, funext fun g => congrArg φ (mul_one g)⟩
  have le : N ≤ V := Submodule.span_le.2 (by rintro _ ⟨_, ⟨k, a, rfl⟩, rfl⟩; exact (I.1 φ hφ).2.1 k a)
  have st : N ≤ N.comap (rtL (k, 1)) := Submodule.span_le.2 (by
    rintro _ ⟨_, ⟨k', a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨k * k', mul_mem hk a, rfl⟩, funext fun g => by
      simp only [rtL_apply_adelic, rt, mul_assoc, Prod.mk_mul_mk, mul_one]⟩)
  obtain ⟨y, a, b⟩ := eig_fin _ N (fun e => h0 (by rwa [e] at x0)) st
  exact schur I ch ⟨y, le a, b⟩
section place
variable {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
theorem exp_sc (s : 𝕜) (t : ℝ) : (matrixExpGL (s • (1 : SquareMatrix₇ n 𝕜)) t).val = NormedSpace.exp ((t : 𝕜) * s) • (1 : SquareMatrix₇ n 𝕜) := by
  rw [expG_val, smul_smul, smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp]
def HolomorphicCentralDerivative (j : GLFin n 𝕜 →* GK K n) (φ : Fa K n) : Fa K n :=
  dd 𝕜 • (lieDerivativeAlong j 1 φ - Complex.I • lieDerivativeAlong j ((RCLike.I : 𝕜) • 1) φ)
theorem lD_at_one_eq_lieD (φ : Fa K n) (g X) : lD X (fun x => φ (g * j x)) 1 = lieDerivativeAlong j X φ g := by
  simp only [lieDerivativeAlong, MonoidHom.id_apply, one_mul]
def evL {φ : Fa K n} (s : SmoothAt j φ) : SmoothFunctionEnd 𝕜 n →ₗ[ℂ] Fa K n where
  toFun P g := (P ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt s g⟩).1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem Dz_mem_of_capelli_mem (hn : 0 < n) {U : Submodule ℂ (Fa K n)} {φ} (s : SmoothAt j φ) (h1 : φ ∈ U) (h : ∀ u, capelli j u φ ∈ U) :
    HolomorphicCentralDerivative j φ ∈ U := by
  have := trace_mem hn (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n) (evL s) U (fun u => ?_) ?_
  · rw [← map_sum, show ∑ a : Fin n, single a a (1 : 𝕜) = 1 from by
      rw [← diagonal_one, ← sum_single_eq_diagonal]] at this
    convert this using 1
    funext g
    refine Eq.trans ?_ (Q_val 1 ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt s g⟩ 1).symm
    simp only [lD_at_one_eq_lieD, HolomorphicCentralDerivative, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  · convert h u using 1
    funext g
    rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one]
    exact congrFun (capelliColumnDet_elementaryMatrixOperator_val u ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt s g⟩) 1
  · convert h1 using 1
    funext g
    show φ (g * j 1) = φ g
    rw [map_one, mul_one]
theorem hasDerivAt_lieD_zero {φ : Fa K n} (s : SmoothAt j φ) (X g) : HasDerivAt (fun t => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0 := by
  have := hasDerivAt_lD_of_smoothG (RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt s g) X 1
  simpa only [lD_at_one_eq_lieD, one_mul] using this
theorem lie_add {φ ψ : Fa K n} (s : SmoothAt j φ) (s' : SmoothAt j ψ) (X) : lieDerivativeAlong j X (φ + ψ) = lieDerivativeAlong j X φ + lieDerivativeAlong j X ψ :=
  funext fun g => ((hasDerivAt_lieD_zero s X g).add (hasDerivAt_lieD_zero s' X g)).deriv
theorem ode {φ : Fa K n} (s : SmoothAt j φ) (X) {c : ℂ} (e : lieDerivativeAlong j X φ = c • φ) (t : ℝ) :
    rt (j (matrixExpGL X t)) φ = Complex.exp (c * t) • φ := funext fun g => by
  let f : ℝ → ℂ := fun t => φ (g * j (matrixExpGL X t))
  have d : ∀ t, HasDerivAt f (c * f t) t := fun t => by
    have a := hasDerivAt_lieD_zero s X (g * j (matrixExpGL X t))
    rw [e] at a
    have b := HasDerivAt.comp_sub_const (f := fun u => φ (g * j (matrixExpGL X t) * j (matrixExpGL X u))) t t (by rw [sub_self]; exact a)
    refine b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [f, mul_assoc, ← map_mul, ← expG_add, add_sub_cancel]
  have d' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-c * t) * f t) 0 t := fun t => by
    have := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)).cexp).mul (d t)
    refine this.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
  have := is_const_of_deriv_eq_zero (fun t => (d' t).differentiableAt) (fun t => (d' t).deriv) t 0
  simp only [f, expG_zero, map_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
  simp only [rt, Pi.smul_apply, smul_eq_mul]
  rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
theorem lie_scal (X : SquareMatrix₇ n 𝕜) (h : ∀ t, Scal V (j (matrixExpGL X t))) : ∃ c : ℂ, ∀ φ ∈ V, lieDerivativeAlong j X φ = c • φ := by
  choose c hc using h
  refine ⟨deriv c 0, fun φ hφ => funext fun g => ?_⟩
  have : (fun t => φ (g * j (matrixExpGL X t))) = fun t => c t * φ g := funext fun t => congrFun (hc t φ hφ) g
  rw [lieDerivativeAlong, this, deriv_mul_const_field]; rfl
theorem scal_place (hn : 0 < n) (I : IsIrreducibleAdelicModule V) (F : ∀ φ ∈ V, Fin' φ) (sm : ∀ φ ∈ V, SmoothAt j φ)
    (st : ∀ φ ∈ V, ∀ X, lieDerivativeAlong j X φ ∈ V) (jk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ k' ∈ ArchimedeanMaximalCompactGL K n, j k = (k', 1))
    (ct : ∀ (x : GLFin n 𝕜) (s : 𝕜), x.val = s • 1 → IsCentralElement (j x))
    (Z : ∀ φ ∈ V, ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧ φ ∈ U ∧ ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U)
    (x : GLFin n 𝕜) (s : 𝕜) (hx : x.val = s • 1) : Scal V (j x) := by
  have un : ∀ (x : GLFin n 𝕜) (s : 𝕜), x.val = s • 1 → ‖s‖ = 1 → Scal V (j x) := fun x s hx hs => by
    obtain ⟨k, a, b⟩ := jk x (mem_unitaryMaximalCompact.2 (by
      rw [hx, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, RCLike.star_def, RCLike.conj_mul, hs]; simp))
    have := ct x s hx
    rw [b] at this ⊢
    exact scal_K I F a this
  obtain ⟨c, hc⟩ := lie_scal (V := V) (j := j) ((RCLike.I : 𝕜) • 1) fun t => un _ _ (exp_sc _ t) (by
    have : star ((t : 𝕜) * RCLike.I) = -((t : 𝕜) * RCLike.I) := by simp
    exact CStarRing.norm_of_mem_unitary (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint this))
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot I.2.1
  obtain ⟨U, fd, hU, cU⟩ := Z φ hφ
  let T : V →ₗ[ℂ] V :=
    { toFun := fun ψ => ⟨lieDerivativeAlong j 1 ψ.1, st _ ψ.2 _⟩
      map_add' := fun a b => Subtype.ext (lie_add (sm _ a.2) (sm _ b.2) _)
      map_smul' := fun a b => Subtype.ext (lie_smul _ _ _ _) }
  have : FiniteDimensional ℂ (U.comap V.subtype) :=
    FiniteDimensional.of_injective (V.subtype.restrict (p := U.comap V.subtype) (q := U) fun _ h => h)
      fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.1) e))
  obtain ⟨y, -, y0, l, hl⟩ := eig_fin T (U.comap V.subtype)
    (fun e => h0 (by
      have : (⟨φ, hφ⟩ : V) ∈ U.comap V.subtype := hU
      rw [e] at this; exact congrArg Subtype.val this)) fun ψ a => by
    have b := Dz_mem_of_capelli_mem hn (sm _ ψ.2) a fun u => cU u _ a
    have d0 : dd 𝕜 ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
    rw [HolomorphicCentralDerivative, U.smul_mem_iff d0, hc _ ψ.2] at b
    have := U.add_mem b (U.smul_mem Complex.I (U.smul_mem c (show ψ.1 ∈ U from a)))
    rw [sub_add_cancel] at this
    exact this
  have s0 : s ≠ 0 := fun e => by
    have := x.det_ne_zero
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hx, e, zero_smul, det_zero] at this
    exact this rfl
  have n0 : 0 < ‖s‖ := norm_pos_iff.2 s0
  have ex : ∀ t : ℝ, (matrixExpGL (1 : SquareMatrix₇ n 𝕜) t).val = ((Real.exp t : ℝ) : 𝕜) • 1 := fun t => by
    have := exp_sc (n := n) (1 : 𝕜) t
    rw [one_smul, mul_one] at this
    rw [this, Real.exp_eq_exp_ℝ]
    congr 1
    exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal t).symm
  have e1 : Scal V (j (matrixExpGL 1 (Real.log ‖s‖))) := schur I (ct _ _ (ex _))
    ⟨y.1, y.2, fun e => y0 (Subtype.ext e), _, ode (sm _ y.2) 1 (congrArg Subtype.val hl) _⟩
  have e2 := un (matrixExpGL 1 (-Real.log ‖s‖) * x) (((‖s‖⁻¹ : ℝ) : 𝕜) * s) (by
    rw [Units.val_mul, ex, hx, Real.exp_neg, Real.exp_log n0, smul_mul_smul_comm, one_mul]) (by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 n0), inv_mul_cancel₀ n0.ne'])
  have := e1.mul e2
  rwa [← map_mul, ← mul_assoc, ← expG_add, add_neg_cancel, expG_zero, one_mul] at this
end place
end AutomorphicRepComparison.Cen
