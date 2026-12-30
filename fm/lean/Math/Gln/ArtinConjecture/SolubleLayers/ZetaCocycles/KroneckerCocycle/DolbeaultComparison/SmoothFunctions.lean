import Mathlib

noncomputable section
open Filter Topology Set
open scoped ContDiff

namespace ArtinSoluble.Z.K.DolbeaultComparison

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]

def smoothFunctionAlgebra : Subalgebra ℂ (V → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' a b := ContDiff.mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ) a b
  add_mem' a b := ContDiff.add (𝕜 := ℝ) (n := ∞) (F := ℂ) a b
  algebraMap_mem' c := contDiff_const (𝕜 := ℝ) (n := ∞) (E := V) (c := c)

def SmoothFunctionRing : Type := smoothFunctionAlgebra V
instance : CommRing (SmoothFunctionRing V) := inferInstanceAs (CommRing (smoothFunctionAlgebra V))
instance : Algebra ℂ (SmoothFunctionRing V) := inferInstanceAs (Algebra ℂ (smoothFunctionAlgebra V))
instance : FunLike (SmoothFunctionRing V) V ℂ := ⟨Subtype.val, Subtype.val_injective⟩

variable {V} {ι : Type} {f g : SmoothFunctionRing V} {z v w a : V} {O : Set V} {c c' : ℂ} {F : V → ℂ}

def ev (z : V) : SmoothFunctionRing V →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (smoothFunctionAlgebra V).val
def toFn : SmoothFunctionRing V →ₗ[ℂ] V → ℂ := (smoothFunctionAlgebra V).val.toLinearMap
@[simp] theorem ev_apply : ev z f = f z := rfl
@[simp] theorem toFn_apply : toFn f = f := rfl

namespace SmoothFunctionRing
def mk (f : V → ℂ) (h : ContDiff ℝ ∞ f) : SmoothFunctionRing V := ⟨f, h⟩
@[simp] theorem coe_mk {h} : ⇑(mk F h) = F := rfl
@[fun_prop] theorem smooth (f : SmoothFunctionRing V) : ContDiff ℝ ∞ f := f.2
@[fun_prop] theorem diff (f : SmoothFunctionRing V) : Differentiable ℝ f := f.smooth.differentiable (by simp)
@[fun_prop] theorem cont (f : SmoothFunctionRing V) : Continuous f := f.smooth.continuous
@[ext] theorem ext (h : ∀ z, f z = g z) : f = g := DFunLike.ext _ _ h
@[simp] theorem zero_apply : (0 : SmoothFunctionRing V) z = 0 := rfl
@[simp] theorem one_apply : (1 : SmoothFunctionRing V) z = 1 := rfl
@[simp] theorem add_apply : (f + g) z = f z + g z := rfl
@[simp] theorem sub_apply : (f - g) z = f z - g z := rfl
@[simp] theorem neg_apply : (-f) z = -f z := rfl
@[simp] theorem mul_apply : (f * g) z = f z * g z := rfl
@[simp] theorem smul_apply : (c • f) z = c * f z := rfl
@[simp] theorem pow_apply {n : ℕ} : (f ^ n) z = f z ^ n := rfl
@[simp] theorem natCast_apply {n : ℕ} : (n : SmoothFunctionRing V) z = n := rfl
@[simp] theorem algebraMap_apply : algebraMap ℂ (SmoothFunctionRing V) c z = c := rfl
@[simp] theorem sum_apply {s : Finset ι} {f : ι → SmoothFunctionRing V} : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := map_sum (ev z) _ _
@[simp] theorem prod_apply {s : Finset ι} {f : ι → SmoothFunctionRing V} : (∏ i ∈ s, f i) z = ∏ i ∈ s, f i z := map_prod (ev z) _ _
end SmoothFunctionRing

def pd (v : V) : Module.End ℂ (SmoothFunctionRing V) where
  toFun f := .mk (fderiv ℝ f · v) ((f.smooth.fderiv_right le_rfl).clm_apply contDiff_const)
  map_add' f g := SmoothFunctionRing.ext fun z => congr($(fderiv_add (f.diff z) (g.diff z)) v)
  map_smul' c f := SmoothFunctionRing.ext fun z => congr($(fderiv_const_smul (f.diff z) c) v)

theorem partialDeriv_apply₂ : pd v f z = fderiv ℝ f z v := rfl

theorem partialDeriv_eq_of_hasFDerivAt₂ {L : V →L[ℝ] ℂ} (h : HasFDerivAt f L z) : pd v f z = L v := by rw [partialDeriv_apply₂, h.fderiv]

theorem partialDeriv_mul₄ : pd v (f * g) = f * pd v g + g * pd v f := SmoothFunctionRing.ext fun z => congr($(fderiv_mul (f.diff z) (g.diff z)) v)

theorem partialDeriv_comm₄ (v w : V) (f : SmoothFunctionRing V) : pd v (pd w f) = pd w (pd v f) := by
  ext z
  have d := (((f.smooth.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) z).hasFDerivAt
  rw [partialDeriv_eq_of_hasFDerivAt₂ (f := pd w f) (d.clm_apply (hasFDerivAt_const w z)), partialDeriv_eq_of_hasFDerivAt₂ (f := pd v f) (d.clm_apply (hasFDerivAt_const v z))]
  simpa using second_derivative_symmetric (fun y => (f.diff y).hasFDerivAt) d v w

def wd (c : ℂ) (v : V) : Module.End ℂ (SmoothFunctionRing V) := (2⁻¹ : ℂ) • (pd v + c • pd (Complex.I • v))
abbrev db (v : V) := wd Complex.I v
abbrev dz (v : V) := wd (-Complex.I) v

theorem wd_eq : wd c v f = (2⁻¹ : ℂ) • (pd v f + c • pd (Complex.I • v) f) := rfl
theorem wd_apply : wd c v f z = 2⁻¹ * (pd v f z + c * pd (Complex.I • v) f z) := rfl

theorem wd_mul : wd c v (f * g) = f * wd c v g + g * wd c v f := by ext; simp [wd_apply, partialDeriv_mul₄]; ring

def wirtingerDerivation (c : ℂ) (v : V) : Derivation ℂ (SmoothFunctionRing V) (SmoothFunctionRing V) := .mk' (wd c v) fun _ _ => wd_mul
@[simp] theorem wirtingerDerivation_apply : wirtingerDerivation c v f = wd c v f := rfl
@[simp] theorem wd_one : wd c v 1 = 0 := (wirtingerDerivation c v).map_one_eq_zero
@[simp] theorem wd_const : wd c v (algebraMap ℂ _ c') = 0 := (wirtingerDerivation c v).map_algebraMap _

theorem map_wd (T : Module.End ℂ (SmoothFunctionRing V)) (h : ∀ v, T (pd v f) = pd v (T f)) : T (wd c v f) = wd c v (T f) := by
  simp only [wd_eq, map_smul, map_add, h]

theorem wd_comm (v w : V) (f : SmoothFunctionRing V) : wd c v (wd c' w f) = wd c' w (wd c v f) :=
  map_wd _ fun _ => (map_wd _ fun _ => partialDeriv_comm₄ _ _ _).symm

theorem partialDeriv_congr_of_eventuallyEq (h : f =ᶠ[𝓝 z] g) : pd v f z = pd v g z := by rw [partialDeriv_apply₂, partialDeriv_apply₂, h.fderiv_eq]
theorem wd_congr (h : f =ᶠ[𝓝 z] g) : wd c v f z = wd c v g z := by simp only [wd_apply, partialDeriv_congr_of_eventuallyEq h]

theorem wd_of_const (h : ∀ᶠ y in 𝓝 z, f y = c') : wd c v f z = 0 := by rw [wd_congr (g := algebraMap ℂ _ c') h]; simp

theorem dbar_eq_zero_of_differentiableAt₂ (h : f =ᶠ[𝓝 z] F) (d : DifferentiableAt ℂ F z) : db v f z = 0 := by
  simp [wd_apply, partialDeriv_eq_of_hasFDerivAt₂ ((d.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq h), ← mul_assoc]

def van (O : Set V) : Submodule ℂ (SmoothFunctionRing V) where
  carrier := {f | ∀ z ∈ O, f z = 0}
  zero_mem' _ _ := rfl
  add_mem' a b z h := by simp [a z h, b z h]
  smul_mem' _ _ a z h := by simp [a z h]

theorem wd_van (hO : IsOpen O) (v : V) : ∀ f ∈ van O, wd c v f ∈ van O := fun _ h _ hz => wd_of_const (eventually_of_mem (hO.mem_nhds hz) h)

theorem sub_van : f - g ∈ van O ↔ ∀ z ∈ O, f z = g z := forall₂_congr fun _ _ => sub_eq_zero

def comp (φ : V → V) (h : ContDiff ℝ ∞ φ) : SmoothFunctionRing V →ₐ[ℂ] SmoothFunctionRing V where
  toFun f := .mk (fun z => f (φ z)) (f.smooth.comp h)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def tr (a : V) : Module.End ℂ (SmoothFunctionRing V) := (comp (· - a) (by fun_prop)).toLinearMap
def lin (A : V →L[ℂ] V) : SmoothFunctionRing V →ₐ[ℂ] SmoothFunctionRing V := comp A (A.restrictScalars ℝ).contDiff
@[simp] theorem tr_apply : tr a f z = f (z - a) := rfl
@[simp] theorem lin_apply {A} : lin A f z = f (A z) := rfl

theorem translate_partialDeriv : tr a (pd v f) = pd v (tr a f) := SmoothFunctionRing.ext fun z => congr($(fderiv_comp_sub (𝕜 := ℝ) (f := f) (x := z) a) v).symm
theorem tr_wd : tr a (wd c v f) = wd c v (tr a f) := map_wd _ fun _ => translate_partialDeriv

theorem wd_lin (A : V →L[ℂ] V) : wd c v (lin A f) = lin A (wd c (A v) f) := by
  ext z; simp [wd_apply, partialDeriv_eq_of_hasFDerivAt₂ (f := lin A f) ((f.diff _).hasFDerivAt.comp z (A.restrictScalars ℝ).hasFDerivAt)]; rfl

def ofReal (F : V → ℝ) (h : ContDiff ℝ ∞ F) : SmoothFunctionRing V := .mk (F ·) (Complex.ofRealCLM.contDiff.comp h)
@[simp] theorem ofReal_apply {F : V → ℝ} {h} : ofReal F h z = F z := rfl

variable [FiniteDimensional ℂ V]

theorem exists_cut {K : Set V} (hK : IsClosed K) (hO : IsOpen O) (h : K ⊆ O) : ∃ f : SmoothFunctionRing V, (∀ z ∈ K, f z = 1) ∧ ∀ z ∉ O, f z = 0 := by
  obtain ⟨F, s, -, a, b⟩ := exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ V) (n := ⊤) hO hK h
  exact ⟨ofReal F s.contDiff, fun z hz => by simp [(b z).1 hz], fun z hz => by simpa [← a] using hz⟩

theorem exists_ext' {K : Set V} (hK : IsClosed K) (hO : IsOpen O) (h : K ⊆ O) (s : ∀ z ∈ O, ContDiffAt ℝ ∞ F z) :
    ∃ f : SmoothFunctionRing V, ∀ z ∈ K, f =ᶠ[𝓝 z] F := by
  obtain ⟨U, hU, u1, u2⟩ := normal_exists_closure_subset hK hO h
  obtain ⟨W, hW, w1, w2⟩ := normal_exists_closure_subset hK hU u1
  obtain ⟨f, a, b⟩ := exists_cut isClosed_closure hU w2
  refine ⟨.mk (fun z => f z * F z) (contDiff_iff_contDiffAt.2 fun z => ?_), fun z hz =>
    eventually_of_mem (hW.mem_nhds (w1 hz)) fun y hy => by simp [a y (subset_closure hy)]⟩
  by_cases hz : z ∈ closure U
  · exact f.smooth.contDiffAt.mul (s z (u2 hz))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (eventually_of_mem (isClosed_closure.compl_mem_nhds hz)
      fun y hy => by simp [b y (mt (subset_closure ·) hy)])

theorem exists_ext {K : Set V} (hK : IsClosed K) (h : ∀ z ∈ K, AnalyticAt ℂ F z) : ∃ f : SmoothFunctionRing V, ∀ z ∈ K, f =ᶠ[𝓝 z] F :=
  exists_ext' hK (isOpen_analyticAt ℂ F) h fun _ a => (AnalyticAt.contDiffAt a).restrict_scalars ℝ

theorem exists_sum (P : (ι → SmoothFunctionRing V) → Prop) (d : ∀ f, P f → ∀ v, P fun i => pd v (f i))
    (bd : ∀ f, P f → ∀ r : ℝ, ∃ u, Summable u ∧ ∀ᶠ i in cofinite, ∀ z : V, ‖z‖ ≤ r → ‖f i z‖ ≤ u i) {f} (hf : P f) :
    ∃ F : SmoothFunctionRing V, ∀ z, HasSum (f · z) (F z) ∧ ∀ v, HasSum (fun i => pd v (f i) z) (pd v F z) := by
  classical
  replace bd : ∀ f, P f → ∀ r : ℝ, ∃ u, Summable u ∧ ∀ i, ∀ z : V, ‖z‖ ≤ r → ‖f i z‖ ≤ u i := fun f hf r => by
    obtain ⟨u, s, h⟩ := bd f hf r
    choose b hb using fun i => (isCompact_closedBall (0 : V) r).exists_bound_of_continuousOn (f i).cont.continuousOn
    refine ⟨fun i => if ∀ z : V, ‖z‖ ≤ r → ‖f i z‖ ≤ u i then u i else b i, s.congr_cofinite (h.mono fun i h => (if_pos h).symm), fun i => ?_⟩
    dsimp only; split_ifs with h; exacts [h, by simpa using hb i]
  have s : ∀ f, P f → ∀ z, Summable (f · z) := fun f hf z => let ⟨u, s, h⟩ := bd f hf ‖z‖; s.of_norm_bounded (h · z le_rfl)
  have key : ∀ f, P f → ∀ z, DifferentiableAt ℝ (fun z => ∑' i, f i z) z ∧
      ∀ v, HasSum (fun i => pd v (f i) z) (fderiv ℝ (fun z => ∑' i, f i z) z v) := fun f hf z => by
    let b := Module.finBasis ℝ V
    obtain ⟨C, -, hC⟩ := b.exists_opNorm_le (F := ℂ)
    choose u su hu using fun j => bd _ (d f hf (b j)) (‖z‖ + 1)
    have su := (summable_sum (s := .univ) fun j _ => (su j).abs).mul_left C
    have le : ∀ i, ∀ y ∈ Metric.ball (0 : V) (‖z‖ + 1), ‖fderiv ℝ (f i) y‖ ≤ C * ∑ j, |u j i| := fun i y hy =>
      hC (by positivity) fun j => (hu j i y (mem_ball_zero_iff.1 hy).le).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := (|u · i|)) (by simp) (Finset.mem_univ j)))
    have m : z ∈ Metric.ball (0 : V) (‖z‖ + 1) := by simp
    have := hasFDerivAt_tsum_of_isPreconnected su Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun i y _ => ((f i).diff y).hasFDerivAt) le m (s f hf z) m
    exact ⟨this.differentiableAt, fun v => this.fderiv ▸ (ContinuousLinearMap.apply ℝ ℂ v).hasSum (su.of_norm_bounded (le · z m)).hasSum⟩
  refine ⟨.mk (fun z => ∑' i, f i z) (contDiff_infty.2 fun n => ?_), fun z => ⟨(s f hf z).hasSum, (key f hf z).2⟩⟩
  induction n generalizing f with
  | zero => exact contDiff_zero.2 (Differentiable.continuous fun z => (key f hf z).1)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    exact ⟨fun z => (key f hf z).1, by simp, fun v => by simpa only [fun z => ((key f hf z).2 v).tsum_eq] using ih (d f hf v)⟩

end ArtinSoluble.Z.K.DolbeaultComparison
