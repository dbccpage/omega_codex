import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.LogLengthDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.TopDegreeForms

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology Finset
open Newton hiding mul
open FormsAsCovers.Infinity.Norm (Fn cx der hessianMatrix by₂ hessProd Setup Atlas)
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {x : Point n} {i : Fin n}

theorem wirtinger_log {u : Point n → ℝ} (d : DifferentiableAt ℝ u x) (ne : u x ≠ 0) (e v) :
    wirtingerDeriv e (fun y => (Real.log (u y) : ℂ)) x v = (u x : ℂ)⁻¹ * wirtingerDeriv e (fun y => (u y : ℂ)) x v := by
  have a := (Complex.ofRealCLM.hasFDerivAt.comp x (d.hasFDerivAt.log ne)).fderiv
  have b := (Complex.ofRealCLM.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at a b
  simp [wirtingerDeriv, a, b]; ring

theorem wirtinger_inv {u : Point n → ℂ} (d : DifferentiableAt ℝ u x) (ne : u x ≠ 0) (e v) :
    wirtingerDeriv e (fun y => (u y)⁻¹) x v = -(u x ^ 2)⁻¹ * wirtingerDeriv e u x v := by
  have a := ((hasDerivAt_inv ne).comp_hasFDerivAt x d.hasFDerivAt).fderiv
  simp only [Function.comp_def] at a
  simp [wirtingerDeriv, a]; ring

theorem wirtinger_entry (e v) : wirtingerDeriv e (fun y : Point n => y.2.1 i) x v = if e then 0 else v.2.1 i := wirtinger_of_affine_on_line (by fun_prop) (fun _ => rfl) e

theorem wirtinger_conj_entry (e v) : wirtingerDeriv e (fun y : Point n => conj (y.2.1 i)) x v = if e then conj (v.2.1 i) else 0 :=
  (wirtinger_tw (fun y : Point n => y.2.1 i) e true v).trans (by rw [wirtinger_entry]; cases e <;> simp [tw])

def part (s : Finset (Fin n)) (y : Point n) : ℂ := ∑ j ∈ s, y.2.1 j * conj (y.2.1 j)

theorem part_eq (s) (y : Point n) : ((∑ j ∈ s, ‖y.2.1 j‖ ^ 2 : ℝ) : ℂ) = part s y := by simp [part, Complex.mul_conj']

theorem smooth_sq (s : Finset (Fin n)) : ContDiff ℝ ∞ fun y : Point n => ∑ j ∈ s, ‖y.2.1 j‖ ^ 2 := .sum fun _ _ => .norm_sq ℝ (by fun_prop)

theorem diff_conj : DifferentiableAt ℝ (fun y : Point n => conj (y.2.1 i)) x :=
  Complex.conjCLE.differentiableAt.comp (f := fun y : Point n => y.2.1 i) x (by fun_prop)

theorem diff_part (s) : DifferentiableAt ℝ (part s) x := .fun_sum fun _ _ => .fun_mul (by fun_prop) diff_conj

theorem wirtinger_part_dir (s e j) : wirtingerDeriv e (part s) x (dir (.inl j)) = if j ∈ s then tw (!e) (x.2.1 j) else 0 := by
  unfold part
  rw [wirtingerDeriv_sum fun _ _ => .fun_mul (by fun_prop) diff_conj, sum_congr rfl fun l _ => wirtingerDeriv_mul (h := fun y : Point n => y.2.1 l) (by fun_prop) diff_conj ..]
  cases e <;> simp [wirtinger_entry, wirtinger_conj_entry, dir, Pi.single_apply, tw, apply_ite conj]

theorem der_period {h : Point n → ℂ} (d : DifferentiableAt ℝ h x) (only : ∀ y, y.2.1 = x.2.1 → h y = h x) (s a) :
    der s a h x = ∑ j, if a = idx s (.inl j) then wirtingerDeriv s h x (dir (.inl j)) else 0 := by
  have z (e) (v : Point n) (z : v.2.1 = 0) : wirtingerDeriv e h x v = 0 := by
    simpa using wirtinger_of_affine_on_line (v := v) (u := 0) d (fun t => by rw [only _ (by simp [z])]; simp) e
  obtain (_ | _) | _ | _ := a <;> cases s <;> simp [der, Norm.vec, idx] <;> exact z _ _ (by simp [dir, slide])

theorem chartLog_eq : chartLog i = fun y => Real.log (∑ j, ‖y.2.1 j‖ ^ 2) - Real.log (∑ j ∈ {i}, ‖y.2.1 j‖ ^ 2) := by
  ext y; rw [chartLog, Polar.len_sq']; simp

theorem sq_ne (ne : x.2.1 i ≠ 0) {s} (m : i ∈ s) : ∑ j ∈ s, ‖x.2.1 j‖ ^ 2 ≠ 0 := (sum_pos' (fun _ _ => by positivity) ⟨i, m, by positivity⟩).ne'

theorem smooth_chartLog (ne : x.2.1 i ≠ 0) : ContDiffAt ℝ ∞ (chartLog i) x := by
  rw [chartLog_eq]
  exact ((smooth_sq _).contDiffAt.log (sq_ne ne (mem_univ i))).sub ((smooth_sq _).contDiffAt.log (sq_ne ne (mem_singleton_self i)))

theorem eventually_entry (ne : x.2.1 i ≠ 0) : ∀ᶠ y in 𝓝 x, y.2.1 i ≠ 0 := (entry i).continuous.continuousAt.eventually_ne ne

theorem eta_eq_hessian (hx : x ∈ dom n) (ne : x.2.1 i ≠ 0) {k : Fn n} (e : k.1 =ᶠ[𝓝 x] chartLog i) (W : Forms n) :
    Thom.fubiniStudyForm W x = by₂ (hessianMatrix (cx k) x) (W x) := by
  let G (l) (y : Point n) : ℂ := (part univ y)⁻¹ * y.2.1 l - (if l = i then 1 else 0) * (conj (y.2.1 i))⁻¹
  have re {u : Point n → ℝ} {y} (s : ContDiffAt ℝ ∞ u y) : DifferentiableAt ℝ (fun y => (u y : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y (s.differentiableAt (by simp))
  have one (b) : der true b (cx k) =ᶠ[𝓝 x] fun y => ∑ l, if b = idx true (.inl l) then G l y else 0 := by
    filter_upwards [(e.fun_comp Complex.ofReal).eventuallyEq_nhds, eventually_entry ne] with y e ne
    refine (wirtingerDeriv_congr e ..).trans ((der_period (re (smooth_chartLog ne)) (fun _ e => by simp [chartLog, e]) true b).trans ?_)
    refine sum_congr rfl fun l _ => if_congr .rfl ?_ rfl
    have a := sq_ne ne (mem_univ i); have b := sq_ne ne (mem_singleton_self i)
    simp only [chartLog_eq, Complex.ofReal_sub]
    rw [wirtinger_sub (re ((smooth_sq _).contDiffAt.log a)) (re ((smooth_sq _).contDiffAt.log b)), wirtinger_log (Norm.diff (smooth_sq _)) a,
      wirtinger_log (Norm.diff (smooth_sq _)) b]
    simp only [part_eq]
    rw [wirtinger_part_dir, wirtinger_part_dir]
    by_cases h : l = i <;> simp [G, tw, h]
    simp [part, ne]
  have nz : part univ x ≠ 0 := by rw [← part_eq]; exact_mod_cast sq_ne ne (mem_univ i)
  have cz : conj (x.2.1 i) ≠ 0 := by simpa
  have d₁ := (diff_part (x := x) univ).fun_inv nz
  have d₂ := (diff_conj (x := x) (i := i)).fun_inv cz
  have d₃ (l) : DifferentiableAt ℝ (fun y : Point n => y.2.1 l) x := by fun_prop
  let M (j l) := (part univ x)⁻¹ * (if l = j then 1 else 0) - (part univ x ^ 2)⁻¹ * conj (x.2.1 j) * x.2.1 l
  have two (a l) : der false a (G l) x = ∑ j, if a = idx false (.inl j) then M j l else 0 := by
    refine (der_period (h := G l) ((d₁.fun_mul (d₃ l)).fun_sub (d₂.const_mul _)) (fun _ e => by simp only [G, part, e]) ..).trans ?_
    refine sum_congr rfl fun j _ => if_congr .rfl ?_ rfl
    rw [wirtinger_sub (d₁.fun_mul (d₃ l)) (d₂.const_mul _), wirtingerDeriv_mul d₁ (d₃ l), wirtingerDeriv_mul (differentiableAt_const _) d₂, wirtinger_inv (diff_part _) nz,
      wirtinger_inv diff_conj cz, wirtinger_conj_entry, wirtinger_entry, wirtinger_part_dir, wirtingerDeriv_const]
    simp [M, dir, Pi.single_apply, tw, sub_eq_add_neg]
  have all (a b) : der false a (der true b (cx k)) x = ∑ l, if b = idx true (.inl l) then der false a (G l) x else 0 :=
    (wirtingerDeriv_congr (one b) ..).trans (by obtain (_ | _) | _ | _ := b <;> simp [idx, der])
  have skew : by₂ (hessianMatrix (cx k) x) (W x) = ∑ a, ∑ b, der false a (der true b (cx k)) x • wedge a (wedge b (W x)) := by
    simp only [by₂, hessianMatrix, Norm.curl, mul_sub, sub_smul, sum_sub_distrib]
    conv_lhs => rhs; rw [sum_comm]
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [ExteriorFockSpace.wedge_wedge b]; module
  have q : part univ x = (len x.2.1 : ℂ) ^ 2 := by rw [← part_eq, ← Polar.len_sq']; simp
  have du (j) : Newton.dualP j x = (len x.2.1 : ℂ)⁻¹ ^ 2 * conj (x.2.1 j) := by first | rfl | simp [dualP, reciprocalLengthCoef, pC, tw]
  rw [skew, Thom.fubiniStudyForm_apply hx]
  trans ∑ j, ∑ l, M j l • wedge (idx false (.inl j)) (wedge (idx true (.inl l)) (W x))
  · simp only [M, sub_smul, sum_sub_distrib]
    congr 1
    · simp [q, smul_sum]; rfl
    simp only [Thom.wedgeDelLogNormSq, Thom.ext₁, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    simp only [map_sum, map_smul, smul_sum, smul_smul]
    congr! 3; simp [du, tw, q]; ring
  · simp [all, two, idx]

theorem etaPow_eq (hx : x ∈ dom n) (ne : x.2.1 i ≠ 0) {k : Fn n} (e : k.1 =ᶠ[𝓝 x] chartLog i) (d) :
    Thom.etaPow n d x = hessProd (fun _ : Fin d => k) x := by
  induction d with
  | zero => exact Thom.oneForm_apply hx
  | succ d h => rw [Thom.etaPow_succ, eta_eq_hessian hx ne e, h, Norm.hessProd_succ]

theorem exists_germ (p : x.2.1 ≠ 0) (α : x.2.2 ≠ 0) {φ : Point n → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y ∧ ∀ c d : ℂ, ‖c * d‖ = 1 → φ (rescale c d y) = φ y) : ∃ k : Fn n, k.1 =ᶠ[𝓝 x] φ := by
  obtain ⟨⟨i, p⟩, j, α⟩ := And.intro (Function.ne_iff.1 p) (Function.ne_iff.1 α)
  obtain ⟨ν, -, r, s⟩ := Norm.exists_slice p α
  obtain ⟨k, e, -⟩ := s _ h φ fun _ m => m.1
  exact ⟨k, by filter_upwards [e, r, h] with y e ⟨c, d, one, r⟩ h using e.trans (by simpa only [r] using! h.2 c d one)⟩

theorem exists_chartLog (ne : x.2.1 i ≠ 0) (α : x.2.2 ≠ 0) : ∃ k : Fn n, k.1 =ᶠ[𝓝 x] chartLog i :=
  exists_germ (Function.ne_iff.2 ⟨i, ne⟩) α <| (eventually_entry ne).mono fun y ne => ⟨smooth_chartLog ne, fun c d e => by
    have z : ‖c‖ ≠ 0 := fun z => by simp [z] at e
    simp only [chartLog, rescale, Polar.len_mul, Real.log_pow, Pi.smul_apply, norm_smul]
    rw [Real.log_mul z (Polar.len_pos' (Function.ne_iff.2 ⟨i, ne⟩)).ne', Real.log_mul z (by simpa)]; push_cast; ring⟩

def volume (d : ℕ) (t : ℂ) (Φ : Point n → ℝ) (x : Point n) : ExteriorFockSpace (Idx n) := (t * Φ x) • Thom.etaPow n d x

theorem volume_eq (hx : x ∈ dom n) (ne : x.2.1 i ≠ 0) {h k : Fn n} {Φ} (f : h.1 =ᶠ[𝓝 x] Φ) (e : k.1 =ᶠ[𝓝 x] chartLog i) (d) (t : ℂ) :
    t • Norm.monomial h (fun _ : Fin d => k) =ᶠ[𝓝 x] volume d t Φ := by
  filter_upwards [f, e.eventuallyEq_nhds, eventually_entry ne, isOpen_dom.mem_nhds hx] with y f e ne hy
  simp only [volume, etaPow_eq hy ne e, Pi.smul_apply, Norm.monomial, cx, f, mul_smul]

variable {P : Type} [Grand.Limit.Divisors P] {Y : Tests.Space P} {L : Polar.Labels n P} {F : Setup Y}

theorem presents_volume (hY : ∀ u, u ∈ Y.Convex ↔ Grand.Limit.IsConvex u) (ez : F.z = L.z) {A : Atlas n F.toFibre} {N κ} (lab : A.At = L.Lies N κ)
    (mem : x ∈ A.Ω) (lifts : L.Lifts F.toFibre x) (flat : L.Flat F.H x) {Φ : Point n → ℝ} (ph : IsUnitScalingInvariant Φ) (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Φ y)
    {φ : F.coords} {t : ℂ} (val : ∀ p y, A.At p y → φ.1 p = t.re * Φ y) {σ : F.Tame}
    (h : Φ =ᶠ[𝓝 x] 0 ∨ ∀ᶠ y in 𝓝 x, ∀ p, A.At p y → σ.1 p = period L p) (d) : A.Presents x [⟨φ, fun _ : Fin d => σ⟩] (volume d t Φ) := by
  obtain z | h := h
  · exact .congr (.zero (List.forall_mem_singleton.2 (z.mono fun y z p a => by simp [val p y a, z]))) (z.mono fun y z => by simp [volume, z])
  obtain ⟨p, α, det⟩ := A.ne mem
  obtain ⟨i, ne⟩ := Function.ne_iff.1 p
  obtain ⟨k, e⟩ := exists_chartLog ne α
  obtain ⟨f, g⟩ := exists_germ p α (s.mono fun y s => ⟨s, fun c d e => ph c d e y⟩)
  have near (s : ℝ) {ε} (pos : 0 < ε) : F.Over A.At x ε fun p y => s * (σ.1 p - F.z p * k.1 y) := by
    obtain ⟨O, o, S, cover, c⟩ := lab ▸ over_period (N := N) (κ := κ) hY ez lifts flat ne α det e s pos
    exact ⟨_, inter_mem o h, S, fun p y m => cover p y m.1, fun E m => ⟨(c E m).1, (c E m).2.imp fun v e =>
      ⟨e.1, fun p y m a z => by simp only [e.2 p y m.1 a z, m.2 p a]⟩⟩⟩
  exact .congr (.term t f (fun _ => k) (g.mono fun y g p a => g ▸ val p y a) fun _ ε pos =>
    ⟨by simpa only [one_mul] using near 1 pos, by simpa only [neg_one_mul] using near (-1) pos⟩) (volume_eq ⟨p, det⟩ ne g e d t)

end FormsAsCovers.Infinity.Exact
