import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.TemperedCuspForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.Parametrix
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.ConvolutionKernels

namespace FormsAsCovers.Infinity.True.ResonantSeries

open MeasureTheory Filter Topology
open Newton (invertibles times wirtingerDeriv tw)
open Capelli (Mat Weights leftDer isOpen_det)
open Tail (Coefficient shiftW rightDer)
open Thom (Bdd)
open scoped ContDiff MatrixGroups

noncomputable section

variable {n q : ℕ} {κ : Type} {t : ℝ} {g h : Mat n} {F : κ → Weights n}

def single (a b : Fin n) : Mat n := fun i j => if a = i ∧ b = j then 1 else 0

def one : Mat n := fun i j => if i = j then 1 else 0

def inv (g : Mat n) : Mat n := fun i j => (Matrix.of g)⁻¹ i j

@[simp] theorem times_one (g : Mat n) : times g one = g := Matrix.mul_one (.of g)

@[simp] theorem one_times (g : Mat n) : times one g = g := Matrix.one_mul (.of g)

theorem times_inv (m : g ∈ invertibles n) : times g (inv g) = one := Matrix.mul_nonsing_inv (.of g) (Ne.isUnit m)

theorem inv_times (m : g ∈ invertibles n) : times (inv g) g = one := Matrix.nonsing_inv_mul (.of g) (Ne.isUnit m)

theorem one_mem_invertibles : one ∈ invertibles n := (Matrix.det_one (n := Fin n) (R := ℂ)).trans_ne one_ne_zero

theorem smooth_inv (m : g ∈ invertibles n) : ContDiffAt ℝ ∞ inv g := contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j =>
  ContDiffAt.comp (g := Newton.invEntryCoef i j) (f := fun g : Mat n => ((g, 1, 0) : Point n)) g ((Newton.invEntryCoef i j).smooth _ ⟨fun z => one_ne_zero (congrFun z i), m⟩) (by fun_prop)

theorem smooth_entry {X : Mat n → Mat n} (s : ContDiffAt ℝ ∞ X g) (e a b) : ContDiffAt ℝ ∞ (fun g => tw e (X g a b)) g :=
  (Newton.contDiff_tw e).contDiffAt.comp g (contDiffAt_pi.1 (contDiffAt_pi.1 s a) b)

def rightDerivAlong (e : Bool) (X : Mat n) (f : Weights n) : Weights n := ∑ a, ∑ b, tw e (X a b) • rightDer e a b f

theorem rightDeriv_apply_eq_wirt (m : g ∈ invertibles n) (e X) (f : Weights n) : rightDerivAlong e X f g = wirtingerDeriv e f g (times g X) := by
  have this (a b) : rightDer e a b f g = _ := Weights.of_apply m
  simp only [rightDerivAlong, Weights.sum_apply, Weights.smul_apply, this]
  simp only [← smul_eq_mul (tw e _), ← Newton.wirtinger_smul_right, ← Newton.wirtinger_sum_right]
  congr 1; ext; simp [times, mul_comm]

theorem rightDeriv_single_eq_rightDer (e) (a b : Fin n) : rightDerivAlong e (single a b) = rightDer e a b := by ext1; simp [rightDerivAlong, single, apply_ite (tw e), ite_and]

theorem rightDeriv_commutator (e e' X Y) (f : Weights n) : rightDerivAlong e X (rightDerivAlong e' Y f) + (if e' = e then rightDerivAlong e (times Y X) f else 0) =
    rightDerivAlong e' Y (rightDerivAlong e X f) + if e = e' then rightDerivAlong e' (times X Y) f else 0 := Weights.ext fun g m => by
  have key (e e' X Y) : rightDerivAlong e X (rightDerivAlong e' Y f) g = Newton.wirtingerSecondDeriv e e' f g (times g X) (times g Y) + (if e = e' then rightDerivAlong e' (times X Y) f else 0) g := by
    have d : DifferentiableAt ℝ (times · Y) g := by unfold times; fun_prop
    rw [rightDeriv_apply_eq_wirt m, Newton.wirtingerDeriv_congr (eventually_of_mem (isOpen_det.mem_nhds m) fun _ m => rightDeriv_apply_eq_wirt m e' Y f), Newton.wirtinger_wirtinger (f.smooth m) d,
      Newton.wirtinger_of_affine_on_line (u := times (times g X) Y) d fun _ => by ext; simp [times, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]]
    by_cases z : e = e' <;> simp [z, rightDeriv_apply_eq_wirt m, times_assoc]
  simp only [Weights.add_apply, key, Newton.wirtingerSecondDeriv_symm (f.smooth m) e e']; ring

theorem coefficient_mono {r} (h : Coefficient t q F) (l : q ≤ r) : Coefficient t r F := by
  induction h generalizing r with
  | base b => exact .base b
  | der e ne _ h => obtain _ | r := r; exacts [by omega, (h (by omega)).der e ne]
  | add _ _ a b => exact (a l).add (b l)

theorem shiftW_apply (m : g ∈ invertibles n) (γ : SL(n, ℂ)) (f : Weights n) : shiftW γ f g = f (times g (γ · ·)) := Weights.of_apply m

theorem coefficient_euler (h : Coefficient t q F) (e) : Coefficient t q fun i => rightDerivAlong e one (F i) := by
  induction h with
  | @base _ F b =>
    refine .base (((b.along (.const isOpen_det fun _ _ => contDiffAt_id)).sub ((b.along (.const isOpen_det fun _ _ => contDiffAt_id.const_smul Complex.I)).clm
      (.lsmul ℝ ℂ (tw e Complex.I)))).clm (.lsmul ℝ ℂ (2⁻¹ : ℂ)) |>.congr fun a g m => ?_)
    have s : (a.2 · ·) ∈ invertibles n := a.2.2.trans_ne one_ne_zero
    change _ = wirtingerDeriv e (shiftW a.2 (F a.1)) g g
    rw [shiftW_apply m, rightDeriv_apply_eq_wirt (times_mem m s), times_one, Newton.wirtingerDeriv_congr (eventually_of_mem (isOpen_det.mem_nhds m) fun _ m => shiftW_apply m a.2 (F a.1))]
    exact Newton.wirtinger_eq_of_eq_on_line ((F a.1).diff (times_mem m s)) (((F a.1).diff (times_mem m s)).comp (f := (times · _)) g (by unfold times; fun_prop))
      (fun _ => congrArg _ (by ext; simp [times, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum])) e
  | @der _ F o a b ne _ h =>
    convert h.der o ne using 2 with i
    by_cases z : o = e <;> simpa [rightDeriv_single_eq_rightDer, z, eq_comm (a := e)] using rightDeriv_commutator e o one (single a b) (F i)
  | @add _ F G _ _ a b =>
    convert a.add b using 2 with i
    exact Weights.ext fun g m => by simp only [Pi.add_apply, Weights.add_apply, rightDeriv_apply_eq_wirt m]; exact Newton.wirtingerDeriv_add ((F i).diff m) ((G i).diff m) ..

variable (n κ t) in
def coefficients : Submodule ℂ (κ → Weights n) where
  carrier := {F | ∃ q, Coefficient t q F}
  zero_mem' := ⟨0, .base ((Bdd.zero isOpen_det).congr fun _ _ m => shiftW_apply m ..)⟩
  add_mem' := fun ⟨p, a⟩ ⟨q, b⟩ => ⟨p + q, (coefficient_mono a (by simp)).add (coefficient_mono b (by simp))⟩
  smul_mem' c _ := Exists.imp fun _ h => coefficient_smul h c

def IsStable (C : Submodule ℂ (κ → Weights n)) : Prop := ∀ {F}, F ∈ C → ∀ e a b, (fun i => rightDer e a b (F i)) ∈ C

variable {C : Submodule ℂ (κ → Weights n)}

theorem isStable_of (off : ∀ e {F a b}, a ≠ b → F ∈ C → (fun i => rightDer e a b (F i)) ∈ C) (euler : ∀ e {F}, F ∈ C → (fun i => rightDerivAlong e one (F i)) ∈ C) : IsStable C := by
  intro F h e a b
  replace off := @off e
  obtain ne | rfl := ne_or_eq a b
  · exact off ne h
  have diff (b) : (fun i => rightDer e a a (F i) - rightDer e b b (F i)) ∈ C := by
    obtain rfl | ne := eq_or_ne a b
    · simp only [sub_self]; exact zero_mem _
    have mul (a b : Fin n) : times (single a b) (single b a) = single a a := by ext; simp [times, single, ite_and]; grind
    convert sub_mem (off ne (off ne.symm h)) (off ne.symm (off ne h)) using 2 with i
    simpa [mul, rightDeriv_single_eq_rightDer, sub_eq_sub_iff_add_eq_add, add_comm] using (rightDeriv_commutator e e (single a b) (single b a) (F i)).symm
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 a.pos.ne')).1 ?_
  convert add_mem (sum_mem (t := .univ) fun b _ => diff b) (euler e h) using 1
  ext1; simp [rightDerivAlong, one, apply_ite (tw e), Nat.cast_smul_eq_nsmul]

theorem coefficients_der : IsStable (coefficients n κ t) :=
  isStable_of (C := coefficients n κ t) (fun e _ _ _ ne ⟨_, h⟩ => ⟨_, h.der e ne⟩) fun e _ ⟨_, h⟩ => ⟨_, coefficient_euler h e⟩

theorem IsKernel.integrable_times {K b} (k : IsKernel K b) (m : g ∈ invertibles n) (f : Weights n) : Integrable fun h => b h * f (times g h) :=
  k.integrable (E := ℂ) fun _ i => (smooth_times f m i).continuousAt.comp (f := fun h => (g, h)) (by fun_prop)

variable (C) in
def ConvolutionsMem (K : ℕ) (F : κ → Weights n) : Prop := ∀ {b} (k : IsKernel K b), (fun i => k.conv (F i)) ∈ C

theorem ConvolutionsMem.der {K} (h : ConvolutionsMem C K F) (stable : IsStable C) (e p q) : ConvolutionsMem C K fun i => rightDer e p q (F i) := fun {b} k => by
  have ker (c d) := k.mul fun h m => (smooth_entry (X := fun h => times (times h (single p q)) (inv h)) (g := h) (by have := smooth_inv m; fun_prop) e c d).of_le (mod_cast le_top)
  convert sum_mem (t := .univ) fun (a : Fin n × Fin n) _ => stable (h (ker a.1 a.2)) e a.1 a.2 using 1
  ext i g m
  simp only [Finset.sum_apply, Weights.sum_apply, ← rightDeriv_single_eq_rightDer, rightDeriv_apply_eq_wirt m, IsKernel.wirt_conv_eq_integral _ m, k.conv_apply m]
  rw [← integral_finsetSum _ fun a _ => (ker a.1 a.2).integrable (E := ℂ) fun h s => by
    have : ContinuousAt (fun h => fderiv ℝ (F i) (times g h)) h := (((F i).smooth (times_mem m s)).fderiv_right (m := 0) (by simp)).continuousAt.comp (by fun_prop)
    unfold wirtingerDeriv; fun_prop]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine congrArg _ (funext (k.congr fun h s => ?_))
  simp only [rightDeriv_apply_eq_wirt (times_mem m s), ← smul_eq_mul (tw e _), ← Newton.wirtinger_smul_right, ← Newton.wirtinger_sum_right]
  rw [show times (times g h) (single p q) = times (times g (times (times h (single p q)) (inv h))) h by simp [times_assoc, inv_times s]]
  generalize times _ (inv h) = X
  congr 1; ext; simp [times, single, ite_and, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm (X _ _)]

theorem ConvolutionsMem.mem {K} (stable : IsStable C) (h : ConvolutionsMem C K F) : F ∈ C := by
  let M := Submodule.span ℝ {G | ∃ (b : Mat n → ℂ) (F : κ → Weights n), IsKernel ⊤ b ∧ ConvolutionsMem C K F ∧ G = fun (i : κ × invertibles n) h => b h * F i.1 (times i.2 h)}
  obtain ⟨χ, inside, compact, smooth, -, top⟩ := exists_contDiff_tsupport_subset (n := ⊤) (isOpen_det.mem_nhds (one_mem_invertibles (n := n)))
  have ker : IsKernel ⊤ fun h => (χ h : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp smooth, compact.comp_left Complex.ofReal_zero, (tsupport_comp_subset Complex.ofReal_zero χ).trans inside⟩
  suffices closed : _ by
    obtain ⟨E, s, H, mem, eq⟩ := exists_parametrix volume K one M closed (Submodule.subset_span ⟨_, F, ker, h, rfl⟩)
    obtain ⟨G, a, e⟩ : ∃ G ∈ C, ∀ i, Integrable (fun h => E h * H i h) ∧ ∫ h, E h * H i h = G i.1 i.2 := by
      clear eq
      induction mem using Submodule.span_induction with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ a b =>
        obtain ⟨⟨_, a, p⟩, _, b, q⟩ := And.intro a b
        simp only [Pi.add_apply, mul_add]
        exact ⟨_, add_mem a b, fun i => ⟨(p i).1.add (q i).1, by rw [integral_add (p i).1 (q i).1, (p i).2, (q i).2]; rfl⟩⟩
      | smul c _ _ a =>
        obtain ⟨_, a, p⟩ := a
        simp only [Pi.smul_apply, mul_smul_comm]
        exact ⟨_, Submodule.smul_mem _ (c : ℂ) a, fun i => ⟨(p i).1.fun_smul c, by rw [integral_smul, (p i).2]; exact Complex.real_smul⟩⟩
      | mem _ m =>
        obtain ⟨b, F, k, h, rfl⟩ := m
        replace k := (k.mono (L := K) le_top).mul fun _ _ => s.contDiffAt
        simp only [← mul_assoc, mul_comm (E _) (b _)]
        exact ⟨_, h k, fun i => ⟨k.integrable_times i.2.2 _, (k.conv_apply i.2.2 _).symm⟩⟩
    convert a; ext i g m
    simpa [top] using (eq (i, ⟨g, m⟩)).trans (e _).2
  intro G mem
  induction mem using Submodule.span_induction with
  | zero => exact ⟨fun _ => ⟨contDiff_const, .zero⟩, fun _ => by simp; exact zero_mem M⟩
  | add _ _ _ _ a b =>
    refine ⟨fun i => ⟨(a.1 i).1.add (b.1 i).1, (a.1 i).2.add (b.1 i).2⟩, fun v => ?_⟩
    simp only [Pi.add_apply, fderiv_add ((a.1 _).1.differentiable (by simp) _) ((b.1 _).1.differentiable (by simp) _)]
    exact add_mem (a.2 v) (b.2 v)
  | smul c _ _ a =>
    refine ⟨fun i => ⟨(a.1 i).1.const_smul c, (a.1 i).2.smul_left (f := fun _ => c)⟩, fun v => ?_⟩
    simp only [Pi.smul_apply, fderiv_const_smul_field]; exact M.smul_mem c (a.2 v)
  | mem _ m =>
  obtain ⟨b, F, k, h, rfl⟩ := m
  have sm (i : κ × invertibles n) (h s) : ContDiffAt ℝ ∞ (fun h => F i.1 (times i.2 h)) h := (smooth_times (F i.1) i.2.2 s).comp (f := fun h => (i.2.1, h)) h (by fun_prop)
  refine ⟨fun i => ⟨(k.mul (sm i)).1, (k.mul (sm i)).2⟩, fun v => ?_⟩
  have k' : IsKernel ⊤ (fderiv ℝ b · v) := ⟨(k.smooth.fderiv_right (by simp)).clm_apply contDiff_const, k.compact.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans k.inside⟩
  convert M.add_mem (M.sum_mem (t := .univ) fun (a : Bool × Fin n × Fin n) _ => Submodule.subset_span ⟨_, _, k.mul fun h m =>
    smooth_entry (X := fun h => times (inv h) v) (g := h) (by have := smooth_inv m; fun_prop) a.1 a.2.1 a.2.2, h.der @stable a.1 a.2.1 a.2.2, rfl⟩) (Submodule.subset_span ⟨_, F, k', h, rfl⟩) using 1
  ext i h
  by_cases s : h ∈ invertibles n
  swap; · simp [k.zero s, k'.zero s, fderiv_of_notMem_tsupport ℝ (mt ((k.mul (sm i)).inside ·) s)]
  have : fderiv ℝ (fun h => F i.1 (times i.2 h)) h v = ∑ e, rightDerivAlong e (times (inv h) v) (F i.1) (times i.2 h) := by
    simp [(fderiv_times _ i.2.2 s v).2, rightDeriv_apply_eq_wirt (times_mem i.2.2 s), Newton.fderiv_eq_wirtinger_add (F := F i.1), times_assoc i.2.1, ← times_assoc h, times_inv s, add_comm]
  rw [fderiv_fun_mul (k.smooth.differentiable (by simp) h) ((sm i h s).differentiableAt (by simp))]
  simp [this, rightDerivAlong, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_add]; ring

theorem bdd_of_left {w} (Q : (κ → Weights n) → Prop) (step : ∀ F, Q F → ∀ e a b, Q fun i => leftDer e a b (F i))
    (base : ∀ F, Q F → ∀ S, IsCompact S → S ⊆ invertibles n → ∃ C ≥ 0, ∀ i, ∀ g ∈ S, ‖F i g‖ ≤ C * |w i|) (h : Q F) : Bdd (invertibles n) w fun i => F i := fun k => by
  replace base {F} (h : Q F) : Thom.Bdd₀ (invertibles n) w fun i => F i := ⟨isOpen_det, fun i _ => (F i).smooth, base F h⟩
  induction k generalizing F with
  | zero => exact base h
  | succ k ih =>
    refine ⟨base h, fun v => (Thom.BoundedUpToOrder.sum isOpen_det .univ fun (a : Bool × Fin n × Fin n) _ => .bilin (.mul ℝ ℂ) (Bdd.const isOpen_det (fun g m =>
      smooth_entry (X := fun g => times v (inv g)) (g := g) (by have := smooth_inv m; fun_prop) a.1 a.2.1 a.2.2) k) (ih (step F h a.1 a.2.1 a.2.2))).congr fun i g m => ?_⟩
    conv_lhs => rw [show v = times (times v (inv g)) g by simp [times_assoc, inv_times m]]
    beta_reduce; generalize times v (inv g) = X
    rw [Newton.fderiv_eq_wirtinger_add, show times X g = ∑ a, ∑ b, X a b • Capelli.leftField a b g by ext; simp [times, Capelli.leftField]]
    simp [Fintype.sum_prod_type, Newton.wirtinger_sum_right, Newton.wirtinger_smul_right, Capelli.leftDer_apply m, add_comm]

end

end FormsAsCovers.Infinity.True.ResonantSeries
