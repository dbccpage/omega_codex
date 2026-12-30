import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.AnalyticClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries Finset.HasAntidiagonal
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type} {V : Subgroup X.Q} {T : X.F → X.F}
theorem degreeBelow_succ_of_differences {c} {f : X.F} (k : Continuous f) (h : ∀ x ∈ V, IsKilledByIteratedDifferences V c fun y => f (x * y) - f y) : IsKilledByIteratedDifferences V (c + 1) f := ⟨k, fun l a b => by
  obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
  · simp at a
  rw [A.iteratedDifference_append]; exact (h x (b x (by simp))).2 l (by simpa using a) fun z m => b z (by simp [m])⟩
theorem isLocallyConstant_and_degreeBelow_one_of_invariant (o : IsOpen (V : Set X.Q)) {f : X.F} (h : ∀ x ∈ V, ∀ y, f (x * y) = f y) : IsLocallyConstant f ∧ IsKilledByIteratedDifferences V 1 f :=
  have : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(· * x⁻¹) ⁻¹' V, o.preimage (by fun_prop), by simp, fun y n => by simpa using h _ n x⟩
  ⟨this, degreeBelow_succ_of_differences this.continuous fun x m => by simp only [h x m, sub_self]; exact (evP V 0).zero_mem⟩
def ctI (V : Subgroup X.Q) (R : Type) [Zero R] [One R] : X.Q → R := fun q => if q ∈ V then 1 else 0
theorem indicator_isLocallyConstant_and_degreeBelow_one (o : IsOpen (V : Set X.Q)) : IsLocallyConstant (ctI V ℂ_[p]) ∧ IsKilledByIteratedDifferences V 1 (ctI V ℂ_[p]) := isLocallyConstant_and_degreeBelow_one_of_invariant o fun x m y => by simp [ctI, V.mul_mem_cancel_left m]
theorem hasGeometricDecay_of_hom (an : LogarithmConvergenceBounds₂) (o : IsOpen (V : Set X.Q)) {f : X.F} (h : IsZeroExtendedHom V f) : HasGeometricDecay f := mem_evS_of_unipotent an o (degreeBelow_succ_of_differences h.1 fun x m => by
  change _ ∈ evP V 1
  convert (evP V 1).smul_mem (f x) (indicator_isLocallyConstant_and_degreeBelow_one o).2 using 1
  funext y; by_cases n : y ∈ V
  · simp [ctI, n, h.2.2 x m y n]
  · simp [ctI, n, h.2.1 y n, h.2.1 (x * y) (by rwa [V.mul_mem_cancel_left m])])
theorem series_mul_apply_eq_sum_antidiagonal (r s : PS p σ) (I) : (r * s) I = ∑ x ∈ antidiagonal I, r x.1 * s x.2 := coeff_mul I r s
theorem coeff_series_mul_mem_submodule {S : Submodule ℂ_[p] X.F} {r : PS p σ} {G : X.Q → PS p σ} {I} (h : ∀ J J', J + J' = I → r J = 0 ∨ (fun y => G y J') ∈ S) : (fun y => (r * G y) I) ∈ S := by
  rw [show (fun y => (r * G y) I) = ∑ x ∈ antidiagonal I, r x.1 • fun y => G y x.2 from funext fun y => by rw [Finset.sum_apply, series_mul_apply_eq_sum_antidiagonal]; rfl]
  refine S.sum_mem fun x m => (h _ _ (mem_antidiagonal.1 m)).elim (fun e => by rw [e, zero_smul]; exact S.zero_mem) (S.smul_mem _)
def ctP (V : Subgroup X.Q) (c : ℕ) (F : X.Q → PS p σ) : Prop := ∀ I : σ →₀ ℕ, IsKilledByIteratedDifferences V (I.degree + c) fun y => F y I
theorem coeffDegreeBelow_succ_of_cocycle {c} {F H H' χ a a' : X.Q → PS p σ} (k : ∀ I, Continuous fun y => F y I) (h : ctP V c H) (h' : ctP V c H')
    (e : ∀ x ∈ V, χ x 0 = 1 ∧ ∀ y, F (x * y) = a x * H y + χ x * F y + a' x * H' y) : ctP V (c + 1) F := fun I => by
  induction I using WellFoundedLT.induction with | ind I i => ?_
  refine degreeBelow_succ_of_differences (k I) fun x m => ?_
  have t {H : X.Q → PS p σ} (h : ctP V c H) (r : PS p σ) : (fun y => (r * H y) I) ∈ evP V (I.degree + c) := coeff_series_mul_mem_submodule fun J J' u => .inr (unipotent_mono (h J') le_rfl (by rw [← u, map_add]; omega))
  change _ ∈ evP V (I.degree + c)
  have q (y) : F (x * y) - F y = a x * H y + a' x * H' y + (χ x - 1) * F y := by rw [(e x m).2]; ring
  rw [show (fun y => F (x * y) I - F y I) = _ from funext fun y => congrFun (q y) I]
  refine add_mem (add_mem (t h (a x)) (t h' (a' x))) (coeff_series_mul_mem_submodule (r := χ x - 1) (G := F) (I := I) fun J J' u => ?_)
  obtain rfl | z := eq_or_ne J 0
  · exact .inl (show constantCoeff (χ x - 1) = 0 by rw [map_sub, map_one, sub_eq_zero]; exact (e x m).1)
  have := _root_.mt (Finsupp.degree_eq_zero_iff _).1 z
  exact .inr (unipotent_mono (i J' (u ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 z))) le_rfl (by rw [← u, map_add]; omega))
theorem coeffDegreeBelow_succ_of_invariant (o : IsOpen (V : Set X.Q)) {H : X.Q → PS p σ} (h : ∀ x ∈ V, ∀ y, H (x * y) = H y) (c) : ctP V (c + 1) H := fun I =>
  unipotent_mono (isLocallyConstant_and_degreeBelow_one_of_invariant o fun x m y => congrFun (h x m y) I).2 le_rfl (by omega)
abbrev seriesValuedFunctionSpace (X : Fr p) (σ : Type) := evR X σ (evS X)
theorem ctP.mem (an : LogarithmConvergenceBounds₂) (o : IsOpen (V : Set X.Q)) {c} {F : X.Q → PS p σ} (h : ctP V c F) : F ∈ seriesValuedFunctionSpace X σ := fun I => mem_evS_of_unipotent an o (h I)
theorem continuous_of_mem_seriesValuedFunctionSpace {F : X.Q → PS p σ} (h : F ∈ seriesValuedFunctionSpace X σ) : Continuous F := continuous_pi fun I => let ⟨_, _, _, a⟩ := h I; a.1
def operatorKernelSubmodule (g : IsBoundedBiderivation T) : Submodule ℂ_[p] X.F where
  carrier := {f | HasGeometricDecay f ∧ T f = 0}
  zero_mem' := ⟨(evS X).zero_mem, (g.2.2.1 0 (evS X).zero_mem).2.2.1 (.const 0)⟩
  add_mem' a b := ⟨(evS X).add_mem a.1 b.1, by rw [(g.2.1 _ _ a.1 b.1).1, a.2, b.2, add_zero]⟩
  smul_mem' c _ a := ⟨(evS X).smul_mem c a.1, by rw [(g.2.2.1 _ a.1).1, a.2, smul_zero]⟩
theorem operatorKernelSubmodule_mul_mem {g : IsBoundedBiderivation T} {f h} (a : f ∈ operatorKernelSubmodule g) (b : h ∈ operatorKernelSubmodule g) : f * h ∈ operatorKernelSubmodule g := ⟨k0_ac_mul a.1 b.1, by rw [(g.2.1 _ _ a.1 b.1).2, a.2, b.2]; simp⟩
def ctE (f : PS p σ) : PS p σ := fun I => I.degree * f I
theorem commutant_e (f g : PS p σ) : ctE (f * g) = ctE f * g + f * ctE g := funext fun I => by
  change _ * _ = (_ * _ : PS p σ) I + (_ * _ : PS p σ) I
  simp only [series_mul_apply_eq_sum_antidiagonal, ctE, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x m => ?_
  rw [← mem_antidiagonal.1 m, map_add, Nat.cast_add]; ring
theorem character_mem_operatorKernelSubmodule (an : LogarithmConvergenceBounds₂) (g : IsBoundedBiderivation T) (o : IsOpen (V : Set X.Q)) (t : ∀ f, IsZeroExtendedHom V f → T f = 0) {χ : X.Q → PS p σ} (k : Continuous χ) (z : ∀ x ∉ V, χ x = 0)
    (m : ∀ x ∈ V, ∀ y ∈ V, χ (x * y) = χ x * χ y) (u : χ 1 = 1) (l : (fun y => χ y 0) ∈ operatorKernelSubmodule g) : χ ∈ evR X σ (operatorKernelSubmodule g) := fun I => by
  have i (x) (a : x ∈ V) : χ x * χ x⁻¹ = 1 := by rw [← m x a _ (inv_mem a), mul_inv_cancel, u]
  have c : Continuous fun x => ctE (χ x) := continuous_pi fun I => continuous_const.mul ((continuous_apply I).comp k)
  have e0 : ctE (0 : PS p σ) = 0 := funext fun _ => mul_zero _
  have h (J) : IsZeroExtendedHom V fun x => (ctE (χ x) * χ x⁻¹) J := ⟨(continuous_apply J).comp (c.mul (k.comp continuous_inv)), fun x a => by simp only [z x a, e0, zero_mul]; rfl, fun x a y b => congrFun
    (show ctE (χ (x * y)) * χ (x * y)⁻¹ = ctE (χ x) * χ x⁻¹ + ctE (χ y) * χ y⁻¹ by
      rw [_root_.mul_inv_rev, m x a y b, m _ (inv_mem b) _ (inv_mem a), commutant_e]; linear_combination ctE (χ x) * χ x⁻¹ * i y b + ctE (χ y) * χ y⁻¹ * i x a) J⟩
  induction I using WellFoundedLT.induction with | ind I j => ?_
  obtain rfl | n := eq_or_ne I 0
  · exact l
  rw [← (operatorKernelSubmodule g).smul_mem_iff ((Nat.cast_ne_zero (R := ℂ_[p])).2 (_root_.mt (Finsupp.degree_eq_zero_iff _).1 n)), show ((I.degree : ℂ_[p]) • fun y => χ y I) =
    ∑ x ∈ antidiagonal I, (fun y => (ctE (χ y) * χ y⁻¹) x.1) * fun y => χ y x.2 from funext fun y => by
      rw [Finset.sum_apply]
      refine .trans (congrFun (show ctE (χ y) = _ from ?_) I) (series_mul_apply_eq_sum_antidiagonal _ _ _)
      by_cases a : y ∈ V
      · linear_combination -ctE (χ y) * i y a
      · simp [z y a, e0]]
  refine sum_mem fun x a => ?_
  obtain b | b := eq_or_ne x.1 0
  · convert (operatorKernelSubmodule g).zero_mem
    funext y; simp [b, series_mul_apply_eq_sum_antidiagonal, ctE]
  · exact operatorKernelSubmodule_mul_mem ⟨hasGeometricDecay_of_hom an o (h _), t _ (h _)⟩ (j _ (mem_antidiagonal.1 a ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 b)))
theorem coeffwise_operator_cocycle_eq (an : LogarithmConvergenceBounds₂) (g : IsBoundedBiderivation T) {F χ a H : X.Q → PS p σ} (f : F ∈ seriesValuedFunctionSpace X σ) (h : H ∈ seriesValuedFunctionSpace X σ) (c : χ ∈ evR X σ (operatorKernelSubmodule g)) (b : a ∈ evR X σ (operatorKernelSubmodule g))
    (e : ∀ x y, F (x * y) = F x + χ x * F y + a x * H y) (x y) : cf T F (x * y) = cf T F x + χ x * cf T F y + a x * cf T H y := funext fun I => by
  have o := isLocallyConstant_and_degreeBelow_one_of_invariant (X := X) (V := ⊤) (f := 1) isOpen_univ fun _ _ _ => rfl
  have o1 := mem_evS_of_unipotent an isOpen_univ o.2
  refine (g.2.2.2.2 _ (Finset.insertNone ((antidiagonal I).disjSum (antidiagonal I))) (Option.elim · (F · I) (Sum.elim (fun s x => χ x s.1) fun s x => a x s.1))
    (Option.elim · 1 (Sum.elim (fun s x => F x s.2) fun s x => H x s.2)) _ (f I) ?_ (fun x y => ?_) x y).trans ?_
  · rintro (_ | s | s) _
    exacts [⟨f I, o1⟩, ⟨(c _).1, f _⟩, ⟨(b _).1, h _⟩]
  · rw [e]; change _ + (_ * _ : PS p σ) I + (_ * _ : PS p σ) I = _
    simp [series_mul_apply_eq_sum_antidiagonal, add_assoc]
  · change _ = _ + (_ * _ : PS p σ) I + (_ * _ : PS p σ) I
    simp [series_mul_apply_eq_sum_antidiagonal, add_assoc, (c _).2, (b _).2, (g.2.2.1 _ o1).2.2.1 o.1, cf]
theorem indicator_mul_operator_eq_of_eqOn (an : LogarithmConvergenceBounds₂) (g : IsBoundedBiderivation T) (o : IsOpen (V : Set X.Q)) {f h : X.F} (a : HasGeometricDecay f) (b : HasGeometricDecay h) (e : ∀ x ∈ V, f x = h x) : ctI V _ * T f = ctI V _ * T h := by
  have i := mem_evS_of_unipotent an o (indicator_isLocallyConstant_and_degreeBelow_one o).2
  have t (f) (a : HasGeometricDecay f) := (g.2.1 _ _ i a).2
  simp only [(g.2.2.1 _ i).2.2.1 (indicator_isLocallyConstant_and_degreeBelow_one o).1, zero_mul, zero_add] at t
  rw [← t f a, ← t h b]; refine congrArg T (funext fun x => ?_); by_cases m : x ∈ V <;> simp [ctI, m, e]
end ProPGrothendieck.SurfaceGroupOuterActions.K
