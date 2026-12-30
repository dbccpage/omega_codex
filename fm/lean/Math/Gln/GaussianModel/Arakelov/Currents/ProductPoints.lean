import Gln.GaussianModel.Arakelov.Currents.NeutralForms
import Gln.GaussianModel.Arakelov.Currents.ComplexManifold
import Gln.GaussianModel.Arakelov.Currents.ModelMeasures
import Gln.GaussianModel.Arakelov.Hodge.Defs
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.MeasureFamilies
import Gln.GaussianModel.Varieties.Jets.Reduced
import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms

noncomputable section
namespace Arakelov.Current
open Finset Filter Topology Hodge GaussianVarieties
open Locus hiding Smooth
open scoped ContDiff
variable {S : Blocks}

theorem mem_locus {x : AmbientAffineSpace S} : x ∈ locus S ↔ x ∈ opens S ∧ ∀ i, ∀ f ∈ (S.factor i).eqs, MvPolynomial.aeval (x ⟨i, ·⟩) f = 0 := by
  simpa [tangent] using mem_tangent (x := x) (v := 0)

open MvPolynomial in
theorem mem_ideal_iff {f} : f ∈ S.ideal ℂ ↔ ∀ v ∈ locus S, eval v f = 0 := by
  classical
  refine ⟨fun m v h => h.2 f m, fun h => ?_⟩
  obtain ⟨_⟩ : Nonempty (Algebra Qbar ℂ) := ⟨(@IsAlgClosed.lift ℂ _ _ ℚ _ _ Qbar _ _ _ _ _ _ (AlgebraicClosure.isAlgebraic ℚ)).toAlgebra⟩
  let B := Module.Free.chooseBasis Qbar ℂ
  let g i : S.Poly Qbar := ∑ m ∈ f.support, monomial m (B.repr (f.coeff m) i)
  have e : f = ∑ i ∈ f.support.biUnion fun m => (B.repr (f.coeff m)).support, B i • MvPolynomial.map (algebraMap Qbar ℂ) (g i) := by
    simp only [g, map_sum, smul_sum, map_monomial, smul_monomial]
    refine f.as_sum.trans (.trans (sum_congr rfl fun m k => ?_) sum_comm)
    rw [← map_sum]; congr 1
    exact (B.linearCombination_repr _).symm.trans ((Finsupp.sum_of_support_subset _ (subset_biUnion_of_mem (fun m => (B.repr (f.coeff m)).support) k) _ (by simp)).trans
      (by simp [Algebra.smul_def, mul_comm]))
  rw [e, ideal_eq_map]
  refine sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mem_map_of_mem _ ((S.embedded Qbar).reduce_eq_zero.1 ?_))
  obtain ⟨n, m⟩ : g i * ∏ k, X ⟨k, 0⟩ ∈ (S.ideal Qbar).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    intro v z
    rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
    intro n
    have := h (algebraMap Qbar ℂ ∘ v) ⟨fun k => ⟨0, by simpa using prod_ne_zero_iff.1 ((map_prod ..).symm.trans_ne n) k⟩, (ideal_eq_map S).trans_le (Ideal.map_le_iff_le_comap (K := RingHom.ker _) |>.2 fun p m =>
      (map_eval ..).symm.trans ((congrArg _ (z p m)).trans (map_zero _)))⟩
    simp only [eval_eq, Function.comp, ← map_pow, ← map_prod, mul_comm (f.coeff _), ← Algebra.smul_def] at this
    simpa [g, eval_monomial, Finsupp.prod, mul_comm] using congr(B.repr $this i)
  have := Jets.reduced (S.var Qbar)
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (Submonoid.prod_mem (t := univ) _ fun k _ => Weil.coord_regular (S.embedded Qbar) k 0)).1
    (IsNilpotent.eq_zero ⟨n, by simpa using! (S.embedded Qbar).reduce_eq_zero.2 m⟩)

variable (S) in
@[simps] def _root_.GaussianVarieties.Blocks.locus : Locus S.Var S.ι (S.var ℂ).A where
  block := Sigma.fst
  points := Hodge.locus S
  reduce := (S.embedded ℂ).reduce
  surjective := (S.embedded ℂ).surjective
  reduce_eq_zero := (S.embedded ℂ).reduce_eq_zero.trans mem_ideal_iff
  mem_points := by simp [Hodge.locus, opens, (S.embedded ℂ).reduce_eq_zero]
  smul_mem h n := torus_mem n h

instance : S.locus.Manifold := ⟨fun x => by
  obtain ⟨n, z⟩ := mem_locus.1 x.2.1
  choose ρ an _ h using fun i => exists_retract _ (Function.ne_iff.2 (n i)) (z i)
  have b i : AnalyticAt ℂ (fun (p : AmbientAffineSpace S) j => p ⟨i, j⟩) x := .pi fun _ => analyticAt_pi_iff.1 analyticAt_id _
  have a : AnalyticAt ℂ (fun (p : AmbientAffineSpace S) (s : S.Var) => ρ s.1 (p ⟨s.1, ·⟩) s.2) x := .pi fun s => analyticAt_pi_iff.1 ((an s.1).comp (b s.1)) s.2
  refine ⟨_, a, ?_⟩
  filter_upwards [eventually_all.2 fun i => (b i).continuousAt.eventually (h i),
    a.continuousAt.eventually_mem (isOpen_opens.mem_nhds fun i => by simpa only [(h i).self_of_nhds.2 (z i)] using n i)] with p h m
  exact ⟨mem_locus.2 ⟨m, (h · |>.1)⟩, fun k => funext fun s => congrFun ((h s.1).2 ((mem_locus.1 k).2 _)) _⟩⟩

theorem exists_curve {x v : AmbientAffineSpace S} (m : x ∈ locus S) (t : v ∈ tangent S x) : ∃ c : ℝ → AmbientAffineSpace S, c 0 = x ∧ HasDerivAt c v 0 ∧ ∀ᶠ s in 𝓝 0, c s ∈ locus S := by
  obtain ⟨n, z⟩ := mem_tangent.1 ⟨m, t⟩
  choose ρ an d h using fun i => exists_retract _ (Function.ne_iff.2 (n i)) (z i · · |>.1)
  have l i : HasDerivAt (fun t : ℝ => (x ⟨i, ·⟩) + t • (v ⟨i, ·⟩)) (v ⟨i, ·⟩) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (v ⟨i, ·⟩)
  let c (t : ℝ) (s : S.Var) := ρ s.1 ((x ⟨s.1, ·⟩) + t • (v ⟨s.1, ·⟩)) s.2
  have e : c 0 = x := funext fun s => by simp [c, (h s.1).self_of_nhds.2 (z _ · · |>.1)]
  have k : HasDerivAt c v 0 := hasDerivAt_pi.2 fun s => (hasDerivAt_pi.1
    (((an s.1).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (l s.1) (by simp)) s.2).congr_deriv (congrFun (d _ _ (z _ · · |>.2)) _)
  refine ⟨c, e, k, ?_⟩
  filter_upwards [k.continuousAt.eventually_mem (isOpen_opens.mem_nhds (e ▸ n)), eventually_all.2 fun i => ((l i).continuousAt.mono_right (by simp)).eventually (h i)] with t m h
  exact mem_locus.2 ⟨m, (h · |>.1)⟩

theorem _root_.Arakelov.Hodge.Smooth.locus {f : AmbientAffineSpace S → ℂ} (h : Hodge.Smooth f) : S.locus.Smooth f :=
  ⟨fun ⟨t, one, e⟩ => e ▸ h.invariant (t := t) (fun i e => by simpa [e] using one i) _, fun x => (h.smooth x.2.1).of_le ENat.LEInfty.out⟩

theorem Nice.locus {u : AmbientAffineSpace S → ℝ} (h : Nice u) : S.locus.Smooth u := (Smooth.locus h).comp fun _ => Complex.reCLM.contDiff.contDiffAt

def pot (D : MetrisedLineBundle S.Var S.ι) : AmbientAffineSpace S → ℝ := D.2 + ∑ i, (D.1 i : ℝ) • fun x => Real.log (∑ j, ‖x ⟨i, j⟩‖ ^ 2) / 2

@[simp] theorem potential_zero₂ (u : AmbientAffineSpace S → ℝ) : pot (0, u) = u := by simp [pot]

theorem square_blocks (x : AmbientAffineSpace S) (i) : S.locus.square x i = ∑ j, ‖x ⟨i, j⟩‖ ^ 2 := by
  rw [Locus.square, sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single i] <;> simp +contextual

variable {D : MetrisedLineBundle S.Var S.ι} {x : AmbientAffineSpace S}

theorem square_blocks_pos (m : x ∈ locus S) (i) : 0 < ∑ j, ‖x ⟨i, j⟩‖ ^ 2 := square_blocks x i ▸ square_pos.2 ((S.locus.mem_points.1 m).1 i)

theorem Nice.pot (h : Nice D.2) (m : x ∈ Hodge.locus S) : ContDiffAt ℝ ∞ (pot D) x := (h.smooth m).add <| by
  rw [sum_fn]
  exact .sum fun i _ => contDiffAt_const.mul (.div_const (.log (.sum fun _ _ => .norm_sq ℂ (contDiffAt_apply ..)) (square_blocks_pos m i).ne') _)

theorem Nice.potential (h : Nice D.2) (m : x ∈ Hodge.locus S) : S.locus.potential D x = Current.pot D x := by
  have p := square_blocks_pos m
  refine congrArg₂ _ (Complex.ofReal_injective (Hodge.Smooth.invariant h (t := fun i => ((√(S.locus.square x i))⁻¹ : ℝ)) (fun i => ?_) x)) (by simp [square_blocks, Real.log_sqrt (p _).le])
  simpa only [square_blocks, Complex.ofReal_ne_zero] using inv_ne_zero (Real.sqrt_pos.2 (p i)).ne'

variable {E : Type} [Plane E] {φ : E → AmbientAffineSpace S} {z : E}

open Hodge.Ext in
theorem eq_zero_of_pair {a : Ext E} (h : ∀ l, pair l a = 0) : a = 0 := by
  let b := Module.finBasis ℝ E
  suffices ∀ s, Ext.map (∑ i ∈ s, (b.coord i).toContinuousLinearMap.smulRight (b i)) a = 0 by
    rw [← this univ, show ∑ i, _ = ContinuousLinearMap.id ℝ E by ext; simp, Ext.map_id]
  intro s
  induction s using Finset.cons_induction generalizing a with
  | empty => simp [map_zero_eq, ← pair_nil, h]
  | cons i s _ ih =>
    have e (w : E →L[ℝ] ℝ) v L (a : Ext E) : Ext.map (w.smulRight v + L) a = Ext.map L a + ι (Complex.ofRealCLM.comp w) * Ext.map L (contract v a) := by
      induction a with
      | one => simp
      | add _ _ p q => simp [p, q, mul_add]; abel
      | ι_mul u a p =>
        rw [map_mul, p, map_ι, show u.comp _ = u v • Complex.ofRealCLM.comp w + u.comp L by ext; simp [mul_comm]]
        simp [mul_add, add_mul, mul_sub, ← mul_assoc, ι_swap (u.comp L)]; abel
    rw [sum_cons, e, ih h, ih (h <| b i :: ·)]; simp

structure Chart (φ : E → AmbientAffineSpace S) (z : E) : Prop where
  analytic : AnalyticAt ℂ φ z
  near : ∀ᶠ y in 𝓝 z, φ y ∈ locus S

namespace Chart
variable (h : Chart φ z)
include h

theorem mem : φ z ∈ locus S := h.near.self_of_nhds

theorem eventually : ∀ᶠ y in 𝓝 z, Chart φ y := (h.analytic.eventually_analyticAt.and h.near.eventually_nhds).mono fun _ h => ⟨h.1, h.2⟩

theorem smooth : ContDiffAt ℝ ∞ φ z := h.analytic.contDiffAt.restrict_scalars ℝ

theorem pull_eq {α β} (e : res α = res β) : pull φ α z = pull φ β z := sub_eq_zero.1 <| eq_zero_of_pair fun l => by
  simp only [map_sub, pull_apply, Ext.pair_map, sub_eq_zero]
  refine res_eq.1 e _ h.mem _ (List.forall_mem_map.2 fun v _ f m => ?_)
  have := (fderiv_comp z ((contDiff_eval f).differentiable (by simp) _) h.analytic.differentiableAt).symm.trans (EventuallyEq.fderiv_eq (f := 0) (h.near.mono fun _ k => k.2 f m))
  simpa [h.analytic.differentiableAt.fderiv_restrictScalars ℝ] using congr($this v)

theorem pull_fn_mul_exp_theta {f u} (s : ContDiffAt ℝ ∞ u (φ z)) : pull φ (fn f * expo (theta u)) z = f (φ z) • expo (theta (u ∘ φ)) z := by
  rw [nilpotentExp_eq (pow_eq_zero_of_le (le_max_left _ (Module.finrank ℂ (Ext E))) theta_pow), nilpotentExp_eq (a := theta (u ∘ φ)) (pow_eq_zero_of_le (le_max_right (Module.finrank ℂ (Ext (AmbientAffineSpace S))) _) theta_pow)]
  simp [pull_theta h.analytic s, fn_apply]

end Chart

theorem cancels_of {κ : Type} [Fintype κ] {c : κ → ℂ} {D : κ → MetrisedLineBundle S.Var S.ι} (nice : ∀ k, Nice (D k).2) {x : S.locus.sphere}
    (h : ∀ n (φ : (Fin n → ℂ) → _), Chart φ 0 → φ 0 = x.1 → ∑ k, c k • expo (theta (pot (D k) ∘ φ)) 0 = 0) : Cancels x c D := fun n _ φ an e m => by
  obtain ⟨l, t, ne, det⟩ := exists_det n
  have k := Chart.mk an m
  refine mul_right_cancel₀ ne (.trans ?_ (congr(Ext.pair l $(h n φ k e)).trans (by simp)))
  rw [sum_mul, map_sum]; congr! 1 with j
  rw [map_smul, det _ _ (((nice j).pot k.mem).comp _ k.smooth), hess_congr (u := S.locus.potential (D j) ∘ φ) (w := pot (D j) ∘ φ) (m.mono fun _ => (nice j).potential), mul_assoc]; rfl

end Arakelov.Current
