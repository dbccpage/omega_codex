import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.KernelConvolution
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

open NumberField Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ComplexOrder Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.RankinSelbergDefinitions Kern Base
open Arcs (ker Bc)
namespace Kern
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def loc (v : Pl k) (c : ℕ → ℂ) : ℕ → AdicGeneralLinear v m → ℂ
  | 0 => unit v (KO v m)
  | i + 1 => Arcs.PieriHermiteIntegrals.step (c i / q v ^ (m + 1)) (loc v c i)

lemma mul_residueCardPow_eq_div (v : Pl k) (c : ℂ) : c * Arcs.placeNormNegPow v ((m + 1 : ℝ) : ℂ) = c / q v ^ (m + 1) := by
  rw [Arcs.placeNormNegPow, Complex.cpow_neg, ← Complex.cpow_natCast, div_eq_mul_inv]; push_cast; rfl

lemma units_iff {y : G k m} : y ∈ Grand.Cusp.unitsOff m ∅ ↔ ∀ v, gv v y ∈ KO v m :=
  Grand.Cusp.mem_unitsOff.trans ⟨fun h v => h v (by simp), fun h v _ => h v⟩
end Kern

theorem s_kern (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (heck : SteinbergHeckeEigenfunction k) : St_kern k := by
  intro n hn m h D ε hε
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have hW : {a : GL (Fin m) (EE k) | ‖a.val - 1‖ ≤ ε ∧ ‖a.val.det‖ ^ Module.finrank ℚ k < 2 * Real.exp (-(1 / 2))} ∈ 𝓝 1 := by
    refine Eventually.and ((Units.continuous_val.sub continuous_const).norm.continuousAt.eventually_le_const (by simpa using hε))
      ((Units.continuous_val.matrix_det.norm.pow _).continuousAt.eventually_lt_const ?_)
    have := Real.add_one_lt_exp (x := -(1 / 2)) (by norm_num)
    simp only [Pi.pow_apply, Units.val_one, det_one, norm_one, one_pow]
    linarith
  obtain ⟨V, hV, sub⟩ := pow_nhds (n + 1) _ hW
  obtain ⟨φ, bump, φ1, φ2, φ3⟩ := Arcs.ChainBaseCase.exists_phi hV
  have N i : Nice D.S V (ker (D.a i) φ (m + 1 : ℝ) 0) := nice_ker (by omega) bump (by simp) φ1 φ2 (fun x a b => (φ3 x a b).2)
    (fun v => by rw [D.norm]; split_ifs <;> simp) fun v a => norm_eq_zero.1 (by rw [D.norm, ite_eq_left a])
  have sph v (hv : v ∉ D.S) i (hi : i + 1 < m) : Sph v hi ((Multiset.range i).map (D.a · v)) (loc v (D.a · v) i) :=
    heck v i m hi _ _ ⟨one_ne_zero, fun d e u c => D.sets.2.2.2.2.2 d e u (by rwa [show u = v by simpa using c])⟩ rfl fun _ _ => rfl
  have one v (hv : v ∉ D.S) i (hi : i ≤ n) f (hf : Bc f) (a : Fac v (loc v (D.a · v) i) f) :
      Fac v (loc v (D.a · v) (i + 1)) (op (off D.S) (ker (D.a i) φ (m + 1 : ℝ) 0) f) := by
    obtain ⟨C, -, g⟩ := (N i).good
    refine factor (cont_off D.S) Arcs.s_haar (fun x => (localComponent_off D.S v x).trans (ite_eq_right hv)) (off_jFin D.S hv) (sph v hv i (by omega)).1
      g.continuous hf.1 a (fun x e y => ?_) (sph v hv (i + 1) (by omega)).2.1
    rw [Arcs.DeepLevelComparison.ker_factor _ _ _ _ e, mul_residueCardPow_eq_div]
  have key : ∀ j ≤ n, ∃ κ, Nice D.S (V ^ (j + 1)) κ ∧ ∀ f, Bc f →
      Arcs.ops (fun i v => conj (D.a i v)) φ (m + 1 : ℝ) 0 (j + 1) f = Arcs.act (fun y => conj (κ y)) f ∧
      ∀ v ∉ D.S, Fac v (unit v (KO v m)) f → Fac v (loc v (D.a · v) (j + 1)) (op (off D.S) κ f) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨_, by simpa using N 0, fun f hf => ⟨congrArg (Arcs.act · f) (ker_conj _ φ1), fun v hv => one v hv 0 n.zero_le f hf⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨κ, a, b⟩ := ih (by omega)
      have i := (N (j + 1)).int
      refine ⟨_, pow_succ V (j + 1) ▸ a.cv (N (j + 1)), fun f hf => ⟨?_, fun v hv e => ?_⟩⟩
      · rw [Arcs.ops, Pi.zero_apply, ker_conj _ φ1, (b _ (Arcs.ActionOperators.isBoundedContinuous_act (int_conj i) hf)).1,
          Arcs.KernelSupportBounds.act_act (int_conj a.int) (int_conj i) hf, convolution_conj]
      · rw [operator_convolution (cont_off D.S) a.int i hf]
        exact one v hv _ hj _ (boundedContinuous_kernelOperator (cont_off D.S) a.int hf) ((b f hf).2 v hv e)
  obtain ⟨κ, a, b⟩ := key n le_rfl
  obtain ⟨C, -, g⟩ := a.good
  refine ⟨κ, ⟨g.continuous, a.int, fun x y e => ?_, fun e => ?_, fun t => ?_⟩, fun y hy => ?_, ⟨φ, bump, fun f hf => ?_⟩,
    fun v hv => ⟨_, sph v hv _ h, fun f hf => (b f hf).2 v hv⟩⟩
  · exact a.bi x (units_iff.2 (near_one.1 e).2) (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 e.1))) y
  · simpa [e] using a.pos.2
  · simpa only [detPos_eq] using g.compact t
  · obtain ⟨i, c, d⟩ := a.supp y hy
    refine ⟨(sub c).1, fun v j l => GaussianFoundations.Ideles.mem_integral.1 (i j l) v, d, fun e => ?_⟩
    have u := unit_of_deg i (sub c).2 (detPos_eq y ▸ (neg_le_abs _).trans e)
    exact ⟨near_one.2 ⟨(sub c).1, units_iff.1 u⟩, (Complex.norm_of_nonneg' (a.pos.1 y u)).symm⟩
  · simpa using (b f hf).1

end GeneralLinearForms.Steinberg
