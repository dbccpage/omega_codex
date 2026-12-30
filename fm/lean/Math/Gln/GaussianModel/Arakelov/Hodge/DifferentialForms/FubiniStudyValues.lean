import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.AlternatingMaps
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.MeasureFamilies
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties Finset Form
open Ext (ι pair)
open scoped ContDiff
variable {S : Blocks} {x : AmbientAffineSpace S} {a b : Form S} {α : Ambient S} {n : ℕ} {v : Fin n → AmbientAffineSpace S}

def Tangents (x : AmbientAffineSpace S) (v : Fin n → AmbientAffineSpace S) : Prop := x ∈ locus S ∧ ∀ i, v i ∈ tangent S x

def Tangents.value (h : Tangents x v) : Form S →ₗ[ℂ] ℂ :=
  ((null S).restrictScalars ℂ).liftQ (pair (.ofFn v) ∘ₗ .proj x) fun _ m => Ext.mem_null.1 (m x h.1) _ (List.forall_mem_ofFn_iff.2 h.2)

@[simp] theorem Tangents.value_res (h : Tangents x v) : h.value (res α) = pair (.ofFn v) (α x) := rfl

variable (S) in
def ofDegree (n : ℕ) : Submodule ℂ (Form S) := LinearMap.eqLocus (scale 2).toLinearMap ((2 : ℂ) ^ n • .id)

theorem mem_ofDegree : a ∈ ofDegree S n ↔ scale 2 a = (2 : ℂ) ^ n • a := .rfl

theorem res_ofDegree (h : ∀ x ∈ locus S, α x ∈ degree _ n) : res α ∈ ofDegree S n :=
  (res_congr (β := (2 : ℂ) ^ n • α) fun x m => by simpa using! scale_degree (h x m) 2).trans (map_smul ..)

theorem mul_ofDegree {m} (h : a ∈ ofDegree S m) (k : b ∈ ofDegree S n) : a * b ∈ ofDegree S (m + n) := by
  rw [mem_ofDegree] at *; rw [map_mul, h, k, smul_mul_smul_comm, pow_add]

theorem type_le_ofDegree {p q} : type S p q ≤ ofDegree S (p + q) := fun _ h => (mem_type.1 h 2).trans (by rw [map_ofNat, ← pow_add]; rfl)

theorem ext_values (h : a ∈ ofDegree S n) (k : b ∈ ofDegree S n) (e : ∀ x (v : Fin n → _) (t : Tangents x v), t.value a = t.value b) : a = b := by
  induction a; induction b
  refine res_eq.2 fun x m l t => ?_
  obtain rfl | ne := eq_or_ne l.length n
  · exact List.ofFn_get l ▸ e x l.get ⟨m, by simp [t]⟩
  have zero {α} (h : res α ∈ ofDegree S n) : pair l (α x) = 0 := by
    have := (Ext.pair_scale (α x) 2 l).symm.trans (res_eq.1 (h.trans (map_smul res _ α).symm) x m l t)
    exact Or.resolve_left (by simpa using this) fun e : (2 : ℂ) ^ l.length = 2 ^ n => ne (Nat.pow_right_injective le_rfl (by exact_mod_cast e))
  rw [zero h, zero k]

theorem d_ofDegree (h : ∀ x, α x ∈ degree _ n) (s : ∀ x ∈ locus S, DifferentiableAt ℝ α x) : res (d α) ∈ ofDegree S (n + 1) :=
  (res_congr (β := (2 : ℂ) ^ (n + 1) • d α) fun x m => (scale_d (s x m) 2).trans (by
    simp only [scale_degree (h _), ← Pi.smul_def, d_smul]; simp [pow_succ', mul_smul])).trans (map_smul ..)

theorem ι_degree (w : AmbientAffineSpace S →L[ℝ] ℂ) : ι w ∈ degree _ 1 := by simpa using ι_mul_degree w one_degree

theorem pair_ι {E : Type} [Plane E] (w) (v : E) : pair [v] (ι w) = w v := by rw [← mul_one (ι w), Ext.pair_cons, Ext.contract_ι_mul]; simp

theorem pair_d_ι {w : AmbientAffineSpace S → AmbientAffineSpace S →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ w x) (v : Fin 2 → _) :
    pair (.ofFn v) (d (ι <| w ·) x) = fderiv ℝ (w · (v 1)) x (v 0) - fderiv ℝ (w · (v 0)) x (v 1) := by
  rw [pair_d (smooth_ι h).diff]; simp [-Ext.pair_cons, pair_ι, Fin.removeNth, Fin.tail, sub_eq_add_neg]

def herm (i : S.ι) (u v : AmbientAffineSpace S) : ℂ := ∑ j, conj (u ⟨i, j⟩) * v ⟨i, j⟩

def metric (i : S.ι) (x u v : AmbientAffineSpace S) : ℂ := herm i u v / herm i x x - herm i u x * herm i x v / herm i x x ^ 2

theorem conj_herm (i) (u v : AmbientAffineSpace S) : conj (herm i u v) = herm i v u := by simp [herm, mul_comm]

theorem herm_self (i) : herm i x x = square x i := by simp [herm, square, mul_comm]

theorem fubini_spec (i : S.ι) : fubini i ∈ ofDegree S 2 ∧
    ∀ x (v : Fin 2 → _) (t : Tangents x v), t.value (fubini i) = Complex.I / (2 * Real.pi) * (metric i x (v 1) (v 0) - metric i x (v 0) (v 1)) := by
  obtain ⟨B, e⟩ : ∃ B : AmbientAffineSpace S →L[ℝ] AmbientAffineSpace S →L[ℝ] ℂ, ∀ u v, B u v = herm i u v :=
    ⟨∑ j, (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (Complex.conjCLE.toContinuousLinearMap.comp (.proj ⟨i, j⟩)) (.proj ⟨i, j⟩), by simp [herm]⟩
  let φ (x : AmbientAffineSpace S) : ℂ := (Real.log (∑ j, ‖x ⟨i, j⟩‖ ^ 2) / 2 : ℝ)
  have real (x) : ((B x x).re : ℂ) = B x x := by rw [e, herm_self, square_eq, Complex.ofReal_re]
  have nz {x} (m : x ∈ opens S) : B x x ≠ 0 := by rw [e, herm_self]; exact square_ne m i
  have nz' {x} (m : x ∈ opens S) := Complex.ofReal_ne_zero.1 ((real x).trans_ne (nz m))
  have eq : φ = fun x => Complex.ofRealCLM (Real.log (Complex.reCLM (B x x)) * 2⁻¹) := by simp only [e, herm_self, square_eq]; rfl
  have sq (x) := B.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have smooth {x} (m : x ∈ opens S) : ContDiffAt ℝ ∞ φ x := eq ▸ Complex.ofRealCLM.contDiff.comp_contDiffAt x (.mul (.log (by fun_prop) (nz' m)) contDiffAt_const)
  refine ⟨Submodule.smul_mem _ _ (d_ofDegree (fun _ => ι_degree _) fun x m => (smooth_del _ (smooth m.1)).diff), fun x v t => (map_smul ..).trans (congrArg _ ?_)⟩
  have first (v) : (fun x => part .I (fderiv ℝ φ x) v) =ᶠ[𝓝 x] fun x => B v x * (B x x)⁻¹ := (isOpen_opens.eventually_mem t.1.1).mono fun x m => by
    have := (Complex.ofRealCLM.hasFDerivAt.comp x (((Complex.reCLM.hasFDerivAt.comp x (sq x)).log (nz' m)).mul_const 2⁻¹)).congr_of_eventuallyEq (.of_eq eq)
    have l : herm i x (Complex.I • v) = .I * herm i x v := by simp [herm, mul_sum, mul_left_comm]
    simp [this.fderiv, real]
    simp [e, ← conj_herm i x v, ← conj_herm i x (_ • v), l]
    rw [show conj (herm i x v) = (herm i x v).re - .I * (herm i x v).im by simp [Complex.ext_iff]]; ring
  have second (v) : HasFDerivAt (fun x => B v x * (B x x)⁻¹) _ x := (B v).hasFDerivAt.mul ((hasDerivAt_inv (nz t.1.1)).comp_hasFDerivAt (f := fun y => B y y) x (sq x))
  refine (pair_d_ι (w := fun x => part .I (fderiv ℝ φ x))
    (((part (E := AmbientAffineSpace S) .I).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffAt x ((smooth t.1.1).fderiv_right le_rfl)) v).trans ?_
  rw [(first _).fderiv_eq, (first _).fderiv_eq, (second _).fderiv, (second _).fderiv]
  simp [metric, e]; ring

theorem Basic.invariant (h : Basic α) {t} (nz : ∀ i, t i ≠ 0) (c : Fin n → S.ι → ℂ) : pair (.ofFn fun i => torus t (v i + torus (c i) x)) (α (torus t x)) = pair (.ofFn v) (α x) := by
  let L (v : Fin n → AmbientAffineSpace S) : (Fin n → ℂ) →L[ℝ] AmbientAffineSpace S := ∑ i, (Complex.reCLM.comp (.proj i)).smulRight (v i)
  have e (v a) : pair (.ofFn v) a = pair (.ofFn (Pi.single · 1)) (Ext.map (L v) a) := by simp [L, Function.comp_def, Pi.single_apply, apply_ite Complex.re]
  rw [e, e v]; congr 1
  induction h with
  | fn h => simp [fn_apply, h.2 nz]
  | df h => rw [Ext.map_ι, Ext.map_ι]; congr 1; ext; simp [L, h.fderiv_torus nz, h.vertical]
  | add _ _ a b => simp only [Pi.add_apply, map_add (Ext.map _), a, b]
  | mul _ _ a b => simp only [Pi.mul_apply, map_mul, a, b]

end Arakelov.Hodge
