import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.ExteriorDerivative
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace Arakelov.Hodge
open Ext Finset
variable {E : Type} [Plane E] {m n : ℕ} {a b : Ext E}

theorem pair_ι_mul (w) (v : Fin (n + 1) → E) : pair (.ofFn v) (ι w * a) = ∑ i, (-1) ^ i.1 * (w (v i) * pair (.ofFn (i.removeNth v)) a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, pair_cons, contract_ι_mul, map_sub, ih, Fin.sum_univ_succ (n := n + 1), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp [Fin.removeNth, Fin.tail]
    · simp [pow_succ, Fin.removeNth]; rfl

theorem exists_alternating (a : Ext E) (n) : ∃ f : E [⋀^Fin n]→L[ℝ] ℂ, ∀ v, f v = pair (.ofFn v) a := by
  obtain _ | n := n
  · exact ⟨.constOfIsEmpty _ _ _ (const a), by simp⟩
  induction a generalizing n with
  | one => exact ⟨0, by simp⟩
  | add _ _ a b => exact let ⟨f, a⟩ := a n; let ⟨g, b⟩ := b n; ⟨f + g, fun v => by rw [map_add, ← a, ← b]; rfl⟩
  | ι_mul w a ih =>
    obtain ⟨f, h⟩ : ∃ f : E [⋀^Fin n]→L[ℝ] ℂ, ∀ v, f v = pair (.ofFn v) a := n.casesOn ⟨.constOfIsEmpty _ (ι := Fin 0) _ (const a), by simp⟩ ih
    exact ⟨.alternatizeUncurryFin (w.smulRight f), fun v => by rw [pair_ι_mul]; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, h]⟩

def toAlt (n) : Ext E →ₗ[ℂ] E [⋀^Fin n]→L[ℝ] ℂ where
  toFun a := (exists_alternating a n).choose
  map_add' _ _ := by ext; simp only [(exists_alternating _ n).choose_spec, ContinuousAlternatingMap.add_apply]; exact map_add ..
  map_smul' _ _ := by ext; simp only [(exists_alternating _ n).choose_spec, ContinuousAlternatingMap.smul_apply]; exact map_smul ..

@[simp] theorem toAlt_apply (v) : toAlt n a v = pair (.ofFn v) a := (exists_alternating a n).choose_spec v

theorem pair_d {α : E → Ext E} {x} (h : DifferentiableAt ℝ α x) (v : Fin (n + 1) → E) :
    pair (.ofFn v) (d α x) = ∑ i, (-1) ^ i.1 * fderiv ℝ (fun y => pair (.ofFn (i.removeNth v)) (α y)) x (v i) := by
  simp only [d, map_sum, pair_ι_mul]
  refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
  have : HasFDerivAt (fun y => pair (.ofFn (i.removeNth v)) (α y)) _ x := ((pair _).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp x h.hasFDerivAt
  rw [← mul_sum, this.fderiv]
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr (v i)]
  simp [coord, -Module.Basis.sum_repr]

variable (E) in
def degree (n : ℕ) : Submodule ℂ (Ext E) := .span ℂ (.range fun w : Fin n → _ => (List.ofFn (ι <| w ·)).prod)

theorem one_degree : 1 ∈ degree E 0 := Submodule.subset_span ⟨0, rfl⟩

theorem ι_mul_degree (w) (h : a ∈ degree E n) : ι w * a ∈ degree E (n + 1) :=
  (Submodule.span_le (p := (degree E _).comap (.mulLeft ℂ (ι w)))).2 (Set.range_subset_iff.2 fun u => Submodule.mem_comap.2 (Submodule.subset_span ⟨Fin.cons w u, by simp⟩)) h

theorem scale_degree (h : a ∈ degree E n) (t : ℝ) : scale t a = (t : ℂ) ^ n • a := by
  refine LinearMap.eqOn_span (f := (scale t).toLinearMap) (g := (t : ℂ) ^ n • .id) (Set.forall_mem_range.2 ?_) h
  clear h; induction n <;> simp_all [scale_ι, pow_succ, mul_smul, -Complex.coe_smul]

theorem pair_prod (w : Fin n → E →L[ℝ] ℂ) (v : Fin n → E) : pair (.ofFn v) (List.ofFn (ι <| w ·)).prod = Matrix.det (.of fun i j => w j (v i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ (f := (ι <| w ·)), List.prod_cons, pair_ι_mul, Matrix.det_succ_column_zero]; simp only [ih, mul_assoc]; rfl

theorem pair_mul (h : a ∈ degree E m) (k : b ∈ degree E n) (v : Fin (m + n) → E) : m.factorial * n.factorial * pair (.ofFn v) (a * b) =
    ∑ s : Equiv.Perm _, s.sign • (pair (.ofFn (v ∘ s ∘ Fin.castAdd n)) a * pair (.ofFn (v ∘ s ∘ Fin.natAdd m)) b) := by
  simp only [Units.smul_def, zsmul_eq_mul]
  induction h, k using Submodule.span_induction₂ with
  | mem_mem _ _ h k =>
    obtain ⟨w, rfl⟩ := h
    obtain ⟨u, rfl⟩ := k
    rw [show _ * (List.ofFn (ι <| u ·)).prod = (List.ofFn (ι <| Fin.append w u ·)).prod by simp [List.ofFn_add, show Fin.castLE _ = Fin.castAdd (n := m) n from rfl]]
    simp only [pair_prod, Matrix.det_apply', sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [Matrix.of_apply, mul_sum (s := (univ : Finset (_ × _)))]
    symm
    rw [sum_comm, sum_eq_card_nsmul (b := ∑ s : Equiv.Perm _, ((s.sign : ℤ) : ℂ) * ∏ i, Fin.append w u i (v (s i)))]
    · simp [Fintype.card_perm]
    refine fun t _ => Fintype.sum_equiv (.mulRight (finSumFinEquiv.permCongr (t.1.sumCongr t.2))) _ _ fun s => ?_
    simp [Fin.prod_univ_add]; ring
  | add_left _ _ _ _ _ _ a b | add_right _ _ _ _ _ _ a b => simp only [add_mul, mul_add, map_add, a, b, sum_add_distrib]
  | smul_left c _ _ _ _ a | smul_right c _ _ _ _ a =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, a, smul_sum]
  | _ => simp

end Arakelov.Hodge
