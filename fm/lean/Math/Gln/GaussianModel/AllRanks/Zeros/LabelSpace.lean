import Mathlib

noncomputable section
namespace Grand
open Filter Topology BoundedContinuousFunction
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {r j : ℕ} {C : ℝ}

variable (V r) in
def Jet.space : Submodule ℂ (V → ℂ) where
  carrier := {f | ContDiff ℝ r f ∧ ∃ C, ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C}
  zero_mem' := ⟨contDiff_const, 0, by simp⟩
  add_mem' := fun ⟨a, C, b⟩ ⟨a', C', b'⟩ => ⟨a.add a', C + C', fun j l x => by
    rw [iteratedFDeriv_add (a.of_le (mod_cast l)) (a'.of_le (mod_cast l))]; exact norm_add_le_of_le (b j l x) (b' j l x)⟩
  smul_mem' := fun c _ ⟨a, C, b⟩ => ⟨a.const_smul c, ‖c‖ * C, fun j l x => by
    rw [iteratedFDeriv_const_smul_apply (a.of_le (mod_cast l)).contDiffAt, norm_smul]; gcongr; exact b j l x⟩

def Jet (r : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type := Jet.space V r

namespace Jet
instance instAddCommGroup : AddCommGroup (Jet r V) := inferInstanceAs (AddCommGroup (space V r))
instance : Module ℂ (Jet r V) := inferInstanceAs (Module ℂ (space V r))
instance : FunLike (Jet r V) V ℂ := ⟨Subtype.val, Subtype.val_injective⟩

def mk (f : V → ℂ) (h : ContDiff ℝ r f) (b : ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) : Jet r V := ⟨f, h, C, b⟩

@[simp] theorem coe_mk (f : V → ℂ) (h : ContDiff ℝ r f) (b : ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) : ⇑(mk f h b) = f := rfl
@[ext] theorem ext {f g : Jet r V} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h
@[simp] theorem coe_zero : ⇑(0 : Jet r V) = 0 := rfl
@[simp] theorem coe_add (f g : Jet r V) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : Jet r V) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : Jet r V) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℂ) (f : Jet r V) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem coe_real_smul (c : ℝ) (f : Jet r V) : ⇑(c • f) = c • ⇑f := funext fun _ => Complex.real_smul.symm
@[fun_prop] protected theorem contDiff (f : Jet r V) : ContDiff ℝ r f := f.2.1
@[fun_prop] protected theorem continuous (f : Jet r V) : Continuous f := f.contDiff.continuous

variable (V j) in
def Part : Type := V →ᵇ V [×j]→L[ℝ] ℂ

instance : NormedAddCommGroup (Part V j) := inferInstanceAs (NormedAddCommGroup (V →ᵇ V [×j]→L[ℝ] ℂ))
instance : NormedSpace ℂ (Part V j) := inferInstanceAs (NormedSpace ℂ (V →ᵇ V [×j]→L[ℝ] ℂ))
instance : CompleteSpace (Part V j) := inferInstanceAs (CompleteSpace (V →ᵇ V [×j]→L[ℝ] ℂ))

def Part.val (p : Part V j) : V →ᵇ V [×j]→L[ℝ] ℂ := p

theorem Part.ext {p q : Part V j} (h : ⇑p.val = q.val) : p = q := DFunLike.ext' (f := p.val) h

theorem Part.continuous_val : Continuous (Part.val (V := V) (j := j)) := continuous_id

def jets : Jet r V →ₗ[ℂ] ∀ j : Fin (r + 1), Part V j where
  toFun f j := ofNormedAddCommGroup _ (f.contDiff.continuous_iteratedFDeriv (mod_cast j.is_le)) _ (f.2.2.choose_spec j j.is_le)
  map_add' f g := funext fun j => Part.ext (iteratedFDeriv_add (f.contDiff.of_le (mod_cast j.is_le)) (g.contDiff.of_le (mod_cast j.is_le)))
  map_smul' c f := funext fun j => Part.ext <| funext fun _ => iteratedFDeriv_const_smul_apply (a := c) (f.contDiff.of_le (mod_cast j.is_le)).contDiffAt

theorem coe_jets (f : Jet r V) (j) : ⇑(jets f j).val = iteratedFDeriv ℝ j f := rfl

instance : NormedAddCommGroup (Jet r V) := .induced _ _ (jets (r := r) (V := V)) fun f g h => ext fun x => by
  have : ⇑(jets f ⟨0, r.succ_pos⟩).val = (jets g ⟨0, r.succ_pos⟩).val := by rw [h]
  exact congr($this x 0)
instance : NormedSpace ℂ (Jet r V) := .induced ℂ _ _ (jets (r := r) (V := V))

theorem le_norm (f : Jet r V) (l : j ≤ r) (x) : ‖iteratedFDeriv ℝ j f x‖ ≤ ‖f‖ :=
  ((jets f ⟨j, by omega⟩).val.norm_coe_le_norm x).trans (norm_le_pi_norm (jets f) _)

theorem norm_le {f : Jet r V} (b : ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) : ‖f‖ ≤ C :=
  (pi_norm_le_iff_of_nonempty (jets f)).2 fun j => (norm_le_of_nonempty (f := (jets f j).val)).2 (b j j.is_le)

theorem norm_apply_le (f : Jet r V) (x) : ‖f x‖ ≤ ‖f‖ := by simpa using f.le_norm r.zero_le x

instance instCompleteSpace : CompleteSpace (Jet r V) := by
  refine (completeSpace_iff_isComplete_range (AddMonoidHomClass.isometry_of_norm (jets (r := r) (V := V)) fun _ => rfl).isUniformInducing).2
    (IsSeqClosed.isClosed fun a p ha hp => ?_).isComplete
  choose f hf using ha
  let q : V → FormalMultilinearSeries ℝ V ℂ := fun x j => if h : j < r + 1 then (p ⟨j, h⟩).val x else 0
  have e (j : Fin (r + 1)) : ⇑(p j).val = (q · j) := funext fun x => by simp only [q, j.2, dite_true]
  have u (j : Fin (r + 1)) : TendstoUniformly (fun i => iteratedFDeriv ℝ j (f i)) (q · j) atTop := by
    simpa only [Function.comp_apply, ← hf, e, coe_jets] using tendsto_iff_tendstoUniformly.1 ((Part.continuous_val.tendsto _).comp (tendsto_pi_nhds.1 hp j))
  have t : HasFTaylorSeriesUpTo r (fun x => (q x 0).curry0) q := by
    refine ⟨fun _ => rfl, fun j h => ?_, fun j h => e ⟨j, Nat.lt_succ_of_le (mod_cast h)⟩ ▸ (p _).val.continuous⟩
    have l : j < r := mod_cast h
    exact hasFDerivAt_of_tendstoUniformly
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) ℂ).isometry.uniformContinuous.comp_tendstoUniformly (u ⟨j + 1, by omega⟩))
      (fun i => (f i).contDiff.ftaylorSeries.fderiv j h) (u ⟨j, by omega⟩).tendsto_at
  have d (j : Fin (r + 1)) (x) := ((congrFun (e j) x).trans (t.eq_iteratedFDeriv (mod_cast j.is_le) x)).symm
  exact ⟨mk (C := ‖p‖) _ t.contDiff fun j l x => (congrArg _ (d ⟨j, by omega⟩ x)).trans_le (((p _).val.norm_coe_le_norm x).trans (norm_le_pi_norm p _)),
    funext fun j => Part.ext (funext (d j))⟩

def eval (x : V) : Jet r V →L[ℂ] ℂ := LinearMap.mkContinuous ⟨⟨(· x), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun f => (f.norm_apply_le x).trans (one_mul _).ge

@[simp] theorem eval_apply (x : V) (f : Jet r V) : eval x f = f x := rfl

theorem comp_le (L : W →L[ℝ] V) (f : Jet r V) (j) (l : j ≤ r) (x) : ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ max 1 ‖L‖ ^ r * ‖f‖ := by
  rw [L.iteratedFDeriv_comp_right f.contDiff x (mod_cast l), mul_comm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans (mul_le_mul (f.le_norm l _) ?_ (by positivity) (by positivity))
  rw [Fin.prod_const]
  exact (pow_le_pow_left₀ (by positivity) (le_max_right ..) j).trans (pow_le_pow_right₀ (le_max_left ..) l)

def comp (L : W →L[ℝ] V) : Jet r V →L[ℂ] Jet r W :=
  LinearMap.mkContinuous ⟨⟨fun f => mk _ (f.contDiff.comp L.contDiff) (comp_le L f), fun _ _ => rfl⟩, fun _ _ => rfl⟩ _ fun f => norm_le (comp_le L f)

@[simp] theorem comp_apply (L : W →L[ℝ] V) (f : Jet r V) (x) : comp L f x = f (L x) := rfl

theorem norm_comp_le (L : W →L[ℝ] V) : ‖comp (r := r) L‖ ≤ max 1 ‖L‖ ^ r := LinearMap.mkContinuous_norm_le _ (by positivity) _

end Grand.Jet
