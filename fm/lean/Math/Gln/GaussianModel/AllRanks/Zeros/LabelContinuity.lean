import Gln.GaussianModel.AllRanks.Zeros.ExactCuts
import Gln.GaussianModel.AllRanks.Zeros.ExplicitClassSpaces
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Slope

noncomputable section
namespace Grand.Zero
open Matrix Limit Tube Label
variable {n d : ℕ} [HasField n] {P ι : Type} [Setting n P] {N : Window} {R : ι → ℝ} {U : Chart n N} {D : P → ℂ}

def value (U : Chart n N) (w : Jet 2 (Mat n)) (p : P) : ℂ := w (of.symm (U.g (chain p)))

theorem isLabel_value (U : Chart n N) (w) : U.IsLabel (value (P := P) U w) :=
  U.isLabel (ofLinearEquiv ℝ).symm.toLinearMap (w := w) fun _ _ => w.contDiff.contDiffAt

theorem bounded_value {N : ι → Window} {U : ∀ i, Chart n (N i)} (h : Chart.IsBounded R U) {w : ι → Jet 2 (Mat n)} (b : Bounded R w) {D : ι → P → ℂ}
    (s : BoundedSupported R (fun i p => (U i).time (chain p)) D) : BoundedSupported R (fun i p => (U i).time (chain p)) fun i p => value (U i) (w i) p * D i p :=
  h.label (ofLinearEquiv ℝ).symm.toLinearMap (w := (w ·)) (fun i _ _ => (w i).contDiff.contDiffAt) b.norm (fun i _ _ _ l => (w i).le_norm l _) s

def labelMap (s : U.Supports D) : Jet 2 (Mat n) →L[ℂ] Class P :=
  let Λ : Jet 2 (Mat n) →ₗ[ℂ] Class P := ⟨⟨fun w => cls fun p => value U w p * D p,
    fun v w => (cls_congr fun _ => add_mul ..).trans (cls_add ((isLabel_value U v).mul s).tame ((isLabel_value U w).mul s).tame)⟩,
    fun c _ => (cls_congr fun _ => mul_assoc ..).trans (cls_const_mul c _)⟩
  ⟨Λ, (bounded_value (R := fun _ : {w : Jet 2 (Mat n) // ‖w‖ ≤ 1} => 0) U.isBounded (.of_le_const 1 (·.2)) s.bounded).tame.cls.elim fun _ b =>
    continuous_of_root_bound Λ.toAddMonoidHom _ (norm_le_of_ball Λ fun w l => b ⟨w, l⟩)⟩

@[simp] theorem labelMap_apply (s : U.Supports D) (w) : labelMap s w = cls fun p => value U w p * D p := rfl

theorem smooth_jet (b : ι → Box n) {w : ι → Jet 2 (Mat n)} (h : Bounded R w) (l : ℂ →L[ℝ] ℝ) : Smooth R b fun i x => l (w i (of.symm x.g)) := by
  let T := Jet.comp (r := 2) (LinearMap.toContinuousLinearMap ((ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ Chart.gLinear (n := n)))
  refine ⟨fun i => l ∘ T (w i), _, (Bounded.const ‖l‖).mul ((Bounded.const ‖T‖).mul h.norm), fun i x _ => ⟨rfl, (l.contDiff.comp (T _).contDiff).contDiffAt, fun k m => ?_⟩⟩
  grw [l.norm_iteratedFDeriv_comp_left (T _).contDiff.contDiffAt (mod_cast m), Jet.le_norm _ m, T.le_opNorm]

theorem isPoly_value {N : ι → Window} {U : ∀ i, Chart n (N i)} (h : Chart.IsBounded R U) {w : ι → Jet 2 (Mat n)} (b : Bounded R w) {F} (s : Smooth R (U · |>.box) F)
    {u v : Fin d → ι → P → ℝ} (t : ∀ a, BoundedTame R (u a)) (x : ∀ a, IsExact R (v a)) (e : ∀ a i p, chain p ∈ (U i).patch → u a i p = v a i p) :
    IsPoly d R fun i => cls (fun p => value (U i) (w i) p * ((U i).E (F i) (chain p) : ℝ)) * ∏ a, cls (u a i) := by
  have k (l : ℂ →L[ℝ] ℝ) : IsExceptional R fun i (p : P) => l (value (U i) (w i) p) * (U i).E (F i) (chain p) := by
    convert IsExceptional.total (P := P) (h.exceptional ((smooth_jet _ b l).mul s)) with i p
    exact ((U i).E_label (fun g => l (w i (of.symm g))) (F i) _).symm.trans ((U i).E_eq_total ..)
  have m (l) := IsPoly.term (k l) t x fun a i p z => e a i p ((U i).mem_patch (right_ne_zero_of_mul z))
  refine ((m Complex.reCLM).add ((m Complex.imCLM).smul (.const Complex.I))).congr fun i => ?_
  rw [(Tame.of_parts (u := fun p => value (U i) (w i) p * ((U i).E (F i) (chain p) : ℝ))
    (by simpa using (k Complex.reCLM).tame.tame i) (by simpa using (k Complex.imCLM).tame.tame i)).cls_parts]
  simp [add_mul]

end Grand.Zero
