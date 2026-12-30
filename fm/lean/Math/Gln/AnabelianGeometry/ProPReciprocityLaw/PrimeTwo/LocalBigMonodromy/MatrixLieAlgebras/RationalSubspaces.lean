import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.MatrixLieAlgebras.SubfieldComponents

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Dichotomy
open Matrix Submodule

variable {F E n : Type} [Field F] [Field E] [Algebra F E]

def ofPairs : (n × n → E) →ₗ[E] Matrix n n E := ⟨⟨fun c => of fun i j => c (i, j), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem ofPairs_apply (c : n × n → E) (i j : n) : ofPairs c i j = c (i, j) := rfl

variable [Fintype n] [DecidableEq n] (R : (Matrix n n E)ˣ) (l : E →ₗ[F] F)

def lift : Matrix n n F →ₐ[F] Matrix n n E :=
  (MulSemiringAction.toAlgHom F _ (ConjAct.toConjAct R)).comp (Algebra.ofId F E).mapMatrix

theorem lift_apply (y : Matrix n n F) : lift R y = R.val * y.map (algebraMap F E) * R⁻¹.val := rfl

@[simp] theorem trace_lift (y : Matrix n n F) : (lift R y).trace = algebraMap F E y.trace := by
  rw [lift_apply, trace_units_conj, AddMonoidHom.map_trace]

def component : Matrix n n E →ₗ[F] Matrix n n F := l.mapMatrix ∘ₗ .mulLeftRight F (R⁻¹.val, R.val)

@[simp] theorem component_smul_lift (c : E) (y : Matrix n n F) : component R l (c • lift R y) = l c • y := by
  have : R⁻¹.val * (c • lift R y) * R.val = c • y.map (algebraMap F E) := by simp [lift_apply, mul_assoc]
  refine (congrArg l.mapMatrix this).trans (Matrix.ext fun i j => ?_)
  simp [mul_comm c, mul_comm (l c), ← Algebra.smul_def (A := E)]

variable (F) in
theorem mem_of_component_mem (W : Submodule E (Matrix n n E)) {x : Matrix n n E}
    (h : ∀ l : E →ₗ[F] F, lift R (component R l x) ∈ W) : x ∈ W := by
  have : R.val * (R⁻¹.val * x * R.val) * R⁻¹.val ∈ W := mem_of_components_mem F
    (W.comap (.mulLeftRight E (R.val, R⁻¹.val) ∘ₗ ofPairs)) (fun k => (R⁻¹.val * x * R.val) k.1 k.2) h
  simpa [mul_assoc] using this

variable (F) in
theorem span_range_lift : span E (Set.range (lift (F := F) R)) = ⊤ :=
  top_unique fun _ _ => mem_of_component_mem F R _ fun _ => subset_span ⟨_, rfl⟩

variable (F) in
@[elab_as_elim]
theorem induction_lift {P : Matrix n n E → Prop} (x : Matrix n n E) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : E) (y : Matrix n n F), P (c • lift R y)) : P x :=
  closure_induction (R := E) (s := Set.range (lift (F := F) R)) (p := fun x _ => P x) (by simpa using smul 0 0)
    (fun x y _ _ => add x y) (fun c _ ⟨y, e⟩ => e ▸ smul c y) ((span_range_lift F R).ge mem_top)

theorem component_mul_lift (x : Matrix n n E) (y : Matrix n n F) :
    component R l (x * lift R y) = component R l x * y :=
  induction_lift F R x (by simp +contextual [add_mul]) (by simp [← map_mul])

theorem component_lift_mul (x : Matrix n n E) (y : Matrix n n F) :
    component R l (lift R y * x) = y * component R l x :=
  induction_lift F R x (by simp +contextual [mul_add]) (by simp [← map_mul])

theorem trace_component (x : Matrix n n E) : (component R l x).trace = l x.trace :=
  induction_lift F R x (by simp +contextual) fun c y => by
    simp [mul_comm c, mul_comm (l c), ← Algebra.smul_def (A := E)]

variable (F) in
def IsRational (W : Submodule E (Matrix n n E)) : Prop := ∀ l : E →ₗ[F] F, ∀ x ∈ W, lift R (component R l x) ∈ W

variable {R} {W : Submodule E (Matrix n n E)}

theorem IsRational.le (hW : IsRational F R W) (W' : Submodule E (Matrix n n E))
    (h : ∀ y : Matrix n n F, lift R y ∈ W → lift R y ∈ W') : W ≤ W' :=
  fun x hx => mem_of_component_mem F R W' fun l => h _ (hW l x hx)

theorem IsRational.adjoin (hW : IsRational F R W) :
    IsRational F R (Algebra.adjoin E (W : Set (Matrix n n E))).toSubmodule := by
  let Q := (Algebra.adjoin E (W : Set (Matrix n n E))).toSubmonoid ⊓ MonoidHom.mrange (lift (F := F) R)
  intro l x hx
  have le : W ≤ span E (Q : Set (Matrix n n E)) := hW.le _ fun y hy => subset_span ⟨Algebra.subset_adjoin hy, y, rfl⟩
  replace hx : x ∈ (Algebra.adjoin E (Q : Set (Matrix n n E))).toSubmodule :=
    ((Algebra.adjoin_mono (SetLike.coe_subset_coe.2 le)).trans (Algebra.adjoin_span E).le) hx
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
  induction hx using closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul_mem c x hx =>
    obtain ⟨hx, y, rfl⟩ := hx
    rw [component_smul_lift, map_smul]
    exact smul_of_tower_mem _ _ hx

end MainClauses.AnabelianReciprocity.ProP.Two.Dichotomy
