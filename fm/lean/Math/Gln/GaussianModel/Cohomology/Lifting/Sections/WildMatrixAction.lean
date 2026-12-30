import Gln.GaussianModel.Cohomology.Lifting.Sections.Defs
import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProductCriterion
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.AbelianCategory

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety TensorProduct Function CategoryTheory Matrix

variable {k : Type} [Field k] {X Y : Variety k} {R S N T ι κ μ : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N]
  [AddCommGroup T] [Module N T] (P : Pairing k S R N) (E : X.Rep R) {F : X.Rep R} (g g' : X.G) {δ : X.G}

abbrev Up := Induced (P.right : R →+* N) (E.Part g)

def toUp : E →ₗ[k] Up P E g :=
  ⟨⟨fun m => Induced.of _ (E.component g m), by simp⟩, fun c m => by simp [LinearMap.map_smul_of_tower]⟩

theorem toUp_act (r : R) (m : E) : toUp P E g (E.act r m) = P.right r • toUp P E g m :=
  ((Induced.of (P.right : R →+* N)).comp (E.component g)).map_smulₛₗ r m

theorem of_eq_toUp (m : E.Part g) : Induced.of (P.right : R →+* N) m = toUp P E g m.val := congrArg _ (Rep.Part.ext (E.proj_of_mem m.2).symm)

theorem toUp_proj (m : E) : toUp P E g (E.proj g m) = toUp P E g m := (of_eq_toUp P E g (E.component g m)).symm

def mul : X.A ⊗[k] S →ₗ[k] E →ₗ[k] Up P E g :=
  lift (.mk₂ k (fun a s => ⟨⟨fun m => P.left s • toUp P E g (a • m), by simp⟩, fun c m => by simp [smul_comm _ c]⟩)
    (by intros; ext; simp [add_smul]) (fun c _ _ => by ext; simp [smul_comm _ c]) (by intros; ext; simp [add_smul]) (by intros; ext; simp))

@[simp] theorem mul_tmul (a s m) : mul P E g (a ⊗ₜ s) m = P.left s • toUp P E g (a • m) := rfl

theorem mul_act (z r m) : mul P E g z (E.act r m) = P.right r • mul P E g z m :=
  z.inductionOn (fun a s => by rw [mul_tmul, mul_tmul, ← (E.act r).map_smul, toUp_act, smul_smul, smul_smul, P.commute]) (by simp +contextual)

theorem smul_mul (a : X.A) (z m) : mul P E g (a • z) m = mul P E g z (a • m) :=
  z.inductionOn (by simp [smul_tmul', smul_smul, mul_comm]) (by simp +contextual)

theorem mul_coeff (s : S) (z m) : mul P E g (1 ⊗ₜ s * z) m = P.left s • mul P E g z m :=
  z.inductionOn (by simp [mul_smul]) (by simp +contextual [mul_add])

def op (z : X.A ⊗[k] S) : Up P E g →ₗ[N] Up P E g' := Induced.lift ⟨⟨fun m => mul P E g' z m.val, by simp⟩, fun r m => mul_act P E g' z r m.val⟩

def act [Fintype κ] (d : Matrix κ ι (X.A ⊗[k] S)) : (κ → Up P E g) →ₗ[N] ι → Up P E g' := .pi fun i => ∑ j, op P E g g' (d j i) ∘ₗ .proj j

def row (z : ι → X.A ⊗[k] S) (m : E) (i : ι) : Up P E g := mul P E g (z i) m

variable {E} (ι) in
def up (f : E ⟶ F) : (ι → Up P E g) →ₗ[N] ι → Up P F g := (Induced.map _ (f.part g)).compLeft ι

variable {P E g g'} {z : X.A ⊗[k] S} {m : E}

theorem op_of_mem (h : m ∈ E.deg g) : op P E g g' z (toUp P E g m) = mul P E g' z m := by
  rw [← of_eq_toUp P E g ⟨m, h⟩]; exact Induced.lift_of ..

theorem op_mul (h : z ∈ X.O.timesDeg S δ) (e : δ + g = g') (c) : op P E g g' z (mul P E g c m) = mul P E g' (c * z) m := by
  subst e
  refine c.inductionOn (fun b t => ?_) (by simp +contextual [add_mul])
  rw [mul_tmul, map_smul, ← toUp_proj, op_of_mem (E.proj_mem ..)]
  refine Mod.times_induction h (fun a ha s => ?_) (by simp +contextual [mul_add])
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_tmul, mul_tmul, map_mul, mul_smul, mul_comm b, mul_smul, ← toUp_proj _ _ _ (a • b • m), E.proj_smul ha,
    add_sub_cancel_left]

@[elab_as_elim] theorem Up.induction [Finite ι] [DecidableEq ι] {p : (ι → Up P E g) → Prop} (x) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : N) x, p x → p (c • x)) (of : ∀ i, ∀ m ∈ E.deg g, p (Pi.single i (toUp P E g m))) : p x :=
  Pi.single_induction p x zero add fun i y => (isInduced_of ..).induction y
    (fun c m => by rw [Pi.single_smul', of_eq_toUp]; exact smul _ _ (of _ _ m.2)) fun _ _ => by rw [Pi.single_add]; exact add _ _

theorem range_le [Finite ι] [DecidableEq ι] {f : (ι → Up P E g) →ₗ[N] T} {A : Submodule N T} (h : ∀ i, ∀ m ∈ E.deg g, f (Pi.single i (toUp P E g m)) ∈ A) :
    f.range ≤ A := by
  rintro _ ⟨x, rfl⟩
  exact Up.induction (p := (· ∈ A.comap f)) x (zero_mem _) (fun _ _ => add_mem) (fun c _ => Submodule.smul_mem _ c) h

theorem Up.ext [Finite ι] [DecidableEq ι] {f f' : (ι → Up P E g) →ₗ[N] T} (h : ∀ i, ∀ m ∈ E.deg g, f (Pi.single i (toUp P E g m)) = f' (Pi.single i (toUp P E g m))) :
    f = f' :=
  sub_eq_zero.1 (LinearMap.range_eq_bot.1 (le_bot_iff.1 (range_le fun i m l => sub_eq_zero.2 (h i m l))))

theorem map_toUp (f : E ⟶ F) (m) : Induced.map _ (f.part g) (toUp P E g m) = toUp P F g (f m) :=
  (Induced.map_of ..).trans (congrArg _ (Rep.Part.ext (Mod.proj_hom f.mod g m).symm))

theorem up_single [DecidableEq ι] (f : E ⟶ F) (i : ι) (m) : up ι P g f (Pi.single i (toUp P E g m)) = Pi.single i (toUp P F g (f m)) :=
  funext fun j => by simp [up, Pi.single_apply, apply_ite (Induced.map _ _), map_toUp]

theorem up_row (f : E ⟶ F) (z : ι → _) (m) : up ι P g f (row P E g z m) = row P F g z (f m) := funext fun i => by
  change Induced.map _ _ (mul P E g (z i) m) = mul P F g (z i) _
  exact (z i).inductionOn (by simp [map_toUp]) (by simp +contextual)

variable [Fintype κ] {d : Matrix κ ι (X.A ⊗[k] S)}

theorem act_single [DecidableEq κ] (j : κ) (h : m ∈ E.deg g) : act P E g g' d (Pi.single j (toUp P E g m)) = row P E g' (d j) m :=
  funext fun i => by simp [act, row, Pi.single_apply, apply_ite (op P E g g' _), op_of_mem h]

theorem act_row (h : ∀ j i, d j i ∈ X.O.timesDeg S δ) (e : δ + g = g') (z) : act P E g g' d (row P E g z m) = row P E g' (z ᵥ* d) m :=
  funext fun i => by simp [act, row, op_mul (h _ _) e, vecMul, dotProduct]

theorem act_up (f : E ⟶ F) : act P F g g' d ∘ₗ up κ P g f = up ι P g' f ∘ₗ act P E g g' d := by
  classical
  exact Up.ext fun j m h => by simp [up_single, act_single j h, act_single j (f.mod.map_mem h), up_row]

theorem up_comp {G : X.Rep R} (f : E ⟶ F) (f' : F ⟶ G) : up κ P g (f ≫ f') = up κ P g f' ∘ₗ up κ P g f := by
  classical
  exact Up.ext (by simp [up_single])

theorem up_surjective {f : E ⟶ F} (h : Surjective (f.part g)) : Surjective (up ι P g f) := (Balanced.map_surjective _ h).comp_left

variable [RegularRing R]

theorem up_injective {f : E ⟶ F} (h : Injective f.hom) : Injective (up ι P g f) := (Balanced.map_injective _ (Rep.part_injective h g)).comp_left

theorem exact_compLeft {A B C : Type} [Zero C] {f : A → B} {f' : B → C} (e : Exact f f') : Exact (f ∘ · : (ι → A) → _) (f' ∘ ·) := fun y => by
  simp only [funext_iff, Function.comp_apply, Pi.zero_apply, e _, Set.mem_range, Classical.skolem]

theorem up_exact (f : E ⟶ F) : Exact (up ι P g (Rep.fromKer f)) (up ι P g f) :=
  exact_compLeft (Balanced.map_exact _ (Rep.part_exact (u := Rep.fromKer f) (Mod.exact_incl f.mod) g))

end GaussianCohomology.Lift.Sections
