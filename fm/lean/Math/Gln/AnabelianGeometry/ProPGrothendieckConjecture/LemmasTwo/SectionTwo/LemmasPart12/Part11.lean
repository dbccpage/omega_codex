import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E)
section
variable {Q Q' : Subgroup P} (ψ : Q →* ℂ_[p]) (θ : ℂ_[p]) (B : Set P)
def crossedHomsVanishingInKernel : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {f | f ∈ ContinuousTwistedCocycles ψ ∧ ∀ y : Q, y.1 ∈ B → ψ y = 1 → f y = 0}
  add_mem' a b := ⟨add_mem a.1 b.1, fun y m o => by simp [a.2 y m o, b.2 y m o]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  smul_mem' c f a := ⟨Submodule.smul_mem _ c a.1, fun y m o => by simp [a.2 y m o]⟩
def crossedHomKernelRestrictions : Submodule ℚ_[p] (ψ.ker → ℂ_[p]) where
  carrier := {l | (∀ y, l y ∈ ℚ_[p]⟮θ⟯) ∧ ∃ f ∈ crossedHomsVanishingInKernel ψ B, l = f ∘ (↑)}
  add_mem' := by
    rintro _ _ ⟨a, f, m, rfl⟩ ⟨a', f', m', rfl⟩
    exact ⟨fun y => add_mem (a y) (a' y), f + f', add_mem m m', rfl⟩
  zero_mem' := ⟨fun _ => zero_mem _, 0, zero_mem _, rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, f, m, rfl⟩
    exact ⟨fun y => IntermediateField.smul_mem _ (a y), algebraMap ℚ_[p] ℂ_[p] c • f, Submodule.smul_mem _ _ m, funext fun y => Algebra.smul_def c (f y.1)⟩
theorem eq_crossedHomKernelRestrictions_union (A : Set P) : ClassesVanishingOn₂ X ψ θ A = crossedHomKernelRestrictions ψ θ (A ∪ ⋃₀ CuspGroups₄ X.S) := Submodule.span_eq (crossedHomKernelRestrictions ψ θ (A ∪ ⋃₀ CuspGroups₄ X.S))
variable {ψ θ B}
theorem k2_cc {f} (m : f ∈ ContinuousTwistedCocycles ψ) (q x : Q) (o : ψ x = 1) : f (q * x * q⁻¹) = ψ q * f x := by
  have c := (IR.mem_Zc_iff_continuous_cocycle.1 m).2
  have a := c (q * x * q⁻¹) q
  have b : ψ (q * x * q⁻¹) = 1 := by rw [map_mul, map_mul, o, mul_one, ← map_mul, mul_inv_cancel, map_one]
  rw [inv_mul_cancel_right, c, b] at a
  linear_combination -a
theorem k2_con (l : crossedHomKernelRestrictions ψ θ B) (q : Q) (x y : ψ.ker) (e : y.1 = q * x.1 * q⁻¹) : l.1 y = ψ q * l.1 x := by
  obtain ⟨l, -, f, m, rfl⟩ := l
  exact (congrArg f e).trans (k2_cc m.1 q x x.2)
theorem k2_hc {ψ' : Q' →* ℂ_[p]} {B'} (τ : Q' →* Q) (ct : Continuous τ) (a : ∀ y, ψ (τ y) = ψ' y) (b : ∀ y : Q', y.1 ∈ B' → (τ y).1 ∈ B) {f} (m : f ∈ crossedHomsVanishingInKernel ψ B) : f ∘ τ ∈ crossedHomsVanishingInKernel ψ' B' :=
  ⟨IR.mem_Zc_iff_continuous_cocycle.2 ⟨(IR.mem_Zc_iff_continuous_cocycle.1 m.1).1.comp ct, fun u v => by simp only [comp, map_mul, (IR.mem_Zc_iff_continuous_cocycle.1 m.1).2, a]⟩, fun y u o => m.2 _ (b y u) ((a y).trans o)⟩
theorem k2_op {ψ' : Q' →* ℂ_[p]} {B'} (τ : Q' →* Q) (ct : Continuous τ) (a : ∀ y, ψ (τ y) = ψ' y) (b : ∀ y : Q', y.1 ∈ B' → (τ y).1 ∈ B) {c} (cl : c ∈ ℚ_[p]⟮θ⟯) :
    ∃ T : crossedHomKernelRestrictions ψ θ B →ₗ[ℚ_[p]] crossedHomKernelRestrictions ψ' θ B', ∀ l (x : ψ.ker) (y : ψ'.ker), x.1 = τ y.1 → (T l).1 y = c * l.1 x := by
  let k : ψ'.ker → ψ.ker := fun y => ⟨τ y.1, (a y.1).trans y.2⟩
  let T : (ψ.ker → ℂ_[p]) →ₗ[ℚ_[p]] ψ'.ker → ℂ_[p] := ⟨⟨fun l y => c * l (k y), fun l l' => funext fun y => mul_add _ _ _⟩, fun r l => funext fun y => mul_smul_comm r c (l (k y))⟩
  refine ⟨T.restrict (p := crossedHomKernelRestrictions ψ θ B) (q := crossedHomKernelRestrictions ψ' θ B') ?_, fun l x y e => ?_⟩
  · rintro _ ⟨v, f, m, rfl⟩
    exact ⟨fun y => mul_mem cl (v _), c • (f ∘ τ), Submodule.smul_mem _ _ (k2_hc τ ct a b m), rfl⟩
  · obtain rfl : x = k y := Subtype.ext e
    rfl
theorem conj_relation_iff_eq_action {e : E} {x y : P} : ActionSendsTo X e x y ↔ y = KernelConj X e x := ⟨fun a => X.inj (a.trans (j_kernelConj X e x).symm), fun a => a ▸ j_kernelConj X e x⟩
theorem k2_ci {e : E} {x y : P} : ActionSendsTo X e⁻¹ y x ↔ ActionSendsTo X e x y := by
  rw [conj_relation_iff_eq_action, conj_relation_iff_eq_action, map_inv]
  exact ⟨fun a => by simp [a], fun a => by simp [a]⟩
theorem k2_cm {e e' : E} {x y z : P} (a : ActionSendsTo X e y z) (b : ActionSendsTo X e' x y) : ActionSendsTo X (e * e') x z := by
  rw [conj_relation_iff_eq_action] at *
  simp [a, b]
theorem conj_relation_of_geometric (q x : P) : ActionSendsTo X (X.j q) x (q * x * q⁻¹) := by simp [ActionSendsTo]
def k2N (A : Set P) : Subgroup E where
  carrier := {e | ActionSetCondition X e A}
  one_mem' x y c := by rw [(conj_relation_iff_eq_action X).1 c]; simp
  mul_mem' {a b} u v x y c := (v x _ ((conj_relation_iff_eq_action X).2 rfl)).trans (u _ y (by rw [conj_relation_iff_eq_action] at *; simpa using c))
  inv_mem' u x y c := (u y x ((k2_ci X).1 c)).symm
variable (ψ) in
def characterStabilizer₅ : Subgroup E where
  carrier := {e | ActionSetCondition X e Q ∧ ∀ x y : Q, ActionSendsTo X e x y → ψ y = ψ x}
  one_mem' := ⟨(k2N X _).one_mem, fun x y c => congrArg ψ (Subtype.ext (by simpa using (conj_relation_iff_eq_action X).1 c))⟩
  mul_mem' {a b} u v := ⟨(k2N X _).mul_mem u.1 v.1, fun x y c => (u.2 ⟨_, (v.1 x _ ((conj_relation_iff_eq_action X).2 rfl)).1 x.2⟩ y (by rw [conj_relation_iff_eq_action] at *; simpa using c)).trans (v.2 x _ ((conj_relation_iff_eq_action X).2 rfl))⟩
  inv_mem' u := ⟨(k2N X _).inv_mem u.1, fun x y c => (u.2 y x ((k2_ci X).1 c)).symm⟩
theorem geometric_mem_characterStabilizer (q : Q) : X.j q ∈ characterStabilizer₅ X ψ := by
  have e : ∀ x y, ActionSendsTo X (X.j q) x y → y = q * x * (q : P)⁻¹ := fun x y c => ((conj_relation_iff_eq_action X).1 c).trans ((conj_relation_iff_eq_action X).1 (conj_relation_of_geometric X q x)).symm
  refine ⟨fun x y c => ?_, fun x y c => ?_⟩
  · rw [e x y c]
    exact ((Q.mul_mem_cancel_right (inv_mem q.2)).trans (Q.mul_mem_cancel_left q.2)).symm
  · rw [show y = q * x * q⁻¹ from Subtype.ext (e x y c), map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
variable {X}
theorem k2_post {e} (m : e ∈ characterStabilizer₅ X ψ) (x : ψ.ker) : ∃ y : ψ.ker, ActionSendsTo X e x.1 y.1 :=
  ⟨⟨⟨_, (m.1 x.1 _ ((conj_relation_iff_eq_action X).2 rfl)).1 x.1.2⟩, (m.2 x.1 _ ((conj_relation_iff_eq_action X).2 rfl)).trans x.2⟩, (conj_relation_iff_eq_action X).2 rfl⟩
theorem k2_pre {e} (m : e ∈ characterStabilizer₅ X ψ) (y : ψ.ker) : ∃ x : ψ.ker, ActionSendsTo X e x.1 y.1 := (k2_post (inv_mem m) y).imp fun _ => (k2_ci X).1
theorem k2_res {e} (m : e ∈ characterStabilizer₅ X ψ) (le : Q' ≤ Q) (a : ActionSetCondition X e Q') : e ∈ characterStabilizer₅ X (ψ.comp (Subgroup.inclusion le)) := ⟨a, fun x y c => m.2 (Subgroup.inclusion le x) (Subgroup.inclusion le y) c⟩
theorem k2_tau [Pf P] [Pf E] {e} (m : e ∈ characterStabilizer₅ X ψ) : ∃ τ : Q →* Q, Continuous τ ∧ (∀ y, ψ (τ y) = ψ y) ∧ ∀ x : Q, ActionSendsTo X e x (τ x) :=
  ⟨((KernelConj X e).toMonoidHom.comp Q.subtype).codRestrict Q fun x => (m.1 x _ ((conj_relation_iff_eq_action X).2 rfl)).1 x.2, (continuous_kernelConj_apply X continuous_const continuous_subtype_val).subtype_mk _,
    fun y => m.2 y _ ((conj_relation_iff_eq_action X).2 rfl), fun _ => (conj_relation_iff_eq_action X).2 rfl⟩
variable (X) in
def k2A {V : Submodule ℚ_[p] (ψ.ker → ℂ_[p])} (e : E) (c : ℂ_[p]) (T : End ℚ_[p] V) : Prop := ∀ (l : V) (x y : ψ.ker), ActionSendsTo X e x.1 y.1 → (T l).1 y = c * l.1 x
theorem k2_ex [Pf P] [Pf E] {e} (m : e ∈ characterStabilizer₅ X ψ) (b : ActionSetCondition X e B) {c} (cl : c ∈ ℚ_[p]⟮θ⟯) : ∃ T : End ℚ_[p] (crossedHomKernelRestrictions ψ θ B), k2A X e c T := by
  obtain ⟨τ, t1, t2, t3⟩ := k2_tau (inv_mem m)
  obtain ⟨T, h⟩ := k2_op (θ := θ) (B := B) (B' := B) τ t1 t2 (fun y u => (b _ _ ((k2_ci X).1 (t3 y))).2 u) cl
  exact ⟨T, fun l x y k => h l x y (Subtype.ext (((conj_relation_iff_eq_action X).1 ((k2_ci X).2 k)).trans ((conj_relation_iff_eq_action X).1 (t3 _)).symm))⟩
theorem normalizes_union_cuspGroups [Pf E] (e : E) {A : Set P} (a : ActionSetCondition X e A) : ActionSetCondition X e (A ∪ ⋃₀ CuspGroups₄ X.S) := fun x y c =>
  or_congr (a x y c) ⟨mem_cusp_groups_of_conj X e x y c, mem_cusp_groups_of_conj X e⁻¹ y x ((k2_ci X).2 c)⟩
theorem k2_cmp (le : Q' ≤ Q) {T : End ℚ_[p] (crossedHomKernelRestrictions ψ θ B)} {e c} (q : Q) (a : k2A X (e * X.j q) c T) (l : crossedHomKernelRestrictions ψ θ B) (x y : (ψ.comp (Subgroup.inclusion le)).ker) (k : ActionSendsTo X e x.1 y.1) :
    ψ q * (T l).1 ⟨Subgroup.inclusion le y.1, y.2⟩ = c * l.1 ⟨Subgroup.inclusion le x.1, x.2⟩ := by
  obtain ⟨z, hz⟩ := k2_pre (geometric_mem_characterStabilizer X (ψ := ψ) q) ⟨Subgroup.inclusion le x.1, x.2⟩
  rw [a l z ⟨Subgroup.inclusion le y.1, y.2⟩ (k2_cm X k hz), k2_con l q z ⟨Subgroup.inclusion le x.1, x.2⟩ (Subtype.ext (((conj_relation_iff_eq_action X).1 hz).trans ((conj_relation_iff_eq_action X).1 (conj_relation_of_geometric X q z.1)).symm))]
  ring
end
end ProPGrothendieck.MotivicMarkedExtensions.G
