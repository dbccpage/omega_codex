import Gln.ArtinConjecture.AllFields.SphereSpectrum.StableLifts
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open CategoryTheory
open scoped TensorProduct DirectSum
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch

structure DGModule (R : Type) [CommRing R] where
  of ::
  {M : Type}
  [grp : AddCommGroup M]
  [mod : Module R M]
  [dg : DifferentialGrading M]
  isDG : IsDifferentialGraded R M

attribute [instance] DGModule.grp DGModule.mod DGModule.dg

section
variable {R B I J : Type} [CommRing R] [Monoid B] [SmallCategory I] [SmallCategory J]

instance : CoeSort (DGModule R) Type := ⟨fun X => X.M⟩

def DGModule.D (M : DGModule R) : M →ₗ[R] M := { (d : M →+ M) with map_smul' := M.isDG.d_smul }

@[simp] theorem DGModule.D_apply (M : DGModule R) (x : M) : M.D x = d x := rfl

theorem DGModule.deg_D (M : DGModule R) : Deg (-1) M.D := fun _ _ => M.isDG.d_mem

variable (R J) in
structure LinearComplexDiagram where
  obj : J → DGModule R
  map : ∀ {i j}, (i ⟶ j) → obj i →ₗ[R] obj j
  isHom : ∀ {i j} (φ : i ⟶ j), IsHom 0 (map φ)
  map_id : ∀ j x, map (𝟙 j) x = x
  map_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) x, map (φ ≫ ψ) x = map ψ (map φ x)

abbrev LinearComplexDiagram.comap (X : LinearComplexDiagram R J) (u : I ⥤ J) : LinearComplexDiagram R I where
  obj i := X.obj (u.obj i)
  map φ := X.map (u.map φ)
  isHom _ := X.isHom _
  map_id _ _ := by rw [u.map_id, X.map_id]
  map_comp _ _ _ := by rw [u.map_comp, X.map_comp]

abbrev LinearComplexDiagram.cx (X : LinearComplexDiagram R J) (p : ℕ) [Algebra (ZMod p) R] (β : B →* R) : Cx p (J × SingleObj B) :=
  letI (j : J) : Module (ZMod p) (X.obj j) := .compHom _ (algebraMap (ZMod p) R)
  { M j := X.obj j.1
    isDG j := let h := (X.obj j.1).isDG
      ⟨fun r => h.d_smul (algebraMap _ R r), fun r => h.smul_mem (algebraMap _ R r), h.dd, h.d_mem, h.internal, h.neg⟩
    map φ := .mk' (fun x => β φ.2 • X.map φ.1 x) fun _ _ => by simp
    isHom φ := (X.isHom φ.1).smul (X.obj _).isDG _
    map_id j x := by
      change β 1 • X.map (𝟙 _) x = x
      rw [map_one, one_smul, X.map_id]
    map_comp φ ψ x := by
      have h (a b : B) : β (a * b) • X.map (φ.1 ≫ ψ.1) x = β a • X.map ψ.1 (β b • X.map φ.1 x) := by
        rw [map_mul, mul_smul, X.map_comp, map_smul]
      exact h ψ.2 φ.2 }

variable {κ V V' : Type} [CommRing κ] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module κ V'] (ξ : R →+* κ)

variable (V) in
def Base : ModuleCat.{0} κ := letI := ξ.toAlgebra; .of κ (κ ⊗[R] V)

def Base.mk : V →ₛₗ[ξ] Base V ξ :=
  letI := ξ.toAlgebra
  { toFun v := (1 : κ) ⊗ₜ[R] v
    map_add' := TensorProduct.tmul_add _
    map_smul' r v := (TensorProduct.tmul_smul (R := R) r (1 : κ) v).trans (algebraMap_smul κ r _).symm }

variable {ξ}

theorem Base.exists_lift (f : V →ₛₗ[ξ] V') : ∃ g : Base V ξ →ₗ[κ] V', ∀ v, g (mk ξ v) = f v := by
  let _ := ξ.toAlgebra
  let _ : Module R V' := .compHom _ ξ
  have : IsScalarTower R κ V' := .of_algebraMap_smul fun _ _ => rfl
  exact ⟨LinearMap.liftBaseChange κ (⟨f.toAddHom, f.map_smulₛₗ⟩ : V →ₗ[R] V'), fun v => one_smul κ (f v)⟩

theorem Base.induct {P : Base V ξ → Prop} (of : ∀ (c : κ) v, P (c • mk ξ v)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  let _ := ξ.toAlgebra
  refine TensorProduct.induction_on (R := R) (M := κ) (N := V) (motive := P) x ?_ (fun c v => ?_) add
  · have := of 0 0; rwa [zero_smul] at this
  · exact cast (congrArg P (congrArg (· ⊗ₜ[R] v) (mul_one c))) (of c v)
end

variable {ι κ J V : Type} {A : ι → Type} [∀ i, CommRing (A i)] [CommRing κ] [SmallCategory J] [AddCommGroup V] [Module κ V]
  (ξ : (∀ i, A i) →+* κ) (M : ∀ i, DGModule (A i)) {N : ∀ i, DGModule (A i)}

def Patched : Type := ⨁ n : ℤ, Base (∀ i, (M i).isDG.piece n) ξ

instance : AddCommGroup (Patched ξ M) := inferInstanceAs (AddCommGroup (⨁ n : ℤ, Base (∀ i, (M i).isDG.piece n) ξ))
instance : Module κ (Patched ξ M) := inferInstanceAs (Module κ (⨁ n : ℤ, Base (∀ i, (M i).isDG.piece n) ξ))

namespace pat

def incl (n : ℤ) : Base (∀ i, (M i).isDG.piece n) ξ →ₗ[κ] Patched ξ M := DirectSum.lof κ ℤ (fun n => Base (∀ i, (M i).isDG.piece n) ξ) n

def parts (n : ℤ) : (∀ i, M i) →ₗ[∀ i, A i] ∀ i, (M i).isDG.piece n where
  toFun x i := ⟨(M i).isDG.part n (x i), (M i).isDG.part_mem n _⟩
  map_add' _ _ := funext fun _ => Subtype.ext (map_add _ _ _)
  map_smul' _ _ := funext fun i => Subtype.ext (((M i).isDG.part n).map_smul _ _)

def mk (n : ℤ) : (∀ i, M i) →ₛₗ[ξ] Patched ξ M := (incl ξ M n).comp ((Base.mk ξ).comp (parts M n))

variable {ξ M}

theorem mk_coe {n} (x : ∀ i, (M i).isDG.piece n) : mk ξ M n (fun i => x i) = incl ξ M n (Base.mk ξ x) :=
  congrArg (fun y => incl ξ M n (Base.mk ξ y)) (funext fun i => Subtype.ext ((M i).isDG.part_self (x i).2))

theorem mk_part (n) (x : ∀ i, M i) : mk ξ M n (fun i => (M i).isDG.part n (x i)) = mk ξ M n x := mk_coe (parts M n x)

theorem induct_incl {n} {P : Patched ξ M → Prop} (of : ∀ (c : κ) (x : ∀ i, M i), (∀ i, x i ∈ DifferentialGrading.X n) → P (c • mk ξ M n x))
    (add : ∀ x y, P x → P y → P (x + y)) (x) : P (incl ξ M n x) := by
  induction x using Base.induct with
  | of c v => rw [map_smul, ← mk_coe]; exact of c _ fun i => (v i).2
  | add x y a b => rw [map_add]; exact add _ _ a b

@[elab_as_elim] theorem induct {P : Patched ξ M → Prop} (of : ∀ n (c : κ) (x : ∀ i, M i), (∀ i, x i ∈ DifferentialGrading.X n) → P (c • mk ξ M n x))
    (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  DirectSum.induction_on (β := fun n => Base (∀ i, (M i).isDG.piece n) ξ) (motive := P) x
    (by have := of 0 0 0 (fun _ => zero_mem _); rwa [zero_smul] at this) (fun n => induct_incl (of n) add) add

theorem ext {f g : Patched ξ M →ₗ[κ] V} (h : ∀ n (x : ∀ i, M i), (∀ i, x i ∈ DifferentialGrading.X n) → f (mk ξ M n x) = g (mk ξ M n x)) : f = g := by
  ext x
  induction x using induct with
  | of n c x m => rw [map_smul, map_smul, h n x m]
  | add x y a b => rw [map_add, map_add, a, b]

theorem exists_lift (q : ℤ → (∀ i, M i) →ₛₗ[ξ] V) :
    ∃ g : Patched ξ M →ₗ[κ] V, ∀ n (x : ∀ i, M i), (∀ i, x i ∈ DifferentialGrading.X n) → g (mk ξ M n x) = q n x := by
  choose g h using fun n => Base.exists_lift ((q n).comp
    (⟨⟨fun x i => x i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (∀ i, (M i).isDG.piece n) →ₗ[∀ i, A i] ∀ i, M i))
  exact ⟨DirectSum.toModule κ ℤ V g, fun n x m => (DirectSum.toModule_lof (φ := g) κ n _).trans
    ((h n _).trans (congrArg (q n) (funext fun i => (M i).isDG.part_self (m i))))⟩

def lift (q : ℤ → (∀ i, M i) →ₛₗ[ξ] V) : Patched ξ M →ₗ[κ] V := (exists_lift q).choose

theorem lift_mk (q : ℤ → (∀ i, M i) →ₛₗ[ξ] V) {n} {x : ∀ i, M i} (m : ∀ i, x i ∈ DifferentialGrading.X n) : lift q (mk ξ M n x) = q n x :=
  (exists_lift q).choose_spec n x m

variable (ξ) in
def map (e : ℤ) (f : ∀ i, M i →ₗ[A i] N i) : Patched ξ M →ₗ[κ] Patched ξ N := lift fun n => (mk ξ N (n + e)).comp
  (⟨⟨fun x i => f i (x i), fun _ _ => funext fun i => (f i).map_add _ _⟩, fun _ _ => funext fun i => (f i).map_smul _ _⟩ :
    (∀ i, M i) →ₗ[∀ i, A i] ∀ i, N i)

theorem map_mk (e : ℤ) (f : ∀ i, M i →ₗ[A i] N i) {n} {x : ∀ i, M i} (m : ∀ i, x i ∈ DifferentialGrading.X n) :
    map ξ e f (mk ξ M n x) = mk ξ N (n + e) fun i => f i (x i) := lift_mk _ m

theorem map_map {P : ∀ i, DGModule (A i)} {e e'} {f : ∀ i, M i →ₗ[A i] N i} (h : ∀ i, Deg e (f i)) (g : ∀ i, N i →ₗ[A i] P i) (x) :
    map ξ e' g (map ξ e f x) = map ξ (e + e') (fun i => g i ∘ₗ f i) x := by
  refine LinearMap.congr_fun (ext (f := map ξ e' g ∘ₗ map ξ e f) fun n x m => ?_) x
  rw [LinearMap.comp_apply, map_mk _ _ m, map_mk _ _ m, map_mk _ _ fun i => h i (m i), add_assoc]; rfl

theorem map_congr {e e'} {f g : ∀ i, M i →ₗ[A i] N i} (k : e = e') (h : ∀ i x, f i x = g i x) (x) : map ξ e f x = map ξ e' g x := by
  rw [k, funext fun i => LinearMap.ext (h i)]

theorem map_eq_smul {f : ∀ i, M i →ₗ[A i] M i} (a : ∀ i, A i) (h : ∀ i x, f i x = a i • x) (x) : map ξ 0 f x = ξ a • x := by
  refine LinearMap.congr_fun (ext (g := ξ a • .id) fun n x m => ?_) x
  simp only [map_mk _ _ m, h, add_zero]
  exact (mk ξ M n).map_smulₛₗ a x

theorem map_eq_self {f : ∀ i, M i →ₗ[A i] M i} (h : ∀ i x, f i x = x) (x) : map ξ 0 f x = x := by
  rw [map_eq_smul 1 (by simpa), map_one, one_smul]

theorem map_add_map (e) (f g : ∀ i, M i →ₗ[A i] N i) (x) : map ξ e f x + map ξ e g x = map ξ e (fun i => f i + g i) x := by
  refine LinearMap.congr_fun (ext (f := map ξ e f + map ξ e g) fun n x m => ?_) x
  simp only [LinearMap.add_apply, map_mk _ _ m, ← map_add]; rfl

theorem map_eq_zero {e} {f : ∀ i, M i →ₗ[A i] N i} (h : ∀ i x, f i x = 0) (x) : map ξ e f x = 0 :=
  add_eq_left.1 ((map_add_map e f f x).trans (map_congr rfl (by simp [h]) x))

instance : DifferentialGrading (Patched ξ M) := ⟨(map ξ (-1) fun i => (M i).D).toAddMonoidHom, fun n => (incl ξ M n).toAddMonoidHom.range⟩

theorem d_eq (x : Patched ξ M) : d x = map ξ (-1) (fun i => (M i).D) x := rfl

theorem d_mk {n} {x : ∀ i, M i} (m : ∀ i, x i ∈ DifferentialGrading.X n) : d (mk ξ M n x) = mk ξ M (n - 1) fun i => d (x i) := map_mk _ _ m

theorem mk_mem (n) (x : ∀ i, M i) : mk ξ M n x ∈ DifferentialGrading.X n := ⟨_, rfl⟩

theorem smul_mem (c : κ) {n} {x : Patched ξ M} : x ∈ DifferentialGrading.X n → c • x ∈ DifferentialGrading.X n := by
  rintro ⟨y, rfl⟩; exact ⟨c • y, (incl ξ M n).map_smul c y⟩

@[elab_as_elim] theorem induct_deg {n} {P : Patched ξ M → Prop} {x} (m : x ∈ DifferentialGrading.X n)
    (of : ∀ (c : κ) (x : ∀ i, M i), (∀ i, x i ∈ DifferentialGrading.X n) → P (c • mk ξ M n x)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨y, rfl⟩ := m; exact induct_incl of add y

theorem deg_map (e) (f : ∀ i, M i →ₗ[A i] N i) : Deg e (map ξ e f) := fun n x m => by
  refine induct_deg m (fun c x m => ?_) fun x y a b => ?_
  · rw [map_smul, map_mk _ _ m]; exact smul_mem c (mk_mem _ _)
  · rw [map_add]; exact add_mem a b

theorem isHom_map {e} {f : ∀ i, M i →ₗ[A i] N i} (h : ∀ i, IsHom e (f i)) : IsHom e (map ξ e f) := ⟨deg_map e f, fun x => by
  rw [d_eq, d_eq, map_map fun i => (h i).deg, map_map fun i => (M i).deg_D]
  exact map_congr (add_comm _ _) (fun i => (h i).comm) x⟩

theorem internal_range {P : ℤ → Type} [∀ n, AddCommGroup (P n)] : DirectSum.IsInternal fun n => (DirectSum.of P n).range := by
  have h (x) : DirectSum.coeAddMonoidHom (fun n => (DirectSum.of P n).range) (DirectSum.map (fun n => (DirectSum.of P n).rangeRestrict) x) = x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n x => simp
    | add x y a b => rw [map_add, map_add, a, b]
  exact ⟨(Function.LeftInverse.rightInverse_of_surjective h
    ((DirectSum.map_surjective _).2 fun _ => AddMonoidHom.rangeRestrict_surjective _)).injective, fun x => ⟨_, h x⟩⟩

variable (ξ M) in
theorem isDifferentialGraded_patched : IsDifferentialGraded κ (Patched ξ M) where
  d_smul := (map ξ (-1) fun i => (M i).D).map_smul
  smul_mem := smul_mem
  dd x := by rw [d_eq, d_eq, map_map fun i => (M i).deg_D]; exact map_eq_zero (fun i => (M i).isDG.dd) x
  d_mem m := deg_map (-1) _ m
  internal := internal_range (P := fun n => Base (∀ i, (M i).isDG.piece n) ξ)
  neg n h := (AddSubgroup.eq_bot_iff_forall _).2 fun x m => by
    refine induct_deg m (fun c x m => ?_) fun x y a b => by rw [a, b, add_zero]
    obtain rfl : x = 0 := funext fun i => by simpa [(M i).isDG.neg n h] using m i
    rw [map_zero, smul_zero]

end pat

abbrev pat : DGModule κ := .of (pat.isDifferentialGraded_patched ξ M)

abbrev LinearComplexDiagram.pat (X : ∀ i, LinearComplexDiagram (A i) J) : LinearComplexDiagram κ J where
  obj j := Pat.pat ξ fun i => (X i).obj j
  map φ := Pat.pat.map ξ 0 fun i => (X i).map φ
  isHom φ := Pat.pat.isHom_map fun i => (X i).isHom φ
  map_id j := Pat.pat.map_eq_self fun i => (X i).map_id j
  map_comp φ ψ x := by
    rw [Pat.pat.map_map fun i => ((X i).isHom φ).deg]
    exact Pat.pat.map_congr rfl (fun i => (X i).map_comp φ ψ) x

end ArtinAllFields.SphereSpectrum.Pat
