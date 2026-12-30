import Gln.GaussianModel.Cohomology.Window.Module
import Gln.GaussianModel.Cohomology.Classes.ModuleProduct
import Gln.GaussianModel.Cohomology.Window.Degrees

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct CategoryTheory
variable {k : Type} [Field k]

structure FormMatrixWithCoefficients (X : Variety k) (B : Type) where
  (src tgt : Type)
  [finSrc : Fintype src]
  [finTgt : Fintype tgt]
  ds : src → X.G
  dt : tgt → X.G
  terms : src → tgt → Type
  [finTerms : ∀ i j, Fintype (terms i j)]
  form (i j) : terms i j → X.A
  coef (i j) : terms i j → B
  mem (i j p) : form i j p ∈ X.deg (dt j - ds i)

namespace FormMatrixWithCoefficients
attribute [instance] finSrc finTgt finTerms
variable {X Y Z : Variety k} {Λ B B' ι : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] (u : FormMatrixWithCoefficients X B) (u' : FormMatrixWithCoefficients Y B')
  (V : WindowAlgebraModule k Λ B) {V' : WindowAlgebraModule k Λ B} {g : X.G}

abbrev map (φ : B →ₐ[k] B') : FormMatrixWithCoefficients X B' := { u with coef i j p := φ (u.coef i j p) }

abbrev prod : FormMatrixWithCoefficients (X.prod Y) (B ⊗[k] B') where
  src := u.src × u'.src
  tgt := u.tgt × u'.tgt
  ds i := (u.ds i.1, u'.ds i.2)
  dt j := (u.dt j.1, u'.dt j.2)
  terms i j := u.terms i.1 j.1 × u'.terms i.2 j.2
  form _ _ p := u.form _ _ p.1 ⊗ₜ u'.form _ _ p.2
  coef _ _ p := u.coef _ _ p.1 ⊗ₜ u'.coef _ _ p.2
  mem _ _ _ := Submodule.apply_mem_map₂ _ (u.mem ..) (u'.mem ..)

abbrev free [Finite ι] (d : ι → X.G) : X.Rep Λ := .pi fun i => X.freeOn Λ V (d i)

omit u in
theorem mem_free [Finite ι] {d : ι → X.G} {x : ι → X.A ⊗[k] V} : x ∈ (free V d).deg g ↔ ∀ i, x i ∈ X.O.timesDeg V (g + d i) := Mod.mem_pi

variable {V} in
def along (X : Variety k) (ι : Type) {U U' : Type} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U'] (f : U →ₗ[k] U') :
    (ι → X.A ⊗[k] U) →ₗ[X.A] ι → X.A ⊗[k] U' := (f.baseChange X.A).compLeft ι

theorem along_apply {U U' : Type} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U'] (f : U →ₗ[k] U') (x) (j : ι) :
    along X ι f x j = f.baseChange X.A (x j) := rfl

theorem act_free [Finite ι] (d : ι → X.G) (r : Λ) (x) : (free V d).act r x = along X ι (Algebra.lsmul k k V r) x := rfl

def gen (i : u.src) : V →ₗ[k] u.tgt → X.A ⊗[k] V := .pi fun j => ∑ p, TensorProduct.mk k _ _ (u.form i j p) ∘ₗ (V.act (u.coef i j p)).restrictScalars k

theorem gen_apply (i v j) : u.gen V i v j = ∑ p, u.form i j p ⊗ₜ V.act (u.coef i j p) v := by simp [gen]

theorem gen_prod (V : WindowAlgebraModule k Λ (B ⊗[k] B')) (a b i v j) : Window.outer a b • (u.prod u').gen V i v j =
    ∑ p, ∑ q, ((a * u.form i.1 j.1 p) ⊗ₜ[k] (b * u'.form i.2 j.2 q)) ⊗ₜ[k] V.act (u.coef _ _ p ⊗ₜ u'.coef _ _ q) v := by
  rw [gen_apply, Finset.smul_sum]
  exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg (· ⊗ₜ[k] _) (Window.outer_mul ..))

theorem smul_gen_mem {i} {a : X.A} (ha : a ∈ X.deg (g + u.ds i)) (v) : a • u.gen V i v ∈ (free V u.dt).deg g := (mem_free V).2 fun j => by
  rw [Pi.smul_apply, gen_apply, Finset.smul_sum]
  exact sum_mem fun p _ => Mod.tmul_mem_times (M := X.O) (X.mul_mem ha (u.mem i j p)) _

variable {V} in
theorem along_gen {Λ' : Type} [Ring Λ'] [Algebra k Λ'] {V' : WindowAlgebraModule k Λ' B} {f : V →ₗ[k] V'} (h : ∀ b v, f (V.act b v) = V'.act b (f v)) (i v) :
    along X _ f (u.gen V i v) = u.gen V' i (f v) := by ext; simp [along_apply, gen_apply, h]

def lin : (u.src → X.A ⊗[k] V) →ₗ[X.A] u.tgt → X.A ⊗[k] V := ∑ i, (u.gen V i).liftBaseChange X.A ∘ₗ .proj i

theorem lin_apply (x) : u.lin V x = ∑ i, (u.gen V i).liftBaseChange X.A (x i) := by simp [lin]

theorem gen_mem (i v) : u.gen V i v ∈ (u.lin V).range := by
  classical
  exact ⟨Pi.single i (1 ⊗ₜ v), by rw [lin_apply, Fintype.sum_eq_single i (by simp +contextual)]; simp⟩

variable {u V} in
theorem lin_induction {P : (u.tgt → X.A ⊗[k] V) → Prop} {x} (hx : x ∈ (free V u.ds).deg g) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ i, ∀ a ∈ X.deg (g + u.ds i), ∀ v, P (a • u.gen V i v)) : P (u.lin V x) := by
  rw [lin_apply]
  refine Finset.sum_induction _ P add zero fun i _ => ?_
  exact Mod.times_induction (M := X.O) ((mem_free V).1 hx i) (gen i) fun _ _ a b => by rw [map_add]; exact add _ _ a b

variable {V} in
theorem along_lin {Λ' : Type} [Ring Λ'] [Algebra k Λ'] {V' : WindowAlgebraModule k Λ' B} {f : V →ₗ[k] V'} (h : ∀ b v, f (V.act b v) = V'.act b (f v)) (x) :
    along X _ f (u.lin V x) = u.lin V' (along X _ f x) := by
  simp only [lin_apply, map_sum, along_apply]
  exact Finset.sum_congr rfl fun i _ => (x i).inductionOn (by simp [u.along_gen h]) (by simp +contextual)

abbrev hom : free V u.ds ⟶ free V u.dt :=
  ⟨⟨u.lin V, fun hx => lin_induction hx (zero_mem _) (fun _ _ => add_mem) fun _ _ => u.smul_gen_mem V⟩,
    fun r x => (u.along_lin (f := Algebra.lsmul k k V r) (by simp) x).symm⟩

abbrev rep : X.Rep Λ := Rep.image (u.hom V)

def elt (i : u.src) : V →ₗ[k] u.rep V := (u.gen V i).codRestrict ((u.lin V).range.restrictScalars k) (u.gen_mem V i)

@[simp] theorem val_element_eq_gen (i v) : (u.elt V i v).1 = u.gen V i v := rfl

theorem smul_element_mem_deg {i} {a : X.A} (ha : a ∈ X.deg (g + u.ds i)) (v) : a • u.elt V i v ∈ (u.rep V).deg g := u.smul_gen_mem V ha v

theorem val_act (r : Λ) (x : u.rep V) : ((u.rep V).act r x).1 = along X _ (Algebra.lsmul k k V r) x.1 := rfl

theorem act_element_eq_element_smul (r : Λ) (i v) : (u.rep V).act r (u.elt V i v) = u.elt V i (r • v) := Subtype.ext (u.along_gen (f := Algebra.lsmul k k V r) (by simp) i v)

variable {u V}

@[elab_as_elim] theorem deg_induction {P : u.rep V → Prop} {x : u.rep V} (hx : x ∈ (u.rep V).deg g) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ i, ∀ a ∈ X.deg (g + u.ds i), ∀ v, P (a • u.elt V i v)) : P x := by
  obtain ⟨y, hy, e⟩ := Mod.exists_preimage (u.hom V).mod hx x.2
  obtain ⟨z, h, q⟩ := lin_induction (P := fun y => ∃ z, P z ∧ z.1 = y) hy ⟨0, zero, rfl⟩
    (by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨_, add x y a b, rfl⟩) fun i a ha v => ⟨_, gen i a ha v, rfl⟩
  rwa [← Subtype.ext (q.trans e)]

@[elab_as_elim] theorem induction {P : u.rep V → Prop} (x : u.rep V) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ i (a : X.A) v, P (a • u.elt V i v)) : P x :=
  (u.rep V).induction (fun _ _ h => deg_induction h zero add fun i a _ => gen i a) add x

variable (u) {f : V →ₗ[Λ] V'} (h : V.IsHom V' f)

def repMap : u.rep V ⟶ u.rep V' :=
  let F : u.rep V →ₗ[X.A] u.rep V' := (along X _ (f.restrictScalars k)).restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, (u.along_lin (by exact h) x).symm⟩)
  have e (i v) : F (u.elt V i v) = u.elt V' i (f v) := Subtype.ext (u.along_gen (f := f.restrictScalars k) h i v)
  ⟨⟨F, fun hx => deg_induction hx (by rw [map_zero]; exact zero_mem _) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
    fun i a ha v => by rw [map_smul, e]; exact u.smul_element_mem_deg V' ha _⟩,
    fun r x => induction x (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add, a, b]) fun i a v => by simp only [map_smul]; rw [act_element_eq_element_smul, e, e, act_element_eq_element_smul, map_smul]⟩

theorem val_repMap (x) : (u.repMap h x).1 = along X _ (f.restrictScalars k) x.1 := rfl

theorem repMap_element (i v) : u.repMap h (u.elt V i v) = u.elt V' i (f v) := Subtype.ext (u.along_gen (f := f.restrictScalars k) h i v)

end FormMatrixWithCoefficients
end GaussianCohomology
