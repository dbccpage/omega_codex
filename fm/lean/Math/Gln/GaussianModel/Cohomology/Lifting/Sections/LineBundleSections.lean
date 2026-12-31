import Gln.GaussianModel.Cohomology.Lifting.Sections.FreeCovers
import Gln.GaussianModel.Cohomology.Lifting.Sections.WildModule

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety TensorProduct Function CategoryTheory
open scoped Matrix

variable {k : Type} [Field k] {X : Variety k} {R S N : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N] {h g g' : X.G}

variable (R h) in
abbrev regular : ObjectProperty (X.Rep R) := (·.RegularFrom h 0)

variable (h) in
structure Sectional (ν : X.Rep R → ℝ) where
  {C : Type 1}
  [category : Category.{1} C]
  [abelian : Abelian C]
  [length : SemiLength C]
  [linear : Linear k C]
  Φ : (regular R h).FullSubcategory ⥤ C
  [additive : Φ.Additive]
  [lin : Φ.Linear k]
  rank_map {E F : (regular R h).FullSubcategory} (f : E ⟶ F) {K : X.Rep R} (u : K ⟶ E.obj) :
    Injective u.hom → Exact u.hom f.hom.hom → K.RegularFrom h 0 → rank (Φ.map f) = ν E.obj - ν K

attribute [instance] Sectional.category Sectional.abelian Sectional.length Sectional.linear Sectional.additive Sectional.lin

def joint (φ : R →ₐ[k] N) (w : X.A →ₗ[k] N) : X.A ⊗[k] R →ₗ[k] N := lift ((LinearMap.mul k N).flip.compl₁₂ w φ.toLinearMap)

@[simp] theorem joint_tmul (φ : R →ₐ[k] N) (w : X.A →ₗ[k] N) (a r) : joint φ w (a ⊗ₜ r) = φ r * w a := rfl

theorem joint_coeff (φ : R →ₐ[k] N) (w : X.A →ₗ[k] N) (r z) : joint φ w (1 ⊗ₜ r * z) = φ r * joint φ w z :=
  z.inductionOn (by simp [mul_assoc]) (by simp +contextual [mul_add])

abbrev value (P : Pairing k S R N) (x : X.A →ₗ[k] S) : X.A ⊗[k] R →ₗ[k] N := joint P.right (P.left.toLinearMap ∘ₗ x)

theorem value_mul (P : Pairing k S R N) {x y z : X.A →ₗ[k] S} (e : ∀ a ∈ X.deg g, ∀ b ∈ X.deg g', z (a * b) = x a * y b) {u v} (hu : u ∈ X.O.timesDeg R g)
    (hv : v ∈ X.O.timesDeg R g') : value P z (u * v) = value P x u * value P y v :=
  Mod.times_induction hu (fun a p r => Mod.times_induction hv (fun b q s => by simp [e a p b q, (P.commute (x a) s).mul_mul_mul_comm])
    (by simp +contextual [mul_add])) (by simp +contextual [add_mul])

variable {β : Type} [Fintype β] [DecidableEq β] (a : β → X.G)

theorem diagonal_mem (r : R) (i j : β) : Matrix.diagonal (fun _ => (1 : X.A) ⊗ₜ[k] r) i j ∈ X.O.timesDeg R (a j - a i) :=
  ite_mem.2 ⟨fun e => by simpa [e] using Mod.tmul_mem_times (M := X.O) X.one_mem r, by simp⟩

variable (R) in
def cells : Subalgebra k (Matrix β β (X.A ⊗[k] R)) where
  carrier := {d | ∀ i j, d i j ∈ X.O.timesDeg R (a j - a i)}
  add_mem' p q i j := add_mem (p i j) (q i j)
  mul_mem' p q i l := sum_mem fun j _ => mul_mem_times (p i j) (q j l) (by abel)
  algebraMap_mem' c := by simpa only [← Algebra.TensorProduct.algebraMap_apply'] using! diagonal_mem a (algebraMap k R c)

theorem matrix_single_mem {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (i : ι → β) (j : κ → β) (s t) {z : X.A ⊗[k] R} (m : z ∈ X.O.timesDeg R (a (j t) - a (i s))) (u v) :
    Matrix.single s t z u v ∈ X.O.timesDeg R (a (j v) - a (i u)) := ite_mem.2 ⟨fun e => e.1 ▸ e.2 ▸ m, by simp⟩

def cell (i j : β) : X.O.timesDeg R (a j - a i) →ₗ[k] cells R a :=
  ⟨⟨fun z => ⟨_, matrix_single_mem a id id i j z.2⟩, fun _ _ => Subtype.ext (Matrix.single_add ..)⟩, fun _ _ => Subtype.ext (Matrix.smul_single ..).symm⟩

variable (R) in
def scalars : R →ₐ[k] cells R a := ((Matrix.scalarAlgHom β k).comp Algebra.TensorProduct.includeRight).codRestrict _ (diagonal_mem a)

variable (R) in
def cellPair : Pairing k R (Subalgebra.centralizer k (.range (scalars R a))) (cells R a) := ⟨scalars R a, Subalgebra.val _, fun r b => b.2 _ ⟨r, rfl⟩⟩

variable (R) in
def ordinary (i j : β) : X.deg (a j - a i) →ₗ[k] Subalgebra.centralizer k (.range (scalars R a)) :=
  let f : X.deg (a j - a i) →ₗ[k] cells R a := cell a i j ∘ₗ ((mk k X.A R).flip 1).restrict fun _ m => Mod.tmul_mem_times (M := X.O) m 1
  f.codRestrict (Subalgebra.toSubmodule (.centralizer k (.range (scalars R a)))) fun x => (Subalgebra.mem_centralizer_iff k (z := f x)).2 <|
    Set.forall_mem_range.2 fun r => Subtype.ext <| by
      change Matrix.diagonal (fun _ => 1 ⊗ₜ r) * Matrix.single i j (x.1 ⊗ₜ[k] (1 : R)) = Matrix.single i j (x.1 ⊗ₜ 1) * Matrix.diagonal fun _ => 1 ⊗ₜ r
      ext; simp [Matrix.single_apply]

theorem val_ordinary (i j x) : (ordinary R a i j x).1.1 = Matrix.single i j (x.1 ⊗ₜ[k] (1 : R)) := rfl

theorem ordinary_mul {i j l} (x : X.deg (a j - a i)) (y : X.deg (a l - a j)) (m) : ordinary R a i l ⟨x.1 * y.1, m⟩ = ordinary R a i j x * ordinary R a j l y :=
  Subtype.ext (Subtype.ext (by simp [val_ordinary]))

theorem scalars_mul {i j} (r : R) (x) : scalars R a r * (ordinary R a i j x).1 = cell a i j ⟨x.1 ⊗ₜ r, Mod.tmul_mem_times (M := X.O) x.2 r⟩ := Subtype.ext <| by
  change Matrix.diagonal (fun _ => 1 ⊗ₜ r) * Matrix.single i j (x.1 ⊗ₜ[k] (1 : R)) = Matrix.single i j (x.1 ⊗ₜ r)
  ext; simp [Matrix.single_apply]

theorem Corner.exists_values {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {Q : Pairing k R B A} (c : Corner Q)
    (f : ∀ i j, X.O.timesDeg R (a j - a i) →ₗ[k] A) (o : ∀ i j, X.deg (a j - a i) →ₗ[k] B) (mul : ∀ {i j l} (x : X.deg _) (y : X.deg _) m, o i l ⟨x.1 * y.1, m⟩ = o i j x * o j l y)
    (pair : ∀ {i j} r x, Q.left r * Q.right (o i j x) = f i j ⟨x.1 ⊗ₜ r, Mod.tmul_mem_times (M := X.O) x.2 r⟩) : ∃ ψ : β → β → X.A →ₗ[k] c.W,
    (∀ i j l, ∀ x ∈ X.deg (a j - a i), ∀ y ∈ X.deg (a l - a j), ψ i l (x * y) = ψ i j x * ψ j l y) ∧
    ∀ i j (z : X.A ⊗[k] R) m, value c.W.pair.symm (ψ i j) z = c.φ (f i j ⟨z, m⟩) := by
  choose ψ e using fun i j => LinearMap.exists_extend (⟨⟨c.ψ, map_add _⟩, map_smul _⟩ ∘ₗ o i j)
  replace e {i j x} (m : x ∈ X.deg (a j - a i)) : ψ i j x = c.ψ (o i j ⟨x, m⟩) := congr($(e i j) ⟨x, m⟩)
  refine ⟨ψ, fun i j l x u y v => ?_, fun i j z m => ?_⟩
  · rw [e u, e v, e (X.mul_mem u v (by abel)), ← map_mul, ← mul]
  obtain ⟨θ, w⟩ := LinearMap.exists_extend (⟨⟨c.φ, map_add _⟩, map_smul _⟩ ∘ₗ f i j)
  replace w (z m) : θ z = c.φ (f i j ⟨z, m⟩) := congr($w ⟨z, m⟩)
  rw [← w]
  refine Mod.times_induction m (fun x m r => ?_) fun _ _ p q => by rw [LinearMap.map_add, LinearMap.map_add, p, q]
  rw [w _ (Mod.tmul_mem_times m r), ← pair r ⟨x, m⟩, c.map_pair, ← e]; rfl

variable [X.Projective] [Norm R] [Neumann R] {ν : X.Rep R → ℝ}

variable (h) in
def ell {r : ℕ} (w : Fin r → ℝ) : ClassSpace X R →L[ℝ] ℝ := ∑ n, w n • ClassSpace.chi ∘L ClassSpace.twist (n.1 • h)

theorem ell_cl {r : ℕ} (w : Fin r → ℝ) {E : X.Rep R} (s : E.IsSheaf) : ell h w E.cl = ∑ n, w n * E.chi (n.1 • h) := by
  simp [ell, -ClassSpace.twist_cl, ClassSpace.chi_twist_cl s]

variable (h) in
structure Realised {r : ℕ} (w : Fin r → ℝ) (α : ClassSpace X R →L[ℝ] ℝ) : Prop where
  out : Nonempty (Sectional h fun E : X.Rep R => ell h w E.cl + α E.cl)
  le {E : X.Rep R} : E.RegularFrom h 0 → α E.cl ≤ ell h w E.cl

theorem Sectional.exists_cells (H : Sectional h ν) (o : ∀ i, X.O.Regular h (a i)) : ∃ (W : Wild k R) (p : ℕ) (ψ : β → β → X.A →ₗ[k] W),
    (∀ i j l, ∀ x ∈ X.deg (a j - a i), ∀ y ∈ X.deg (a l - a j), ψ i l (x * y) = ψ i j x * ψ j l y) ∧
    ∀ i j {ι κ : Type} [Fintype ι] [Fintype κ] (d : Matrix κ ι (X.A ⊗[k] R)), (∀ s t, d s t ∈ X.O.timesDeg R (a j - a i)) →
      ∀ {K : X.Rep R} (u : K ⟶ frees X R κ (a i)), Injective u.hom → Exact u.hom (· ᵥ* d) → K.RegularFrom h 0 →
        p * mrank (d.map (value W.pair.symm (ψ i j))) = ν (frees X R κ (a i)) - ν K := by
  classical
  let F {ι : Type} [Fintype ι] (i : ι → β) : (regular R h).FullSubcategory :=
    ⟨.pi fun s => X.freeOn R R (a (i s)), (reg_pi fun s => (zero_add (a _)).symm ▸ o (i s)).fine⟩
  let ρ : (cells R a)ᵐᵒᵖ →ₐ[k] End (F id) := .ofLinearMap ⟨⟨fun d => ObjectProperty.homMk (ofRows d.unop.1 d.unop.2),
    fun _ _ => ObjectProperty.hom_ext _ (Variety.Rep.hom_ext fun _ => Matrix.vecMul_add ..)⟩, fun _ _ => ObjectProperty.hom_ext _ (Variety.Rep.hom_ext fun _ => Matrix.vecMul_smul ..)⟩
    (ObjectProperty.hom_ext _ (Variety.Rep.hom_ext (Matrix.vecMul_one (α := X.A ⊗[k] R)))) fun _ _ => ObjectProperty.hom_ext _ (Variety.Rep.hom_ext fun _ => (Matrix.vecMul_vecMul ..).symm)
  obtain ⟨c, p, rank⟩ := exists_corner H.Φ (cellPair R a) ρ
  obtain ⟨ψ, mul, val⟩ := c.exists_values a (cell a) (ordinary R a) (ordinary_mul a) (scalars_mul a)
  refine ⟨c.W, p, ψ, mul, fun i j ι κ _ _ d mem K u inj ex reg => ?_⟩
  have one i : (1 : X.A ⊗[k] R) ∈ X.O.timesDeg R (a i - a i) := by simpa using! diagonal_mem a (1 : R) i i
  let q {ι : Type} [Fintype ι] i (t : ι) : F (fun _ : ι => i) ⟶ F id := ObjectProperty.homMk (ofRows _ (matrix_single_mem a (fun _ => i) id t i (one i)))
  let s {ι : Type} [Fintype ι] i (t : ι) : F id ⟶ F fun _ : ι => i := ObjectProperty.homMk (ofRows _ (matrix_single_mem a id (fun _ => i) i t (one i)))
  have split (ι : Type) [Fintype ι] i : Splits (q (ι := ι) i) (s i) := ObjectProperty.hom_ext _ <| ((regular R h).ι.map_sum ..).trans <| Variety.Rep.hom_ext fun z => by
    simp only [Rep.mod_sum, Mod.hom_sum, LinearMap.sum_apply]
    change ∑ t : ι, (z : ι → X.A ⊗[k] R) ᵥ* Matrix.single t i 1 ᵥ* Matrix.single i t 1 = z
    simp [← Matrix.vecMul_sum, Matrix.sum_single_one]
  refine .trans (.symm ?_) (H.rank_map (E := F fun _ => i) (F := F fun _ => j) (ObjectProperty.homMk (ofRows d mem)) u inj ex reg)
  refine (rank _ (.of fun s t => cell a i j ⟨_, mem s t⟩) (split κ i) (split ι j) fun s t => ObjectProperty.hom_ext _ (Variety.Rep.hom_ext fun (z : β → X.A ⊗[k] R) => ?_)).trans
    (congrArg (p * mrank ·) (Matrix.ext fun s t => (val i j _ (mem s t)).symm))
  change z ᵥ* Matrix.single i s 1 ᵥ* d ᵥ* Matrix.single t j 1 = z ᵥ* Matrix.single i j (d s t)
  simp [← Matrix.mul_assoc]

end GaussianCohomology.Lift.Sections
