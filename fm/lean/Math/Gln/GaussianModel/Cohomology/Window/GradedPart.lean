import Gln.GaussianModel.Cohomology.Window.Matrix
import Gln.GaussianModel.Cohomology.Window.Flat

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct CategoryTheory
variable {k : Type} [Field k]

structure Bases (X : Variety k) where
  idx : X.G → Type
  [fintype : ∀ g, Fintype (idx g)]
  vec (g) : idx g → X.A
  coord (g) : idx g → X.A →ₗ[k] k
  mem (g i) : vec g i ∈ X.deg g
  coord_self (g i) : coord g i (vec g i) = 1
  coord_ne (g) {i j} : j ≠ i → coord g i (vec g j) = 0
  sum {g a} : a ∈ X.deg g → ∑ i, coord g i a • vec g i = a

namespace Bases
attribute [instance] fintype
variable {X Y : Variety k} (β : Bases X) (β' : Bases Y)

instance [X.Projective] : Nonempty (Bases X) :=
  have _ (g) : Module.Finite k (X.deg g) := Module.Finite.iff_fg.2 (X.fg_deg g)
  let b (g) := Module.finBasis k (X.deg g)
  let p (g) : X.A →ₗ[k] X.deg g := (X.O.proj g).codRestrict _ (X.O.proj_mem g)
  have e (g) (a : X.deg g) : p g a = a := Subtype.ext (X.O.proj_of_mem a.2)
  ⟨⟨_, fun g i => b g i, fun g i => (b g).coord i ∘ₗ p g, by simp, by simp [e], by simp +contextual [e, Finsupp.single_apply], fun {g a} h => by
    simpa [e g ⟨a, h⟩, -Module.Basis.sum_repr] using congr(($((b g).sum_repr ⟨a, h⟩)).1)⟩⟩

abbrev prod : Bases (X.prod Y) where
  idx g := β.idx g.1 × β'.idx g.2
  vec _ i := β.vec _ i.1 ⊗ₜ β'.vec _ i.2
  coord _ i := (LinearMap.mul' k k ∘ₗ TensorProduct.map (β.coord _ i.1) (β'.coord _ i.2) : X.A ⊗[k] Y.A →ₗ[k] k)
  mem _ _ := Submodule.apply_mem_map₂ _ (β.mem ..) (β'.mem ..)
  coord_self _ i := (congrArg₂ (· * ·) (β.coord_self _ i.1) (β'.coord_self _ i.2)).trans (mul_one 1)
  coord_ne _ _ _ n := mul_eq_zero.2 ((not_and_or.1 (mt Prod.ext_iff.2 n)).imp (β.coord_ne _) (β'.coord_ne _))
  sum {g} (a : X.A ⊗[k] Y.A) h := by
    change ∑ i : _ × _, (LinearMap.mul' k k ∘ₗ TensorProduct.map (β.coord g.1 i.1) (β'.coord g.2 i.2)) a • β.vec _ i.1 ⊗ₜ[k] β'.vec _ i.2 = a
    refine prod_induction h (fun a ha b hb => ?_) fun _ _ p q => by simp only [map_add, add_smul, Finset.sum_add_distrib, p, q]
    conv_rhs => rw [← β.sum ha, ← β'.sum hb, sum_tmul]
    simp only [Fintype.sum_prod_type, tmul_sum, smul_tmul_smul]; rfl

theorem coord_prod (g h) (i : (β.prod β').idx g) (j : (β.prod β').idx h) (a : X.A) (b : Y.A) :
    (β.prod β').coord g i ((β.prod β').vec h j * a ⊗ₜ b) = β.coord _ i.1 (β.vec _ j.1 * a) * β'.coord _ i.2 (β'.vec _ j.2 * b) :=
  congrArg ((β.prod β').coord g i) (Algebra.TensorProduct.tmul_mul_tmul (β.vec _ j.1) a (β'.vec _ j.2) b)

variable {V : Type} [AddCommGroup V] [Module k V] {g : X.G}

def elt (g : X.G) : (β.idx g → V) →ₗ[k] X.A ⊗[k] V := ∑ i, TensorProduct.mk k _ _ (β.vec g i) ∘ₗ .proj i

theorem element_eq_sum_tmul (v : β.idx g → V) : β.elt g v = ∑ i, β.vec g i ⊗ₜ v i := by simp [elt]

theorem element_coord_smul_eq_tmul {a} (h : a ∈ X.deg g) (v : V) : (β.elt g fun i => β.coord g i a • v) = a ⊗ₜ v := by
  simp only [element_eq_sum_tmul, ← smul_tmul, ← sum_tmul, β.sum h]

theorem basis_element_injective (g) : Injective (β.elt (V := V) g) :=
  LeftInverse.injective (g := fun x i => TensorProduct.lid k V ((β.coord g i).rTensor V x)) fun v => funext fun i => by
    simp only [element_eq_sum_tmul, map_sum]
    rw [Fintype.sum_eq_single i] <;> simp +contextual [β.coord_self, β.coord_ne]

theorem element_mem_timesDeg (v : β.idx g → V) : β.elt g v ∈ X.O.timesDeg V g := β.element_eq_sum_tmul v ▸ sum_mem fun _ _ => Mod.tmul_mem_times (M := X.O) (β.mem ..) _

theorem exists_element_eq_of_mem_timesDeg {x : X.A ⊗[k] V} (h : x ∈ X.O.timesDeg V g) : ∃ v, β.elt g v = x :=
  Mod.times_induction (M := X.O) h (fun _ h v => ⟨_, β.element_coord_smul_eq_tmul h v⟩) fun _ _ => (β.elt g).range.add_mem

theorem baseChange_element {V' : Type} [AddCommGroup V'] [Module k V'] (f : V →ₗ[k] V') (v) : f.baseChange X.A (β.elt g v) = β.elt g fun i => f (v i) := by
  simp [element_eq_sum_tmul]

end Bases

namespace FormMatrixWithCoefficients
variable {X Y : Variety k} {Λ B B' : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] (u : FormMatrixWithCoefficients X B) (u' : FormMatrixWithCoefficients Y B')
  (β : Bases X) (β' : Bases Y) (V : WindowAlgebraModule k Λ B) (g : X.G)

def part : Matrix (Σ i, β.idx (g + u.ds i)) (Σ j, β.idx (g + u.dt j)) B :=
  .of fun i j => ∑ p, β.coord _ j.2 (β.vec _ i.2 * u.form i.1 j.1 p) • u.coef i.1 j.1 p

theorem element_mat_part_eq_sum (v j) : (β.elt _ fun t => V.mat (u.part β g) v ⟨j, t⟩) = ∑ i, β.vec _ i.2 • u.gen V i.1 (v i) j := by
  have e (i : Σ i, β.idx (g + u.ds i)) (p) := β.element_coord_smul_eq_tmul (V := V) (X.mul_mem (l := g + u.dt j) (β.mem _ i.2) (u.mem i.1 j p))
  simp only [gen_apply, Finset.smul_sum, smul_tmul', smul_eq_mul, ← e, ← map_sum]
  congr 1; ext; simp [WindowAlgebraModule.mat_apply, part]

theorem exists_partEquiv : ∃ e : (V.mat (u.part β g)).range ≃ₗ[Λ] (u.rep V).Part g, ∀ w j, (e w).1.1 j = β.elt _ fun t => w.1 ⟨j, t⟩ := by
  have (w : (V.mat (u.part β g)).range) : ∃ x : (u.rep V).Part g, ∀ j, x.1.1 j = β.elt _ fun t => w.1 ⟨j, t⟩ := by
    obtain ⟨_, v, rfl⟩ := w
    exact ⟨⟨∑ i, β.vec _ i.2 • u.elt V i.1 (v i), sum_mem fun i _ => u.smul_element_mem_deg V (β.mem ..) _⟩, fun j => by
      rw [element_mat_part_eq_sum, Submodule.coe_sum, Finset.sum_apply]; rfl⟩
  choose f hf using this
  have ex {x y : (u.rep V).Part g} (h : ∀ j, x.1.1 j = y.1.1 j) : x = y := Rep.Part.ext (Subtype.ext (funext h))
  refine ⟨.ofBijective ⟨⟨f, fun v w => ex fun j => ?_⟩, fun r w => ex fun j => ?_⟩ ⟨fun v w e => ?_, fun x => ?_⟩, hf⟩
  · exact (hf ..).trans ((map_add (β.elt _) _ _).trans (congrArg₂ _ (hf v j) (hf w j)).symm)
  · exact (hf ..).trans ((β.baseChange_element (Algebra.lsmul k k V r) _).symm.trans (congrArg _ (hf w j)).symm)
  · ext ⟨j, t⟩; exact congrFun (β.basis_element_injective _ ((hf v j).symm.trans (.trans congr(($e).1.1 j) (hf w j)))) t
  suffices ∃ v, ∀ j, (β.elt _ fun t => V.mat (u.part β g) v ⟨j, t⟩) = x.1.1 j from this.elim fun v e => ⟨⟨_, v, rfl⟩, ex fun j => (hf ..).trans (e j)⟩
  classical
  simp only [element_mat_part_eq_sum]
  refine deg_induction x.2 ⟨0, fun _ => by simp⟩ (fun x y ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, fun j => by simp [Finset.sum_add_distrib, a, b]⟩)
    fun i a ha v => ⟨fun s => if s.1 = i then β.coord _ s.2 a • v else 0, fun j => ?_⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i (by simp +contextual)]
  refine .trans ?_ (congrArg (· • u.gen V i v j) (β.sum ha))
  simp [Finset.sum_smul, smul_comm (β.vec _ _)]

def partEquiv : (V.mat (u.part β g)).range ≃ₗ[Λ] (u.rep V).Part g := (u.exists_partEquiv β V g).choose

theorem val_partEquiv (w j) : (u.partEquiv β V g w).1.1 j = β.elt _ fun t => w.1 ⟨j, t⟩ := (u.exists_partEquiv β V g).choose_spec w j

variable {u u' β β' g} {d : Test B} {d' : Test B'}

def split {ι ι' : Type} (p : ι → Type) (p' : ι' → Type) : (Σ i : ι × ι', p i.1 × p' i.2) ≃ (Σ i, p i) × Σ i, p' i :=
  ⟨fun i => (⟨_, i.2.1⟩, ⟨_, i.2.2⟩), fun i => ⟨(_, _), i.1.2, i.2.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem part_prod {g' : Y.G} : (u.prod u').part (β.prod β') (g, g') =
    (Matrix.of fun (i : _ × _) (j : _ × _) => u.part β g i.1 j.1 ⊗ₜ[k] u'.part β' g' i.2 j.2).submatrix (split ..) (split ..) := by
  refine .symm (Matrix.ext fun i j => ?_)
  change (∑ p, _) ⊗ₜ (∑ p, _) = ∑ p : _ × _, _
  rw [sum_tmul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => (tmul_sum ..).trans (Finset.sum_congr rfl fun _ _ => (smul_tmul_smul ..).trans (by rw [β.coord_prod]; rfl))

theorem resolved_prod {g' : Y.G} (h : d.Resolved k (u.part β g)) (h' : d'.Resolved k (u'.part β' g')) : (d.prod k d').Resolved k ((u.prod u').part (β.prod β') (g, g')) := by
  rw [part_prod]; exact (h.prod h').submatrix (split ..) (split ..)

variable {V} {V₁ V₂ V₃ : WindowAlgebraModule k Λ B} {f : V₁ →ₗ[Λ] V₂} {f' : V₂ →ₗ[Λ] V₃}

theorem repMap_partEquiv (h : V₁.IsHom V₂ f) (v) :
    (u.repMap h).part g (u.partEquiv β V₁ g ⟨_, v, rfl⟩) = u.partEquiv β V₂ g ⟨_, fun i => f (v i), rfl⟩ :=
  Rep.Part.ext <| Subtype.ext <| funext fun j => by
    rw [Rep.val_part, val_repMap, along_apply, val_partEquiv, val_partEquiv, β.baseChange_element]
    exact congrArg _ (funext fun _ => h.mat ..)

theorem short_part (p : d.Pure k (u.part β g)) (s : WindowAlgebraModule.Short V₁ V₂ V₃ f f') (h₁ : d.Regular V₁) (h₂ : d.Regular V₂) :
    Injective ((u.repMap s.left).part g) ∧ Exact ((u.repMap s.left).part g) ((u.repMap s.right).part g) ∧ Surjective ((u.repMap s.right).part g) := by
  have onto (V : WindowAlgebraModule k Λ B) : Surjective fun v => u.partEquiv β V g ⟨_, v, rfl⟩ := (LinearEquiv.surjective _).comp (LinearMap.surjective_rangeRestrict _)
  simp only [Function.Injective, Function.Exact, Surjective, Set.mem_range, (onto _).forall, (onto _).exists, repMap_partEquiv, EmbeddingLike.apply_eq_iff_eq, LinearEquiv.map_eq_zero_iff]
  simp only [Subtype.ext_iff, Submodule.coe_zero, funext_iff, ← s.left.mat, ← s.right.mat, Pi.zero_apply]
  refine ⟨fun v w e j => s.inj (e j), fun v => ⟨fun z => ?_, fun ⟨w, e⟩ j => (s.exact _).2 ⟨_, e j⟩⟩, fun v => ?_⟩
  · choose x e using fun j => (s.exact _).1 (z j)
    exact (p s.left s.inj h₁ h₂ v x fun j => (e j).symm).imp fun w q => by rwa [q]
  · choose w e using fun i => s.surj (v i)
    exact ⟨w, by simp [s.right.mat, e]⟩

end FormMatrixWithCoefficients
end GaussianCohomology
