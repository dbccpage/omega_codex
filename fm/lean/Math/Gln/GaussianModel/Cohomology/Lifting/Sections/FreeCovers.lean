import Gln.GaussianModel.Cohomology.Lifting.Sections.WildMatrixAction
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace
import Gln.GaussianModel.Cohomology.Classes.BaseChange.Induced
import Gln.GaussianModel.Cohomology.Rank.Tensor

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety TensorProduct Function CategoryTheory
open scoped Matrix

variable {k : Type} [Field k] {X : Variety k} {R S N ι κ : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N] [Fintype ι] [Fintype κ]
  {E : X.Rep R} {M : X.Mod} {a b g h δ : X.G}

variable (M R ι a) in
abbrev sums : X.Rep R := .pi fun _ : ι => (M.times R R).twist a

variable (M R) in
def sumsPart (a : ι → X.G) (g : X.G) : (∀ i, R ⊗[k] M.deg (g + a i)) ≃ₗ[R] (Rep.pi fun i => (M.times R R).twist (a i)).Part g :=
  .piCongrRight (fun i => M.timesPart R R (g + a i)) ≪≫ₗ
    { toFun x := ⟨fun i => (x i).1, Mod.mem_pi.2 fun i => (x i).2⟩
      invFun x i := ⟨x.1 i, Mod.mem_pi.1 x.2 i⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

theorem ev_frees (d : Matrix κ ι (X.A ⊗[k] R)) (z) : ev (frees X R ι a) d z = z ᵥ* d := by
  have (c : X.A ⊗[k] R) (v : ι → X.A ⊗[k] R) : scal (frees X R ι a) c v = c • v := c.inductionOn
    (fun a l => by rw [scal_tmul, act_frees, ← smul_assoc, smul_tmul', smul_eq_mul, mul_one]) fun _ _ p q => by rw [map_add, LinearMap.add_apply, p, q, add_smul]
  exact (Finset.sum_congr rfl fun _ _ => this ..).trans (Matrix.vecMul_eq_sum ..).symm

theorem hom_ev {F : X.Rep R} (f : E ⟶ F) (x : ι → E) (z) : f (ev E x z) = ev F (f <| x ·) z :=
  (map_sum ..).trans (Finset.sum_congr rfl fun i _ => (z i).inductionOn (by simp) (by simp +contextual))

theorem single_mem [DecidableEq ι] (i : ι) (e : g + a = 0) : (Pi.single i 1 : ι → X.A ⊗[k] R) ∈ (frees X R ι a).deg g := mem_frees.2 fun j => by
  rw [Pi.single_apply, e]; split; exacts [Mod.tmul_mem_times (M := X.O) X.one_mem 1, zero_mem _]

theorem mul_mem_times {z z' : X.A ⊗[k] R} (u : z ∈ X.O.timesDeg R a) (v : z' ∈ X.O.timesDeg R b) (e : a + b = g) : z * z' ∈ X.O.timesDeg R g :=
  Mod.times_induction u (fun _ p _ => Mod.times_induction v (fun _ q _ => by rw [Algebra.TensorProduct.tmul_mul_tmul]; exact Mod.tmul_mem_times (M := X.O) (X.mul_mem p q e) _)
    fun _ _ => by rw [mul_add]; exact add_mem) fun _ _ => by rw [add_mul]; exact add_mem

def ofRows {a : ι → X.G} {b : κ → X.G} (d : Matrix κ ι (X.A ⊗[k] R)) (mem : ∀ j i, d j i ∈ X.O.timesDeg R (a i - b j)) :
    (Rep.pi fun j => X.freeOn R R (b j)) ⟶ Rep.pi fun i => X.freeOn R R (a i) :=
  ⟨⟨d.vecMulLinear.restrictScalars X.A, fun h => Mod.mem_pi.2 fun i => sum_mem fun j _ => mul_mem_times (Mod.mem_pi.1 h j) (mem j i) (by abel)⟩,
    fun r z => (congrArg (· ᵥ* d) (act_frees (X := X) 0 r z)).trans ((Matrix.smul_vecMul ..).trans (act_frees (X := X) 0 r _).symm)⟩

theorem induces_one_tmul (V : Type) [AddCommGroup V] [Module k V] : Induces (algebraMap k R) fun v : V => (1 : R) ⊗ₜ[k] v := by
  refine .of_universal (tmul_add 1) (by simp) (fun T _ _ f => ?_) fun f g e => LinearMap.ext fun x => x.inductionOn
    (fun r v => by simpa only [← map_smul, smul_tmul', smul_eq_mul, mul_one] using congrArg (r • ·) (e v)) (by simp +contextual)
  let _ := Module.compHom T (algebraMap k R)
  have : IsScalarTower k R T := .of_algebraMap_smul fun _ _ => rfl
  exact ⟨AlgebraTensorModule.lift (.toSpanSingleton R (V →ₗ[k] T) ⟨f.toAddHom, f.map_smulₛₗ⟩), fun v => one_smul R (f v)⟩

theorem _root_.GaussianCohomology.Induces.compLeft {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V'] {φ : R →+* S} {j : V → V'} (h : Induces φ j) :
    Induces φ fun (x : ι → V) i => j (x i) :=
  ⟨fun _ _ => funext fun _ => h.add .., fun _ _ => funext fun _ => h.smul .., .pi (fun _ => h.induced) fun _ _ => rfl⟩

variable (R ι) in
theorem exists_induces (e : g + a = δ) : ∃ j : (ι → X.deg δ) → (frees X R ι a).Part g, Induces (algebraMap k R) j ∧ ∀ x, (j x).1 = fun i => (x i).1 ⊗ₜ 1 := by
  subst e
  let p := sumsPart R X.O (fun _ : ι => a) g
  exact ⟨fun x => p fun i => 1 ⊗ₜ x i, (induces_one_tmul _).compLeft.congr (.id _) p.toAddMonoidHom bijective_id p.bijective (fun _ _ => rfl) p.map_smul fun _ => rfl,
    fun _ => rfl⟩

section

variable [DecidableEq ι] (P : Pairing k S R N)

variable (ι κ a g) in
def rows : (ι → (frees X S κ a).Part g) →ₛₗ[(P.left : S →+* N)] κ → Up P (frees X R ι g) a where
  toFun z := ∑ i, row P (frees X R ι g) a (z i).1 (Pi.single i 1)
  map_add' _ _ := funext (by simp [row, Finset.sum_add_distrib])
  map_smul' s z := (Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, Rep.Part.val_smul, act_frees]; exact funext fun _ => mul_coeff ..).trans Finset.smul_sum.symm

theorem rows_apply (z) : rows ι κ a g P z = ∑ i, row P (frees X R ι g) a (z i).1 (Pi.single i 1) := rfl

theorem isInduced_rows : IsInduced (rows ι κ a g P) := by
  obtain ⟨j, u, e⟩ := exists_induces S κ (rfl : g + a = _)
  obtain ⟨j', u', e'⟩ := exists_induces R ι (add_comm a g)
  refine u.compLeft.of_comp _ ?_
  rw [P.left.comp_algebraMap, ← P.right.comp_algebraMap]
  refine ((u'.comp (isInduced_of ..).induces).compLeft (ι := κ)).congr (.mk' swap fun _ _ => rfl) (.id _) swap_bijective bijective_id (fun _ _ => rfl) (fun _ _ => rfl)
    fun x => funext fun l => ?_
  simp only [rows_apply, e, Finset.sum_apply, row, AddMonoidHom.id_apply, of_eq_toUp, e']
  rw [← Finset.univ_sum_single fun i => (x l i).1 ⊗ₜ[k] (1 : R), map_sum]
  refine Finset.sum_congr rfl fun i _ => (mul_tmul ..).trans ?_
  rw [map_one, one_smul]
  exact congrArg _ ((Pi.single_smul' i (x l i).1 (1 : X.A ⊗[k] R)).symm.trans (congrArg _ (Algebra.algebraMap_eq_smul_one (A := X.A ⊗[k] R) (x l i).1).symm))

end

structure Reg (h g : X.G) (E : X.Rep R) : Prop where
  good : E.Regular h g
  fine : E.RegularFrom h g

theorem Reg.add (r : Reg h g E) (n : ℕ) (e : g + n • h = a := by module) : Reg h a E := e ▸ ⟨r.good.add n, r.fine.add n⟩

theorem Reg.space (r : Reg h g E) : Rep.Space R (E.Part g) := (r.fine.fine.space 0).congr (LinearEquiv.ofBijective _ (Rep.bijective_toCohomology_part r.good.good)).symm

theorem Reg.space_up (r : Reg h g E) (P : Pairing k S R N) : Rep.Space N (κ → Up P E g) :=
  have ⟨_, _⟩ := r.space; ⟨inferInstance, .of_equiv DFinsupp.linearEquivFunOnFintype⟩

theorem Reg.of (r : E.Regular h g) (s : ∀ n : ℕ, Rep.Space R (E.Part (g + n • h))) : Reg h g E := ⟨r, fun n => .of_good (r n) (s n).1 (s n).2⟩

theorem reg_H (r : E.RegularFrom h g) : Reg h g (E.H 0) := ⟨fun n => (r n).good, E.like_H.regularFrom r⟩

variable [X.Projective] [Norm R] [Neumann R]

theorem Reg.chi (r : Reg h g E) : E.chi g = rdim R (E.Part g) := r.fine.fine.chi.trans (Rep.dimH_of_good r.good.good)

theorem Reg.realDim_up_eq_card_mul_chi [Norm N] [Neumann N] (r : Reg h g E) (P : Pairing k S R N) : rdim N (κ → Up P E g) = Fintype.card κ * E.chi g := by
  have := r.space.1
  simp [r.chi]

instance [Module.Finite X.A M] {a : ι → X.G} : Module.Finite R ((Rep.pi fun i => (M.times R R).twist (a i)).Part g) := .equiv (sumsPart ..)

instance {a : ι → X.G} : Module.Free R ((Rep.pi fun i => (M.times R R).twist (a i)).Part g) := .of_equiv (sumsPart ..)

theorem realDim_sums_part [Module.Finite X.A M] : rdim R ((sums R ι M a).Part g) = Fintype.card ι * Module.finrank k (M.deg (g + a)) := by
  simp [← realModuleDim_congr (sumsPart R M (fun _ : ι => a) g), realModuleDim_congr (Algebra.TensorProduct.basis R (Module.finBasis k (M.deg (g + a)))).equivFun]

theorem reg_pi [Module.Finite X.A M] {a : ι → X.G} (r : ∀ i, M.Regular h (g + a i)) : Reg h g (.pi fun i => (M.times R R).twist (a i)) :=
  .of (fun n => Mod.good_pi.2 fun i => Mod.good_twist.2 (ClassSpace.Line.good_copies _ (add_right_comm g .. ▸ r i n))) fun _ => ⟨inferInstance, inferInstance⟩

theorem reg_sums [Module.Finite X.A M] (r : M.Regular h b) (e : g + a = b := by module) : Reg h g (sums R ι M a) := reg_pi fun _ => e ▸ r

theorem Reg.exists_cover {r c : ℕ} {S : X.System (Fin (r + 1))} (ample : X.Ample S.deg) (o : X.O.Regular S.deg (c • S.deg)) (reg : Reg S.deg (g - r • S.deg) E) :
    ∃ (n : ℕ) (x : Fin n → E) (m : ∀ i, x i ∈ E.deg (- -g)), (∀ (n : ℕ) a, g + n • S.deg = a → Surjective ((evHom m).part a)) ∧
      (Rep.ker (evHom m)).Short (frees X R (Fin n) (-g)) E ∧ Reg S.deg (g + c • S.deg) (Rep.ker (evHom m)) := by
  have := (reg.add (a := g) r).space.1
  obtain ⟨n, x, top⟩ := Module.Finite.exists_fin (R := R) (M := E.Part g)
  have m i : (x i).1 ∈ E.deg (- -g) := (neg_neg g).symm ▸ (x i).2
  have le : E.spanDeg {g - r • S.deg + r • S.deg} ≤ (evHom m).hom.range := Mod.spanDeg_le.2 fun _ e y l =>
    (Rep.mem_range_part (n := (⟨y, by simpa [Set.mem_singleton_iff.1 e] using l⟩ : E.Part g))).1 <| (top.ge.trans (Submodule.span_le (p := ((evHom m).part g).range).2
      (Set.range_subset_iff.2 fun i => Rep.mem_range_part.2 ⟨Pi.single i 1, (ev_single i 1).trans (by simp)⟩))) trivial
  have onto (j : ℕ) (y) (l : y ∈ E.deg (g + j • S.deg)) : y ∈ (evHom m).hom.range :=
    le (reg.good.mem_spanDeg (by simp) (Nat.le_add_right r j) (by convert l using 2; module))
  have null : X.Null (E ⧸ (evHom m).hom.range) := (reg.good.null_quot ample (by simp)).of_surjective _ (Submodule.factor_surjective le)
  refine ⟨n, _, m, fun j a e y => Rep.mem_range_part.2 (onto j _ (e ▸ y.2)), ?_, .of (fun j => ?_) fun j => ?_⟩
  · exact (Rep.Short.of_exact (Rep.fromKer (evHom m)) (Rep.toImage (evHom m)) Subtype.val_injective (fun y => Subtype.ext_iff.trans (Mod.exact_incl (evHom m).mod y))
      fun ⟨_, y, e⟩ => ⟨y, Subtype.ext e⟩).congr (.refl _) (.refl _)
        (Rep.like_of_ray (g := g) (Rep.fromImage _) ample fun j => ⟨Rep.part_injective Subtype.val_injective _, fun y => Rep.mem_range_part.2 ⟨⟨_, onto j _ y.2⟩, rfl⟩⟩)
  · exact Mod.good_ker (evHom m).mod null ((reg_sums o).good j) ((reg.add (r + c)).good j) fun y l => onto (c + j) y (by rwa [add_smul, ← add_assoc])
  · exact .left (Rep.part_injective (u := Rep.fromKer (evHom m)) Subtype.val_injective _) (Rep.part_exact (v := evHom m) (Mod.exact_incl (evHom m).mod) _)
      ⟨inferInstance, inferInstance⟩ (reg.add (r + c + j)).space

end GaussianCohomology.Lift.Sections
