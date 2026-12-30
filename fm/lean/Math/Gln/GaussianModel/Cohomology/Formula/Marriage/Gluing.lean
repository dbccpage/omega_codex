import Gln.GaussianModel.Cohomology.Formula.EquationSystems
import Gln.GaussianModel.Cohomology.Rank.Action

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology.Formula.Glue
open CategoryTheory Limits RamanujanBound MulOpposite
open FormsAsCovers.Hall (act mat solved act_comp)
open scoped ModuleCat.Algebra
variable {N B : Type} [Ring N] [Ring B]

theorem exists_prime (K : Type) [Field K] : ∃ (k : Type) (_ : Field k), ∀ (A : Type) [Ring A], (K →+* A) → Nonempty (Algebra k A) ∧ Subsingleton (k →+* A) := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' K
  · refine ⟨ℚ, inferInstance, fun A _ f => ⟨⟨(f.comp (Rat.castHom K)).toAlgebra' fun q x => ?_⟩, ⟨RingHom.ext_rat⟩⟩⟩
    have : Commute (f (q.den : K)⁻¹) x := Commute.units_inv_left (u := (Units.mk0 (q.den : K) (by simp)).map f.toMonoidHom) (by simp [Nat.cast_commute])
    simpa [Rat.cast_def, div_eq_mul_inv] using ((Int.cast_commute q.num x).mul_left this).eq
  refine ⟨ZMod p, inferInstance, fun A _ f => ⟨⟨(f.comp (ZMod.castHom dvd_rfl K)).toAlgebra' fun q x => ?_⟩, inferInstance⟩⟩
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective q
  rw [map_intCast, Int.cast_comm]

def point {V : Spaces N} (v : V.obj) : Spaces.of N N ⟶ V := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton N _ v))

theorem point_ext {V : Spaces N} {f g : Spaces.of N N ⟶ V} (h : f.hom.hom (1 : N) = g.hom.hom (1 : N)) : f = g :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring h))

variable (N) in
def own : Nᵐᵒᵖ →+* End (Spaces.of N N) where
  toFun x := point (V := .of N N) x.unop
  map_one' := point_ext (mul_one (1 : N))
  map_mul' _ _ := point_ext (mul_assoc (1 : N) ..).symm
  map_zero' := point_ext (mul_zero (1 : N))
  map_add' _ _ := point_ext (mul_add (1 : N) ..)

variable [Norm N] [Neumann N]

theorem act_self_bijective : Function.Bijective (act (own N)) :=
  ⟨fun x y h => by simpa using show 1 * x.unop = 1 * y.unop from congr(($h).hom.hom (1 : N)), fun f => ⟨op (f.hom.hom (1 : N)), point_ext (one_mul (M := N) _)⟩⟩

theorem rank_act_self_eq_norm (x : Nᵐᵒᵖ) : rank (act (own N) x) = ‖x.unop‖ := by
  rw [Spaces.rank_eq, ← realDim_span_singleton, LinearMap.span_singleton_eq_range]; rfl

theorem rank_modulo {V W : Spaces N} (f : V ⟶ .of N N) (g : W ⟶ .of N N) : rank (f ≫ cokernel.π g) = exc f.hom.hom.range g.hom.hom.range := by
  have : g.hom.hom.range = (cokernel.π g).hom.hom.ker := ((ShortComplex.exact_cokernel g).map (isSpace N).ι).moduleCat_range_eq_ker
  rw [Spaces.rank_eq, relDim_eq_sub_inf, this, ← dim_map, ← LinearMap.range_comp]; rfl

theorem range_solved (α : B →+* N) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Bᵐᵒᵖ) (b : Matrix κ ι Bᵐᵒᵖ) :
    (solved ((own N).comp α.op) a b).hom.hom.range = System.space ⟨(a · |>.unop), .of fun i k => (b k i).unop⟩ α := by
  have := Abelian.hasFiniteBiproducts (C := Spaces N)
  have sum (v : ι → N) (a : ι → Bᵐᵒᵖ) : ∑ i, act (own N) (op (v i)) ≫ act ((own N).comp α.op) (a i) = act (own N) (op (∑ i, v i * α (a i).unop)) := by
    rw [Finset.op_sum, map_sum]; exact Fintype.sum_congr _ _ fun i => act_comp (own N) ..
  have eqs (v : ι → N) : (biproduct.lift fun i => act (own N) (op (v i))) ≫ mat ((own N).comp α.op) b = 0 ↔ ∀ k, ∑ i, v i * α (b k i).unop = 0 := by
    rw [biproduct.hom_ext_iff]
    simp only [mat, Category.assoc, biproduct.matrix_π, biproduct.lift_desc, zero_comp, sum, map_eq_zero_iff _ act_self_bijective.1, op_eq_zero_iff]
  have out (v : ι → N) (h : Spaces.of N N ⟶ kernel (mat ((own N).comp α.op) b)) (e : h ≫ kernel.ι _ = biproduct.lift fun i => act (own N) (op (v i))) :
      (solved ((own N).comp α.op) a b).hom.hom (h.hom.hom (1 : N)) = ∑ i, v i * α (a i).unop := by
    change (h ≫ solved _ a b).hom.hom (1 : N) = _
    rw [solved, reassoc_of% e, biproduct.lift_desc, sum]; exact one_mul (M := N) _
  ext u; refine .trans ⟨?_, ?_⟩ (System.mem_mk α).symm
  · rintro ⟨x, rfl⟩
    choose v e using fun i => act_self_bijective.2 (point x ≫ kernel.ι _ ≫ biproduct.π _ i)
    replace e : point x ≫ kernel.ι _ = biproduct.lift fun i => act (own N) (op (v i).unop) := biproduct.hom_ext _ _ (by simp [e])
    exact ⟨_, (eqs _).1 (by rw [← e]; simp), (out _ _ e).symm.trans (congrArg _ (one_smul N x))⟩
  rintro ⟨v, z, rfl⟩
  exact ⟨_, out v _ (kernel.lift_ι _ _ ((eqs v).2 z))⟩

theorem exists_adjoin (k : Type) [Field k] [Algebra k N] {C : Type*} [Category C] [Abelian C] [SemiLength C] [Linear k C] {X : C} (ρ : N →+* End X) (τ : End X)
    (one : len X = 1) : ∃ (M : NeumannAlg k) (j : N →+* M) (t : M), (∀ x y, τ * ρ x = ρ y * τ → t * j x = j y * t) ∧ ∀ x y, rank (ρ x * τ * ρ y).asHom = ‖j x * t * j y‖ := by
  let Φ := FreeAlgebra.lift k fun o : Option N => o.elim τ ρ
  obtain ⟨M, φ, h⟩ := exists_neumann Φ (one ▸ one_pos)
  replace h (a) : rank (Φ a).asHom = ‖φ a‖ := by
    have := h (.diagonal fun _ : Unit => a)
    rw [show mat Φ.toRingHom _ = biproduct.map fun _ => (Φ a).asHom by ext; simp [mat]; rfl] at this
    simpa [one] using this
  have e (a b) (e : Φ a = Φ b) : φ a = φ b := by simpa [e, End.asHom, sub_eq_zero] using (h (a - b)).symm
  let i (x : N) := FreeAlgebra.ι k (some x)
  let t := FreeAlgebra.ι k (none : Option N)
  exact ⟨M, .mk' ⟨⟨fun x => φ (i x), by simpa using e (i 1) 1 (by simp [i, Φ, -End.one_def])⟩, fun x y => by simpa using e (i (x * y)) (i x * i y) (by simp [i, Φ])⟩
    fun x y => by simpa using e (i (x + y)) (i x + i y) (by simp [i, Φ]), φ t, fun x y c => by simpa [RingHom.mk'] using e (t * i x) (i y * t) (by simpa [i, t, Φ] using c),
    fun x y => by simpa [i, t, Φ, RingHom.mk'] using h (i x * t * i y)⟩

theorem exists_glue {K : Type} [Field K] (σ : K →+* B) (α β : B →+* N) : ∃ (M : Type) (_ : Ring M) (_ : Norm M) (_ : Neumann M) (j : N →+* M) (τ : M),
    (∀ b, j (α b) * τ = τ * j (β b)) ∧ ∀ p q c, (∀ t : System B, c ≤ exc (N ∙ p) (t.space α) + rdim N (img (t.space β) q)) → c ≤ ‖j p * τ * j q‖ := by
  obtain ⟨k, _, h⟩ := exists_prime K
  obtain ⟨⟨_⟩, -⟩ := h B σ
  obtain ⟨⟨_⟩, _⟩ := h N (α.comp σ)
  have lin (α : B →+* N) (c : k) : act ((own N).comp α.op) (algebraMap k Bᵐᵒᵖ c) = c • 𝟙 _ :=
    point_ext ((congrArg (1 * · c) (Subsingleton.elim (α.comp (algebraMap k B)) (algebraMap k N))).trans (Algebra.commutes c (1 : N)).symm)
  obtain ⟨g, τ, gen⟩ := FormsAsCovers.Hall.exists_genericMap _ _ k (lin α) (lin β)
  obtain ⟨E, τ, gen⟩ := gen.exists_self
  obtain ⟨M, j, t, comm, r⟩ := exists_adjoin k (FormsAsCovers.Hall.mapAction (own N) E.J.toFunctor) τ (by rw [len_obj E.J.toFunctor, one_mul]; exact realDim_self)
  refine ⟨Mᵐᵒᵖ, _, _, inferInstance, j.op.comp (RingEquiv.opOp N).toRingHom, op t, fun b => congrArg op (comm (op (α b)) (op (β b)) (gen.comm (op b))), fun p q c h => ?_⟩
  refine (gen.le_rank (act (own N) (op p)) (act (own N) (op q)) fun a b => (h ⟨(a · |>.unop), .of fun i k => (b k i).unop⟩).trans_eq ?_).trans_eq
    ((r (op q) (op p)).trans (congrArg _ (mul_assoc ..)))
  rw [rank_modulo, ← range_solved, ← range_solved, Spaces.rank_eq, LinearMap.span_singleton_eq_range, img, ← LinearMap.range_comp]; rfl

end GaussianCohomology.Formula.Glue
