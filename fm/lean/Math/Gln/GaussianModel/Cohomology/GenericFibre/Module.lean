import Gln.GaussianModel.Cohomology.GenericFibre.FibreRing
import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.ApproximateLocalisation
import Gln.GaussianModel.Cohomology.Classes.BaseChange.GroundRing
import Gln.GaussianModel.Cohomology.Classes.BaseChange.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Function Filter TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {R R' : Type} [OpField R] [OpField R'] [Algebra k R] [Algebra k R']
  [Algebra K R']

variable (X Y R R') in
structure Setting where
  {σ : Type}
  [fintype : Fintype σ]
  {j : Variety.Map Y X}
  [linear : j.Linear]
  {x : X.System (Option σ)}
  {t : σ → K}
  {i : R →ₒ[k] R'}
  fibre : j.GenericFibre x t
  rational : IsRational K i

attribute [instance] Setting.fintype Setting.linear

namespace Setting
variable (S : Setting X Y R R') {M N : X.Rep R} {M' N' : Y.Rep R'} {g : X.G} {ε : ℝ}

structure Over (M : X.Rep R) (M' : Y.Rep R') where
  lin : M →ₛₗ[S.j.ring] M'
  act (r : R) (m : M) : lin (M.act r m) = M'.act (S.i r) (lin m)
  mem {g : X.G} {m : M} : m ∈ M.deg g → lin m ∈ M'.deg (S.j.deg g)

attribute [simp] Over.act

@[simp] theorem deg_val : S.j.deg S.x.deg = 0 := S.fibre.deg_val

variable {S} in
@[simps] def Over.comp (φ : S.Over M M') (u : M' ⟶ N') : S.Over M N' := ⟨u.mod.hom.comp φ.lin, by simp, fun h => u.mod.map_mem (φ.mem h)⟩

variable {S} in
@[simps] def Over.after (φ : S.Over N M') (u : M ⟶ N) : S.Over M M' := ⟨φ.lin.comp u.mod.hom, by simp, fun h => φ.mem (u.mod.map_mem h)⟩

structure IsGen (φ : S.Over M M') : Prop where
  span (v : M') : v ∈ Submodule.span R' (.range φ.lin)
  lift {T : Type} [AddCommGroup T] [Module R' T] (f : M →ₛₗ[(S.i.alg : R →+* R')] T) :
    (∀ a m, f (S.x.val a • m) = algebraMap K R' (a.elim 1 S.t) • f m) → ∃ g : M' →ₗ[R'] T, ∀ m, g (φ.lin m) = f m

namespace IsGen
variable {S} {φ : S.Over M M'} (h : S.IsGen φ)
include h

@[elab_as_elim] theorem induction {C : M' → Prop} (v : M') (of : ∀ (y : R') m, C (M'.act y (φ.lin m))) (add : ∀ v w, C v → C w → C (v + w)) : C v :=
  Submodule.closure_induction (p := fun v _ => C v) (by simpa using of 0 0) (fun _ _ _ _ => add _ _) (by rintro y _ ⟨m, rfl⟩; exact of y m) (h.span v)

theorem hom_ext {u v : M' ⟶ N'} (e : ∀ m, u (φ.lin m) = v (φ.lin m)) : u = v :=
  Variety.Rep.hom_ext fun w => h.induction w (by simp [e]) (by simp +contextual)

theorem exists_desc (ψ : S.Over M N') : ∃ u : M' ⟶ N', ∀ m, u (φ.lin m) = ψ.lin m := by
  obtain ⟨f, e⟩ := h.lift (T := N') ⟨ψ.lin.toAddHom, ψ.act⟩ fun a m => show ψ.lin _ = _ • ψ.lin m by simp [S.fibre.ring_val]
  replace e m : f (φ.lin m) = ψ.lin m := e m
  have act y v : f (M'.act y v) = N'.act y (f v) := f.map_smul y v
  have proj b v : f (M'.proj b v) ∈ N'.deg b := by
    refine h.induction v (fun y => M.toMod.induction (fun g m hm => ?_) (by simp +contextual [add_mem])) (by simp +contextual [add_mem])
    rw [M'.proj_eq_ite (M'.act_mem y (φ.mem hm))]
    split_ifs with q
    exacts [by rw [act, e, ← q]; exact N'.act_mem y (ψ.mem hm), by simp]
  refine ⟨⟨⟨⟨f.toAddHom, fun b v => show f (b • v) = b • f v from ?_⟩, fun {b v} m => by simpa [M'.proj_of_mem m] using proj b v⟩, act⟩, e⟩
  refine S.fibre.induction b (fun c a => ?_) (by simp +contextual [add_smul])
  rw [smul_assoc, smul_assoc, f.map_smul_of_tower]
  refine congrArg _ (h.induction v (fun y m => ?_) (by simp +contextual))
  rw [← (M'.act y).map_smul, ← φ.lin.map_smulₛₗ, act, act, e, e]; simp

theorem exists_iso {ψ : S.Over M N'} (h' : S.IsGen ψ) : ∃ u : M' ≅ N', ∀ m, u.hom (φ.lin m) = ψ.lin m :=
  let ⟨u, a⟩ := h.exists_desc ψ; let ⟨v, b⟩ := h'.exists_desc φ
  ⟨⟨u, v, h.hom_ext (by simp [a, b]), h'.hom_ext (by simp [a, b])⟩, a⟩

end IsGen

theorem isGen_pull {E : (X.extend K).Rep R'} {u : M → E} (c : Rep.IsChange (X.extendMap K) (S.i.alg : R →+* R') M E u) :
    ∃ φ : S.Over M (E.pull S.j.toExtend), S.IsGen φ := by
  obtain ⟨M', p, act, mem, surj, ker, eq⟩ : ∃ (M' : Y.Rep R') (p : E →ₛₗ[S.j.toExtend.ring] M'), (∀ y m, p (E.act y m) = M'.act y (p m)) ∧
      (∀ {g m}, m ∈ E.deg g → p m ∈ M'.deg (S.j.deg g)) ∧ Surjective p ∧ p.ker = RingHom.ker S.j.toExtend.ring • ⊤ ∧ E.pull S.j.toExtend = M' :=
    ⟨E.pull S.j.toExtend, S.j.toExtend.toPull E, fun _ _ => rfl, S.j.toExtend.toPull_mem, S.j.toExtend.toPull_surjective S.fibre.surjective _,
      S.j.toExtend.ker_toPull S.fibre.surjective _, rfl⟩
  rw [eq]
  let q : E →ₗ[R'] M' := ⟨p.toAddHom, act⟩
  refine ⟨⟨⟨⟨p ∘ u, by simp [c.add]⟩, fun a m => ?_⟩, by simp [c.act, act], fun h => mem (c.mem h)⟩, surj.forall.2 fun v => ?_, fun f hf => ?_⟩
  · exact (congrArg p (c.smul a m)).trans ((p.map_smulₛₗ ..).trans (by rw [Map.toExtend_extendMap_ring]; rfl))
  · exact c.induces.induced.induction v (fun y m => Set.mem_of_eq_of_mem (q.map_smul y _) (Submodule.smul_mem _ y (Submodule.subset_span ⟨m, rfl⟩)))
      fun _ _ a b => by rw [map_add]; exact add_mem a b
  obtain ⟨g, e⟩ : ∃ g : E →ₗ[R'] _, ∀ m, g (u m) = f m := ⟨_, c.induces.induced.lift_apply f⟩
  let I : Ideal (X.extend K).A := ⟨⟨⟨{a | ∀ v, g (a • v) = 0}, by simp +contextual [add_smul]⟩, by simp⟩, fun b a h v => by
    rw [smul_eq_mul, mul_comm, mul_smul]; exact h _⟩
  have le := S.fibre.ker_le (I := I) fun a v => by
    refine c.induces.induced.induction v (fun y m => show g (_ • y • u m) = 0 from ?_) fun _ _ a b => by rw [smul_add, map_add, a, b, add_zero]
    rw [smul_comm, g.map_smul, sub_smul, ← c.smul, algebraMap_smul, ← algebraMap_smul R' (a.elim 1 S.t), map_sub, g.map_smul, e, e, hf, sub_self, smul_zero]
  have z : q.ker ≤ g.ker := fun v h => Submodule.smul_induction_on (ker.le h) (fun a m v _ => le m v) fun _ _ => add_mem
  exact ⟨q.ker.liftQ g z ∘ₗ (q.quotKerEquivOfSurjective surj).symm, fun m =>
    (congrArg (q.ker.liftQ g z) (q.quotKerEquivOfSurjective_symm_apply surj (u m))).trans (e m)⟩

variable [IsScalarTower k K R']

theorem changes : (X.extendMap K).Changes (S.i.alg : R →+* R') := (ground_extend K X).changes_alg _

theorem exists_gen : ∃ (F : X.Rep R ⥤ Y.Rep R') (φ : ∀ M, S.Over M (F.obj M)), (∀ M, S.IsGen (φ M)) ∧
    ∀ {M N} (u : M ⟶ N) m, F.map u ((φ M).lin m) = (φ N).lin (u m) := by
  obtain ⟨F, φ, h⟩ : ∃ (F : X.Rep R → Y.Rep R') (φ : ∀ M, S.Over M (F M)), ∀ M, S.IsGen (φ M) := by
    choose E u c using Rep.exists_change S.changes
    choose φ h using fun M => S.isGen_pull (c M)
    exact ⟨_, φ, h⟩
  choose f e using fun M N (u : M ⟶ N) => (h M).exists_desc ((φ N).after u)
  exact ⟨⟨F, f _ _, fun M => (h M).hom_ext (by simp [e]), fun _ _ => (h _).hom_ext (by simp [e])⟩, φ, h, e _ _⟩

@[irreducible] def gen : X.Rep R ⥤ Y.Rep R' := S.exists_gen.choose

theorem exists_toGen : ∃ φ : ∀ M, S.Over M (S.gen.obj M), (∀ M, S.IsGen (φ M)) ∧ ∀ {M N} (u : M ⟶ N) m, S.gen.map u ((φ M).lin m) = (φ N).lin (u m) := by
  unfold gen; exact S.exists_gen.choose_spec

def toGen (M : X.Rep R) : S.Over M (S.gen.obj M) := S.exists_toGen.choose M
theorem isGen (M : X.Rep R) : S.IsGen (S.toGen M) := S.exists_toGen.choose_spec.1 M
@[simp] theorem map_toGen (u : M ⟶ N) (m : M) : S.gen.map u ((S.toGen M).lin m) = (S.toGen N).lin (u m) := S.exists_toGen.choose_spec.2 u m

instance : S.gen.Additive := ⟨(S.isGen _).hom_ext (by simp)⟩

def poly (M : X.Rep R) : R ⊗[k] MvPolynomial S.σ k →ₐ[k] Module.End X.A M :=
  Algebra.TensorProduct.lift M.act ((IsScalarTower.toAlgHom k X.A _).comp (MvPolynomial.aeval fun a => S.x.val (some a))) fun _ _ => (Algebra.commutes ..).symm

omit [IsScalarTower k K R'] in
@[simp] theorem poly_tmul (r : R) (p) (m : M) : S.poly M (r ⊗ₜ p) m = M.act r ((p.aeval fun a => S.x.val (some a)) • m) := rfl

omit [IsScalarTower k K R'] in
theorem map_poly (u : M ⟶ N) (q) (m : M) : u (S.poly M q m) = S.poly N q (u m) := by induction q using TensorProduct.inductionOn <;> simp [*]

variable {S} in
theorem Over.poly (φ : S.Over M M') (q) (m : M) : φ.lin (S.poly M q m) = evAt S.i S.t q • φ.lin m := by
  have (p : MvPolynomial S.σ k) : S.j.ring (p.aeval fun a => S.x.val (some a)) = algebraMap K Y.A (p.aeval S.t) := by
    induction p using MvPolynomial.induction_on <;> simp [Map.Linear.commutes, S.fibre.ring_val, *]
  induction q using TensorProduct.inductionOn <;> simp [Variety.Rep.smul_def, -MvPolynomial.map_aeval, *]

theorem exists_near (v : S.gen.obj M) (pos : 0 < ε) : ∃ (y : R') (m : M), IsUnit y ∧ wt R' (v - y • (S.toGen M).lin m) < ε :=
  let _ := Module.compHom M (S.poly M).toRingHom
  (nearFrac_evAt S.rational S.fibre.vars).exists_near ⟨(S.toGen M).lin.toAddHom, (S.toGen M).poly⟩ ((S.isGen M).span v) pos

theorem exists_poly_eq {m : M} (l : wt R' ((S.toGen M).lin m) < ε) :
    ∃ y q n, IsUnit y ∧ S.poly M q m = S.x.val none • n - n ∧ ‖1 - y * evAt S.i S.t q‖ < ε := by
  let _ := Module.compHom M (S.poly M).toRingHom
  let d : M →ₗ[R ⊗[k] MvPolynomial S.σ k] M := ⟨⟨(S.x.val none • ·), smul_add _⟩, fun q m => ((S.poly M q).map_smul _ m).symm⟩ - .id
  obtain ⟨y, q, u, z, l⟩ := (nearFrac_evAt S.rational S.fibre.vars).exists_smul_eq_zero (m := d.range.mkQ m) (ε := ε) fun f => by
    let F := f.comp d.range.mkQ
    have p q m : F (S.poly M q m) = evAt S.i S.t q * F m := F.map_smulₛₗ q m
    obtain ⟨g, e⟩ := (S.isGen M).lift ⟨F.toAddHom, fun r m => by simpa [Variety.Rep.smul_def] using p (r ⊗ₜ 1) m⟩ fun a m => by
      cases a with
      | some a => simpa [Algebra.smul_def] using p (1 ⊗ₜ .X a) m
      | none => simpa using show F _ = F m from congrArg f ((Submodule.Quotient.eq _).2 ⟨m, rfl⟩)
    exact (by simpa only [e, wt_self] using! wt_map_le g ((S.toGen M).lin m) : ‖F m‖ ≤ _).trans_lt l
  obtain ⟨n, e⟩ := (Submodule.Quotient.mk_eq_zero d.range (x := q • m)).1 z
  exact ⟨y, q, n, u, e.symm, l⟩

theorem exists_cycle (d : M ⟶ N) {v : S.gen.obj M} (l : wt R' (S.gen.map d v) < ε) :
    ∃ (y : R') (m : M), IsUnit y ∧ d m = 0 ∧ wt R' (v - y • (S.toGen M).lin m) < ε := by
  obtain ⟨y, m, u, a⟩ := S.exists_near v (half_pos (sub_pos.2 l))
  obtain ⟨y', q, n, u', e, b⟩ := S.exists_poly_eq (m := d m) (ε := (ε + wt R' (S.gen.map d v)) / 2) <| by
    have c := wt_map_le (S.gen.map d).lin (v - y • (S.toGen M).lin m)
    have := (wt_smul_le u.unit⁻¹.1 _).trans (wt_sub_le (R := R') ((S.gen.map d).lin v) ((S.gen.map d).lin (v - y • (S.toGen M).lin m)))
    rw [← map_sub, sub_sub_cancel, ← map_smul, smul_smul, u.val_inv_mul, one_smul] at this
    simp only [Rep.Hom.lin_apply, map_toGen] at this c
    linarith
  obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 <| S.fibre.eq_zero_of_fixed (.coker d.mod) (m := Submodule.Quotient.mk n) <|
    (Submodule.Quotient.eq _).2 ⟨_, (S.map_poly d q m).trans e⟩
  refine ⟨y * y', S.poly M q m - (S.x.val none • w - w), u.mul u', by simp [map_poly, e], ?_⟩
  have : v - (y * y') • (S.toGen M).lin (S.poly M q m - (S.x.val none • w - w)) =
      v - y • (S.toGen M).lin m + y • (1 - y' * evAt S.i S.t q) • (S.toGen M).lin m := by
    simp [S.fibre.ring_none, Over.poly, mul_smul, sub_smul, smul_sub]
  grw [this, wt_add_le, wt_smul_le y, wt_smul_le_rank]
  linarith

end Setting
end GaussianCohomology.Extend
