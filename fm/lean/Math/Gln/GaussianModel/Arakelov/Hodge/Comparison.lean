import Gln.GaussianModel.Arakelov.Hodge.Pullback
import Gln.GaussianModel.Arakelov.Hodge.SymmetryUniqueness

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Arakelov.Statement Filter Topology

section
variable {X : Factor}

section
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

instance instMovingTensorUnitObj : (𝟙_ Obj).Moving := ⟨nofun⟩

theorem exists_point (x : X.points Qbar) : ∃ g : 𝟙_ Obj ⟶ obj X, (∀ j, form g j = algebraMap Qbar _ (x.1.rep j)) ∧
    (X.d.factorial : ℝ) • (1 - γ.cl (obj X).var ({(vanishing {x} 1, 1)} : Problem X.blocks F Unit)) = Λ.push g.map 1 := by
  obtain ⟨v, e⟩ := exists_pt (exists_rep x) x.2
  let g : 𝟙_ Obj ⟶ obj X := { map := v.fromPoint, linear := ⟨v.eval.commutes⟩, moderate := ⟨0, fun _ _ => Variety.Generated.zero⟩ }
  have := g.linear
  have := g.moderate
  have : g.map.IsClosedImmersion := inferInstanceAs v.fromPoint.IsClosedImmersion
  have val (j) : form g j = algebraMap Qbar _ (x.1.rep j) := congrFun e j
  have : Nonempty (𝟙_ Obj).Pt := ⟨v.map (CartesianMonoidalCategory.toUnit (obj X)).map⟩
  have range : Set.range (image g) = {x} := Set.range_eq_singleton fun w => image_eq ⟨1, fun j => (congrArg w.eval (val j)).trans (by simp)⟩
  refine ⟨g, val, ?_⟩
  rw [← range, (cl_vanishing γ g 1).2]
  have lim : Tendsto (fun i => ∏ k ∈ .range X.d, (1 + (k : ℕ) * (γ.n i : ℝ)⁻¹)) γ.filter (𝓝 1) := by
    simpa using tendsto_finsetProd (.range X.d) fun (k : ℕ) _ => ((SubvarietyCycleClass.tendsto_inv γ).const_mul (k : ℝ)).const_add 1
  refine (((Germs.LimCl.one.sub (lim_power _ γ 1)).const_smul _).unique ((Germs.LimCl.one.push g.map).smul lim) fun i => ?_).trans (one_smul ..)
  obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 (γ.pos i)
  have := sub_eq_zero.1 (SubvarietyCycleClass.supported_le (A := ⊥) (fun _ o => (GaussianCohomology.ClassSpace.isAdditive_ord R).null (o.mono fun _ => Nat.not_lt_zero _).null)
    (pow_mem_below R g.map (d := 0) (c := X.d) (by simpa using (obj X).pure) (𝟙_ Obj).pure m))
  rw [one_mul, Nat.ceil_natCast, Blocks.volAt, Blocks.volAt, (obj X).vol, Obj.vol, (normal_scaled γ).dim_unit, e, this, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    ← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range, pow_zero, div_one, dim_obj, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib, Nat.cast_prod]
  congr! 2; push_cast; field_simp

variable {γ} [Algebra Qbar ℂ] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {C : Currents γ} [C.Supports]

set_option maxHeartbeats 800000 in
theorem Currents.point (x : X.points Qbar) {α : DiffForm X 0} {a} (h : Agrees α a) (k : a ∈ cycles (obj X).S 0) :
    X.d.factorial * ((1 - toH γ (γ.cl (obj X).var ({(vanishing {x} 1, 1)} : Problem X.blocks F Unit))) * C.cls (obj X) a).chi = α (algebraMap Qbar ℂ ∘ x.1.rep) ![] := by
  obtain ⟨g, val, e⟩ := exists_point γ x
  let f := Arrow.of (CartesianMonoidalCategory.toUnit (obj X) ≫ g)
  have : f.pull a = α (algebraMap Qbar ℂ ∘ x.1.rep) ![] • 1 := by
    refine ext_values (n := 0) ((f.isMap.scale_pull ..).trans ((congrArg _ (mem_ofDegree.1 h.1)).trans (map_smul ..))) (by simp [mem_ofDegree]) fun y v t => ?_
    obtain ⟨φ, e⟩ := exists_eval t.1
    have eq : f.fn y = up (algebraMap Qbar ℂ ∘ x.1.rep) := funext fun j => (e _ j.2).trans
      ((congrArg (φ.comp (CartesianMonoidalCategory.toUnit (obj X)).map.alg) (val _)).trans (AlgHom.commutes ..))
    rw [map_smul, ← h.2 (tangent_iff.2 ⟨eq ▸ (f.isMap.maps y t.1).1, nofun⟩), ← map_one res]
    induction a; rw [Arrow.pull, IsMap.pull_res, Tangents.value_res, Tangents.value_res]; erw [Tangents.value_res]; simp [Hodge.pull_apply, eq]
  have zero := congrArg (H.pull g) (C.cls_pull f k).symm
  rw [this, map_smul, C.cls_one, map_smul, map_one, H.pull_pull, show g ≫ f.hom = g by simp [f]] at zero
  have key := chi_push_mul γ g 1 (C.cls (obj X) a)
  rw [← e, zero, mul_smul_comm, mul_one, map_smul H.chi, chi_toH, show Λ.chi _ = 1 from (normal_scaled γ).chi_unit] at key
  simpa using key
end

variable (X) in
theorem exists_toForm (n) : ∃ f : DiffForm X n →ₗ[ℂ] Form X.blocks, ∀ {α a}, Agrees α a → f α = a := by
  let G : Submodule ℂ (DiffForm X n × Form X.blocks) :=
    { carrier := {t | Agrees t.1 t.2}
      zero_mem' := agrees_zero
      add_mem' h k := ⟨add_mem h.1 k.1, fun t => (map_add ..).trans congr($(h.2 t) + $(k.2 t))⟩
      smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun t => (map_smul ..).trans (congrArg (c • ·) (h.2 t))⟩ }
  let p : G →ₗ[ℂ] DiffForm X n := .fst .. ∘ₗ G.subtype
  have inj : Function.Injective p := fun s t (e : s.1.1 = t.1.1) => Subtype.ext (Prod.ext e (Agrees.unique s.2 t.2 (by simp [e])))
  obtain ⟨f, e⟩ := LinearMap.exists_leftInverse_of_injective (K := ℂ) (V := G) (V' := DiffForm X n) p (LinearMap.ker_eq_bot_of_injective inj)
  exact ⟨.snd .. ∘ₗ G.subtype ∘ₗ f, fun {α a} h => congrArg (·.1.2) (LinearMap.congr_fun e ⟨(α, a), h⟩)⟩

section
variable {n : ℕ} {α β : DiffForm X n} {a : Form X.blocks}

theorem Agrees.flip (h : Agrees α a) (e : ∀ x v, β x v = α (star x) (star v)) : Agrees β (flip a) := by
  refine ⟨by rw [mem_ofDegree, Hodge.flip, IsMap.scale_pull, map_ofNat, mem_ofDegree.1 h.1, map_smul], fun {x v} t => ?_⟩
  have d (x v : AmbientAffineSpace X.blocks) : fderiv ℝ star x v = star v := DFunLike.congr_fun (starL' ℝ).fderiv v
  have s := tangent_iff.1 t
  have m := (isMap_star _).maps _ s.1
  rw [e, ← h.2 ((tangent_iff (x := star x) (v := star v)).2 ⟨m.1, fun i => by simpa only [d] using! m.2 (s.2 i)⟩)]
  induction a; exact (Ext.pair_map ..).trans ((congrArg (Ext.pair · _) ((congrArg (List.map · _) (funext (d _))).trans (List.map_ofFn ..))))

theorem Agrees.bar (h : Agrees α a) (e : ∀ x v, β x v = conj (α x v)) : Agrees β a.bar :=
  ⟨by simp [mem_ofDegree, mem_ofDegree.1 h.1, map_ofNat], fun t => by rw [e, ← h.2 t]; induction a; rw [Form.bar_res]; exact Ext.pair_bar ..⟩

end
end

variable [Setting] [Algebra Qbar ℂ] {γ : Germs Setting.F Setting.R} {σ : Setting.Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ Setting.modulus σ fun z => Setting.actOp z)

structure Realises (Φ : ∀ X : Factor, Form X.blocks →ₗ[ℂ] T.H X) : Prop where
  mem {X p q a} : Pure p q a → Φ X a ∈ T.deg X (p + q)
  span (X) : Submodule.span ℂ {Φ X a | (a) (p) (q) (_ : Pure p q a)} = ⊤
  exact {X} : ∀ a ∈ exact _, Φ X a = 0
  mul {X p q p' q' a b} : Pure p q a → Pure p' q' b → Φ X (a * b) = Φ X a * Φ X b
  pull {X Y p q a} {g : Morphism X Y} (c : Choice g) : Pure p q a → Φ X (c.pull a) = T.pull g (Φ Y a)
  fubini (X) : Φ X (fubini ()) = T.ω

variable {T} {Φ : ∀ X : Factor, Form X.blocks →ₗ[ℂ] T.H X}

theorem Realises.act (h : Realises T Φ) {z} (one : Setting.modulus z = 1) : Realises T fun X => (T.act z).toLinearMap ∘ₗ Φ X where
  mem k := T.act_mem _ _ _ _ (h.mem k)
  span X := top_unique fun x _ => by
    rw [← show T.act z (T.act z⁻¹ x) = x by rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (T.act z).toLinearMap ((h.span X).ge (x := T.act z⁻¹ x) trivial))
    rintro _ ⟨_, ⟨a, p, q, k, rfl⟩, rfl⟩; exact ⟨a, p, q, k, rfl⟩
  exact a k := by simp [h.exact a k]
  mul a b := by simp [h.mul a b]
  pull c a := by simp [h.pull c a, T.act_pull]
  fubini X := by simp [h.fubini, T.act_ω, one]

theorem Realises.exists_comparison (h : Realises T Φ) (emb : Qbar →+* ℂ) (point : ∀ {X} (x : X.points Qbar) {α : DiffForm X 0} {a}, Agrees α a → Pure 0 0 a →
    X.d.factorial * T.integral ((1 - T.cl (α := Unit) {(vanishing {x} 1, 1)}) * Φ X a) = α (emb ∘ x.1.rep) ![]) :
    ∃ c : Comparison T, ∀ {X n} {α : DiffForm X n} {a}, Agrees α a → c.cls α = Φ X a := by
  choose f e using exists_toForm
  replace e {X n α a} (k : Agrees α a) : (Φ X ∘ₗ f X n) α = Φ X a := congrArg _ (e X n k)
  refine ⟨⟨emb, fun {X n} => Φ X ∘ₗ f X n, fun X n => ?_, fun _ z => (e ⟨zero_mem _, fun t => by simp [z _ _ t]⟩).trans (map_zero _),
    fun k => (exists_same k).elim fun β s => (e (s.d k)).trans (h.exact _ ⟨β, s.1, rfl⟩), fun k l _ w => ?_, fun g _ _ k _ w => ?_, fun {X α} _ w => (e ⟨(fubini_spec _).1, fun {x v} t => ?_⟩).trans (h.fubini X),
    fun x _ k => (exists_same k.2.1).elim fun β s => by rw [e s.agrees]; exact point x s.agrees (s.pure k)⟩, e⟩
  · refine congrFun (((DirectSum.Decomposition.isInternal (T.deg X)).submodule_iSupIndep.le_iff_eq_of_iSup_eq_top
      (f := fun n => .span ℂ {(Φ X ∘ₗ f X n) α | (α) (p) (q) (_ : IsPure p q α)}) (top_unique ((h.span X).ge.trans (Submodule.span_le.2 ?_)))).1 fun n => Submodule.span_le.2 ?_).symm n
    · rintro _ ⟨a, p, q, k, rfl⟩
      exact (exists_pure k.1 k.2).elim fun α k => Submodule.mem_iSup_of_mem (p + q) (Submodule.subset_span ⟨α, p, q, k.1, e k.2⟩)
    · rintro _ ⟨α, p, q, k, rfl⟩
      obtain ⟨β, s⟩ := exists_same k.2.1
      rw [e s.agrees, ← k.1]; exact h.mem (s.pure k)
  · obtain ⟨⟨_, s⟩, _, r⟩ := And.intro (exists_same k.2.1) (exists_same l.2.1)
    rw [e s.agrees, e r.agrees, ← h.mul (s.pure k) (r.pure l)]
    refine e ⟨mul_ofDegree s.agrees.1 r.agrees.1, fun t => mul_left_cancel₀ (by simp [Nat.factorial_ne_zero]) (.trans ?_ (w _ _ t).symm)⟩
    simp only [← s.3 _ t.1, ← r.3 _ t.1]; exact pair_mul (s.2 _) (r.2 _) _
  · obtain ⟨_, s⟩ := exists_same k.2.1
    rw [e s.agrees, e (s.agrees.pull (Classical.arbitrary _) s.1.mem w), h.pull _ (s.pure k)]
  have eq : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rw [(fubini_spec _).2]
  refine .trans ?_ ((w x (v 0) (v 1) (eq.symm ▸ t)).symm.trans (congrArg _ eq))
  change _ = ((metric (S := X.blocks) () (up x) (up (v 0)) (up (v 1))).im : ℂ) / _
  rw [Complex.im_eq_sub_conj]; simp [metric, conj_herm, div_eq_mul_inv]; ring

end Arakelov.Hodge
