import Gln.GaussianModel.Cohomology.GenericFibre.Examples
import Gln.GaussianModel.Cohomology.Classes.BaseChange.Basic
import Gln.GaussianModel.Cohomology.Classes.BaseChange.Main
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.AbelianCategory
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.PullbackPushforward
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProjectiveBundle

noncomputable section
open RamanujanBound Variety GaussianCohomology Function CategoryTheory Filter Topology

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' W : Variety k} {Y Y' : Variety K} {σ : Type}
  {j : Map Y X} [j.Linear] {j' : Map Y' X'} [j'.Linear] {x : X.System (Option σ)} {x' : X'.System (Option σ)} {t : σ → K}

theorem GaussianCohomology.Extend.ext_extend {p q : Map Y (X.extend K)} [p.Linear] [q.Linear] (e : (X.extendMap K).comp p = (X.extendMap K).comp q) : p = q :=
  (ground_extend K X).ext e (by simp only [Map.Linear.commutes, implies_true])

theorem GaussianCohomology.Extend.baseChange_toExtend (f : Map X W) [f.Linear] : (f.baseChange K).comp j.toExtend = (f.comp j).toExtend :=
  ext_extend (congr($((f.comp (X.extendMap K)).extendMap_toExtend).comp j.toExtend).trans
    (congr(f.comp $(j.extendMap_toExtend)).trans (Map.extendMap_toExtend _).symm))

theorem GaussianCohomology.Extend.toExtend_comp (g : Map Y' Y) [g.Linear] : j.toExtend.comp g = (j.comp g).toExtend :=
  ext_extend (congr($(j.extendMap_toExtend).comp g).trans (Map.extendMap_toExtend _).symm)

open Extend

namespace RamanujanBound.Variety.Map.GenericFibre
variable (h : j.GenericFibre x t)
include h

theorem acyclic (V : X.Mod) : j.toExtend.Acyclic .univ ((X.extendMap K).pull V) := by
  have s V : Tor.Short ((X.extendMap K).pullMap (Tor.toCover V)) ((X.extendMap K).pullMap (Tor.toBase V)) := have s := Tor.short_cover V
    ⟨((ground_extend K X).toPull (Tor.syz V)).induced.injective ((ground_extend K X).toPull (Tor.cover V)).induced (f := (Tor.toCover V).hom.restrictScalars k)
      (f' := ((X.extendMap K).pullLin (Tor.toCover V).hom).restrictScalars K) (fun _ => rfl) s.inj, pullLin_exact _ s.exact s.surj, pullLin_surjective _ s.surj⟩
  have a V : j.toExtend.Acyclic .univ ((X.extendMap K).pull (Tor.cover V)) := RightExact.acyclic_of_flat inferInstance
  intro i
  induction i generalizing V with
  | succ i ih => exact ((a V).like_shift (s V) i).disjoint_iff.2 (ih _)
  | zero =>
    refine ((a V).like_ker (s V)).disjoint_iff.2 (injOn_iff_disjoint.1 (.of_injective ((Mod.mono_iff _).1 ?_)))
    let e M := (X.extendMap K).pullComp M j.toExtend j.extendMap_toExtend
    have := (Mod.mono_iff (j.pullMap (Tor.toCover V))).2 (h.injective_pull _ (Tor.short_cover V).inj)
    have : j.toExtend.pullMap ((X.extendMap K).pullMap (Tor.toCover V)) = (e _).inv ≫ j.pullMap (Tor.toCover V) ≫ (e _).hom :=
      (Iso.eq_inv_comp _).2 (j.pull_ext fun m => congr(j.toExtend.pullLin _ $(pullComp_toPull _ _ _ j.extendMap_toExtend m)).trans
        (pullComp_toPull _ _ _ j.extendMap_toExtend (Tor.toCover V m)).symm)
    exact (congrArg Mono this).mpr inferInstance

theorem independent (f : Map X' X) [f.Linear] : (f.baseChange K).Independent j.toExtend := .symm <| .of_lines fun g => by
  have c (X : Variety k) : (X.extendMap K).Changes (algebraMap k K) := ⟨_, ground_extend K X, fun _ => rfl⟩
  let O {k : Type} [Field k] (X : Variety k) : X.Rep k := ⟨X.O, Algebra.ofId .., fun c _ _ => Submodule.smul_mem _ c⟩
  have : Rep.IsChange (X'.extendMap K) (algebraMap k K) (O X') (O _) (X'.extendMap K).ring :=
    ⟨c X', (X'.extendMap K).ring.map_mul, (X'.extendMap K).map_mem, (ground_extend K X').induces⟩
  obtain ⟨v, d, -⟩ := (this.twist g).exists_push (c X) f (f.baseChange K) (extendMap_toExtend _).symm
  have p := ((ground_extend K X).toPull (f.push (X'.O.twist g))).induced
  have q {E : X.Rep k} {E' : (X.extend K).Rep K} {v : E → E'} (d : Rep.IsChange (X.extendMap K) (algebraMap k K) E E' v) :
      @Induces k K E E' _ _ _ E.base _ E'.base (algebraMap k K) v := by
    have same {k : Type} [Field k] {X : Variety k} (E : X.Rep k) : E.base = E.instModuleCarrier :=
      Module.ext' _ _ fun c m => (LinearMap.congr_fun (E.act.commutes c) m).symm
    rw [same E, same E']; exact d.induces
  have q : Induces (M := f.push (X'.O.twist g)) (M' := (f.baseChange K).push ((X'.extend K).O.twist g)) (algebraMap k K) v := q d
  let e : _ →ₗ[(X.extend K).A] (f.baseChange K).push ((X'.extend K).O.twist g) := (X.extendMap K).descLin (M := f.push (X'.O.twist g)) d.lin
  exact acyclic_of_equiv _ (h.acyclic (f.push (X'.O.twist g))) (LinearEquiv.ofBijective e
    ⟨p.injective q.induced (f := .id) (f' := e.restrictScalars K) (descLin_toPull _ d.lin) injective_id,
      p.surjective q.induced (f := .id) (f' := e.restrictScalars K) (descLin_toPull _ d.lin) surjective_id⟩).symm

theorem cartesian (h' : j'.GenericFibre x' t) {f : Map X' X} {f' : Map Y' Y} [f.Linear] [f'.Linear] (w : f.comp j' = j.comp f')
    (d : x'.deg = f.deg x.deg) (r : ∀ a, x'.val a = f.ring (x.val a)) : (f.baseChange K).Cartesian j.toExtend f' j'.toExtend := by
  have wd g : j'.deg (f.deg g) = f'.deg (j.deg g) := congr(($w).deg g)
  have comm : (f.baseChange K).comp j'.toExtend = j.toExtend.comp f' := by simp only [baseChange_toExtend, toExtend_comp (j := j), w]
  refine ⟨comm, .mk' (CommRingCat.hom_ext congr(($comm).ring)) (fun _ _ _ e _ => CommRingCat.hom_ext ((RingHom.cancel_right h'.surjective).1 congr(($e).hom)))
    fun T a b e => ?_, fun {a} (p : f.deg a = 0) q => ?_, fun {b c} (e : j'.deg b = _) => ?_, fun g => (h'.deg_surjective g).imp fun _ e => ⟨0, by simpa using! e⟩,
    Ideal.mul_le_inf.trans (inf_le_left.trans (((Ideal.map_map ..).trans congr(X'.irr.map $(j'.extendMap_toExtend).ring)).trans_le h'.irr_le))⟩
  · have e z : a.hom ((f.baseChange K).ring z) = b.hom (j.toExtend.ring z) := congr(($e).hom z)
    have le : RingHom.ker j'.toExtend.ring ≤ RingHom.ker a.hom := h'.ker_le fun i => by
      simpa only [map_sub, toExtend_extendMap_ring, Map.Linear.commutes, h.ring_val, Algebra.algebraMap_self_apply, sub_self, map_zero, r, RingHom.mem_ker]
        using! e ((X.extendMap K).ring (x.val i) - algebraMap K _ (i.elim 1 t))
    have q := j'.toExtend.ring.liftOfSurjective_comp_apply h'.surjective ⟨a.hom, le⟩
    exact ⟨CommRingCat.ofHom (j'.toExtend.ring.liftOfSurjective h'.surjective ⟨a.hom, le⟩), CommRingCat.hom_ext (RingHom.ext q),
      CommRingCat.hom_ext (RingHom.ext (h.surjective.forall.2 fun z => (congrArg (j'.toExtend.ring.liftOfSurjective h'.surjective ⟨a.hom, le⟩)
        congr(($comm).ring z)).symm.trans ((q _).trans (e z))))⟩
  · obtain ⟨n, rfl⟩ := h.deg_eq_zero.1 q
    obtain rfl : n = 0 := by simpa [← d, h'.ne_zero] using p
    exact zero_smul ..
  · obtain ⟨a, rfl⟩ := h.deg_surjective c
    obtain ⟨n, q⟩ := (h'.deg_eq_zero (g := (show X'.G from b) - f.deg a)).1 (by rw [map_sub, e, wd, sub_self])
    exact ⟨(a + n • x.deg : X.G), show f.deg _ = _ by rw [map_add, map_zsmul, ← d, q, add_sub_cancel], show j.deg _ = _ by simp [h.deg_val]⟩

theorem exists_base [Finite σ] : ∃ (p : Map (point K) (space k (Option σ))) (z : _) (_ : p.Linear), p.GenericFibre z t ∧ x.map.comp j = p.comp Y.toPoint ∧
    x.deg = x.map.deg z.deg ∧ ∀ a, x.val a = x.map.ring (z.val a) := by
  obtain ⟨p, z, l, g, d, r⟩ := exists_point h.vars
  have e a : x.val a = x.map.ring (z.val a) := r ▸ (MvPolynomial.aeval_X ..).symm
  refine ⟨p, z, l, g, Map.ext (MvPolynomial.ringHom_ext (fun c => (Linear.commutes (f := x.map.comp j) c).trans (Linear.commutes (f := p.comp Y.toPoint) c).symm)
    fun a => ?_) (AddMonoidHom.ext fun (n : ℤ) => show j.deg (n • x.deg) = 0 by simp [h.deg_val]), d ▸ (one_zsmul _).symm, e⟩
  rw [← r]
  exact congr(j.ring $(e a)).symm.trans ((h.ring_val a).trans congr(algebraMap K Y.A $(g.ring_val a)).symm)

theorem finiteTor [Finite σ] [X.Projective] [Y.Projective] : j.toExtend.FiniteTor := by
  obtain ⟨p, z, _, g, w, d, r⟩ := h.exists_base
  exact (g.cartesian h w d r).finiteTor (g.independent _)

end RamanujanBound.Variety.Map.GenericFibre

variable [X.Projective] [X'.Projective] [W.Projective] [Y.Projective] [Y'.Projective]
  {R R' S : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring R'] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R'] [Norm R'] [Neumann R']
  [Ring S] [Algebra k S] [Algebra K S] [IsScalarTower k K S] [Norm S] [Neumann S] (φ : R →ₐ[k] R')

omit [X.Projective] [Norm R] [Neumann R] [Norm R'] [Neumann R'] in
private theorem changes : (X.extendMap K).Changes (φ : R →+* R') := (ground_extend K X).changes_alg φ

namespace GaussianCohomology.ClassSpace
variable (j)

def generic (φ : R →ₐ[k] R') : ClassSpace X R →L[ℝ] ClassSpace Y R' := pull j.toExtend ∘L change (X.extendMap K) (φ : R →+* R')

omit [IsScalarTower k K R'] in
theorem generic_apply (a : ClassSpace X R) : generic j φ a = pull j.toExtend (change (X.extendMap K) (φ : R →+* R') a) := rfl

theorem generic_eq {e : Map Y' X} (g : e.Ground (algebraMap k K)) (p : Map Y Y') [p.Linear] [p.FiniteTor] (w : e.comp p = j) (a : ClassSpace X R) :
    generic j φ a = pull p (change e (φ : R →+* R') a) := by
  subst w
  have : e.Linear := ⟨g.commutes⟩
  obtain ⟨q, w, l⟩ := g.exists_lift (.id K) (X.extendMap K) Map.Linear.commutes
  have : q.Linear := ⟨l⟩
  have : e.toExtend.FiniteTor := .of_inverse (e := q) (ext_extend (congr($(e.extendMap_toExtend).comp q).trans w))
    (g.ext (congr(($w).comp e.toExtend).trans e.extendMap_toExtend) Map.Linear.commutes)
  rw [generic_apply, ← toExtend_comp, ← pull_pull, ← change_pull (changes φ) (g.changes_alg φ) (.id X) _ e.extendMap_toExtend.symm, pull_id]

variable [j.toExtend.FiniteTor]

theorem generic_twist (g : X.G) (a : ClassSpace X R) : generic j φ (twist g a) = twist (j.deg g) (generic j φ a) := by
  rw [generic_apply, change_twist (changes φ), pull_twist]; rfl

theorem generic_one : generic j φ 1 = 1 := by rw [generic_apply, change_one (changes φ), pull_one]

theorem map_generic (ψ : R' →ₐ[K] S) (a : ClassSpace X R) : map ψ (generic j φ a) = generic j ((ψ.restrictScalars k).comp φ) a := by
  rw [generic_apply, map_pull, map_change (changes φ)]; rfl

theorem pull_generic (g : Map Y' Y) [g.Linear] [g.FiniteTor] (a : ClassSpace X R) : pull g (generic j φ a) = generic (j.comp g) φ a := by
  rw [generic_apply, pull_pull, toExtend_comp]; rfl

theorem generic_pull (f : Map X W) [f.Linear] [f.FiniteTor] [(f.baseChange K).FiniteTor] (a : ClassSpace W R) : generic j φ (pull f a) = generic (f.comp j) φ a := by
  rw [generic_apply, change_pull (changes φ) (changes φ) f (f.baseChange K) (Map.extendMap_toExtend _).symm, pull_pull, baseChange_toExtend]; rfl

end GaussianCohomology.ClassSpace

theorem GaussianCohomology.Extend.tendsto_choose (N : ℕ) (n : ℤ) : Tendsto (fun u : ℕ => ((Ring.choose (u + n : ℤ) N : ℤ) : ℝ) / vol N u) atTop (𝓝 1) := by
  have := tendsto_finsetProd (.range N) fun i _ => (tendsto_const_div_atTop_nhds_zero_nat (n - i : ℝ)).const_add 1
  simp only [add_zero, Finset.prod_const_one] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun u p => ?_)
  have e := Ring.descPochhammer_eq_factorial_smul_choose (u + n : ℤ) N
  rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range, nsmul_eq_mul'] at e
  simp only [vol, div_div_eq_mul_div, one_add_div (show (u : ℝ) ≠ 0 by positivity), Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, add_sub]
  exact congrArg (· / _) (by simpa using congrArg (Int.cast (R := ℝ)) e)

namespace RamanujanBound.Variety.Map.GenericFibre
variable [Finite σ] (h : j.GenericFibre x t)
include h

theorem generic_ord {V : X.Mod} (c : X.Coherent V) : ClassSpace.generic j φ (.ord R V) = .ord R' (j.pull V) := by
  have := h.finiteTor
  rw [ClassSpace.generic_apply, ClassSpace.change_ord (changes φ) c, ClassSpace.pull_ord_of_acyclic _ (c.pull _) (h.acyclic V), ClassSpace.ord_congr ((X.extendMap K).pullComp V _ j.extendMap_toExtend)]

theorem generic_push (h' : j'.GenericFibre x' t) {f : Map X' X} {f' : Map Y' Y} [f.Linear] [f'.Linear] (w : f.comp j' = j.comp f')
    (d : x'.deg = f.deg x.deg) (r : ∀ a, x'.val a = f.ring (x.val a)) (a : ClassSpace X' R) : ClassSpace.generic j φ (ClassSpace.push f a) = ClassSpace.push f' (ClassSpace.generic j' φ a) := by
  have := h.finiteTor
  rw [ClassSpace.generic_apply, ClassSpace.change_push (changes φ) (changes φ) f (f.baseChange K) (extendMap_toExtend _).symm,
    ClassSpace.pull_push (h.cartesian h' w d r) (h.independent f)]; rfl

theorem generic_push_of_disjoint (f : Map X' X) [f.Linear] (n : ∀ y z, j.pt y ≠ f.pt z) (a : ClassSpace X' R) : ClassSpace.generic j φ (ClassSpace.push f a) = 0 := by
  have := h.finiteTor
  rw [ClassSpace.generic_apply, ClassSpace.change_push (changes φ) (changes φ) f (f.baseChange K) (extendMap_toExtend _).symm, ClassSpace.pull_push_of_disjoint]
  exact fun y z e => n y ((X'.extendMap K).pt z) (by simpa only [← pt_comp, extendMap_toExtend] using congrArg (X.extendMap K).pt e)

theorem exists_chi (a : ClassSpace X R) : ∃ c : Fin (Nat.card σ + 1) → ℝ, ClassSpace.chi (ClassSpace.generic j φ a) = ∑ i, c i ∧
    ∀ u : ℤ, ClassSpace.chi (ClassSpace.twist (u • x.deg) a) = ∑ i, c i * (Ring.choose (u + (i + Nat.card σ : ℤ)) (Nat.card σ) : ℤ) := by
  obtain ⟨p, z, _, g, w, d, r⟩ := h.exists_base
  have := g.finiteTor
  obtain ⟨c, e⟩ := (ClassSpace.bijective_space (Finite.card_option (α := σ))).2 (ClassSpace.push x.map a)
  refine ⟨c, ?_, fun u => ?_⟩
  · rw [← ClassSpace.chi_push Y.toPoint, ← g.generic_push φ h w d r, ← e]
    simp only [map_sum, map_smul, ClassSpace.generic_twist, Subsingleton.elim (p.deg _) 0, ClassSpace.twist_zero]
    simp [ClassSpace.generic_one]
  · rw [← ClassSpace.chi_push x.map, show u • x.deg = x.map.deg u from rfl, ClassSpace.push_twist, ← e]
    simp only [map_sum, map_smul, ClassSpace.twist_twist, ClassSpace.chi_twist_one, ← add_assoc, ← space_euler (k := k) (Finite.card_option (α := σ))]; rfl

theorem chi_generic [Unique σ] (a : ClassSpace X R) : ClassSpace.chi (ClassSpace.generic j φ a) = ClassSpace.chi (a - ClassSpace.twist (-x.deg) a) := by
  obtain ⟨c, e, p⟩ := h.exists_chi φ a
  rw [map_sub, ← neg_one_zsmul x.deg, p, e, ← ClassSpace.twist_zero a, ← zero_zsmul x.deg, p]
  simp [mul_add, Finset.sum_add_distrib]

include φ in
theorem tendsto_euler [Fintype σ] (g : X.G) :
    Tendsto (fun u : ℕ => (X.O.euler (g + u • x.deg) : ℝ) / vol (Fintype.card σ) u) atTop (𝓝 (Y.O.euler (j.deg g))) := by
  have := h.finiteTor
  obtain ⟨c, e, p⟩ := h.exists_chi φ (ClassSpace.twist g 1)
  simp only [ClassSpace.generic_twist, ClassSpace.generic_one, ClassSpace.twist_twist, ClassSpace.chi_twist_one, add_comm _ g] at e p
  simpa only [e, ← natCast_zsmul, p, Finset.sum_div, mul_div_assoc, mul_one, ← Nat.card_eq_fintype_card] using
    tendsto_finsetSum .univ fun i _ => (tendsto_choose (Nat.card σ) (i.1 + Nat.card σ)).const_mul (c i)

end RamanujanBound.Variety.Map.GenericFibre
