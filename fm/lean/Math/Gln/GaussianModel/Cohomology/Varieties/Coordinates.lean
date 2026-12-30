import Gln.GaussianModel.Cohomology.Statement
import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology.Statement.Variety
open Filter MvPolynomial
open scoped Classical

variable {k : Type} [Field k] (X : Variety k) {Y : Variety k}

class Graded : Prop where
  finite : ∀ᶠ j in atTop, ∀ i, X.coord i j = 0
  homogeneous : X.ideal ≤ .span {f ∈ X.ideal | ∃ g, f ∈ X.forms g}

variable {X} in
theorem Smooth.graded (h : X.Smooth) : X.Graded := ⟨h.1, h.2⟩

theorem reduce_surjective : Function.Surjective X.reduce := Ideal.Quotient.mk_surjective

theorem reduce_eq_zero {p} : X.reduce p = 0 ↔ p ∈ X.ideal := Ideal.Quotient.eq_zero_iff_mem

def vertex (i : X.ι) : Ideal X.ring := .span (.range (X.coord i))

abbrev cone : RamanujanBound.Variety k where
  G := X.Degree
  A := X.MultigradedPolynomial
  deg := X.forms
  graded := weightedGradedAlgebra k _
  irr := ⊥
  irr_fg := Submodule.fg_bot
  irr_homog := fun _ _ => by simp +contextual

variable [X.Graded]

def bound : ℕ := (eventually_atTop.1 (Graded.finite (X := X))).choose

theorem coord_eq_zero (i) {j} (h : X.bound ≤ j) : X.coord i j = 0 := (eventually_atTop.1 (Graded.finite (X := X))).choose_spec j h i

instance : Algebra.FiniteType k X.ring := by
  refine ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range fun s : X.ι × Fin X.bound => X.coord s.1 s.2, top_unique ?_⟩⟩
  rw [← (AlgHom.range_eq_top _).2 X.reduce_surjective, ← Algebra.map_top, ← adjoin_range_X, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  obtain l | l := lt_or_ge s.2 X.bound
  exacts [Algebra.subset_adjoin ⟨(s.1, ⟨_, l⟩), rfl⟩, Set.mem_of_eq_of_mem (X.coord_eq_zero s.1 l) (Subalgebra.zero_mem _)]

instance : X.cone.Homog X.ideal := by
  rw [Graded.homogeneous.antisymm (Ideal.span_le.2 fun _ => And.left)]
  exact X.cone.homog_span fun _ => And.right

@[instance_reducible] def var : RamanujanBound.Variety k where
  G := X.Degree
  A := X.ring
  deg g := (X.forms g).map X.reduce.toLinearMap
  graded := (X.cone.cut X.ideal).graded
  irr := ∏ i, X.vertex i
  irr_fg := (Algebra.FiniteType.isNoetherianRing k X.ring).noetherian _
  irr_homog := (Finset.prod_induction X.vertex (X.cone.cut X.ideal).Homog (fun _ _ a b => ⟨a.out.mul b.out⟩)
    (by rw [Ideal.one_eq_top]; exact ⟨.top _⟩) fun i _ => (X.cone.cut X.ideal).homog_span <|
      Set.forall_mem_range.2 fun j => ⟨_, _, isWeightedHomogeneous_X k _ (i, j), rfl⟩).out

instance : Lattice X.var.G := inferInstanceAs (Lattice X.Degree)

instance : IsOrderedAddMonoid X.var.G := inferInstanceAs (IsOrderedAddMonoid X.Degree)

theorem isPoint_iff {P : Ideal X.var.A} [h : P.IsPrime] : X.IsPoint P ↔ ¬X.var.irr ≤ P := by
  refine .trans ?_ (h.prod_le (s := .univ) (f := X.vertex)).not.symm
  simp [IsPoint, vertex, Ideal.span_le, Set.range_subset_iff]

theorem vertex_eq (i) : X.vertex i = .span (.range fun j : Fin X.bound => X.coord i j) := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (Ideal.span_mono (Set.range_subset_iff.2 fun j => ⟨j.1, rfl⟩))
  obtain l | l := lt_or_ge j X.bound
  exacts [Ideal.subset_span ⟨⟨j, l⟩, rfl⟩, X.coord_eq_zero i l ▸ Ideal.zero_mem _]

def system (i : X.ι) : X.var.System (Fin X.bound) := ⟨Finsupp.single i 1, fun j => X.coord i j,
  fun j => ⟨_, isWeightedHomogeneous_X k _ (i, j.1), rfl⟩,
  (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans ((X.vertex_eq i).le.trans Ideal.le_radical)⟩

def ones : X.var.G := ∑ i, (X.system i).deg

theorem system_nonneg (i) : 0 ≤ (X.system i).deg := Finsupp.single_nonneg.2 zero_le_one

theorem ones_nonneg : 0 ≤ X.ones := Finset.sum_nonneg fun i _ => X.system_nonneg i

theorem nsmul_ones (n : ℕ) (i) : DFunLike.coe (F := X.Degree) (n • X.ones) i = n := by
  change (n • ∑ i : X.ι, Finsupp.single i (1 : ℤ)) i = n
  simp [Finsupp.single_apply]

theorem tendsto_ones : Tendsto (fun n : ℕ => n • X.ones) atTop atTop := tendsto_atTop.2 fun g : X.Degree =>
  eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (g i)).mono fun n h => h.trans (X.nsmul_ones n i).ge

variable {X} in
@[elab_as_elim] theorem degree_induction {P : X.var.G → Prop} {a g : X.var.G} (l : a ≤ g) (base : P a)
    (step : ∀ g ≥ a, ∀ i, P g → P (g + (X.system i).deg)) : P g := by
  let S : AddSubmonoid X.var.G := ⟨⟨{b | ∀ g, a ≤ g ∧ P g → a ≤ g + b ∧ P (g + b)}, fun h h' g p => add_assoc g .. ▸ h' _ (h g p)⟩, by simp +contextual⟩
  have (b : X.Degree) (h : 0 ≤ b) : b ∈ S := by
    rw [show b = ∑ i, (b i).toNat • Finsupp.single i (1 : ℤ) by ext i; simpa [Finsupp.single_apply] using h i]
    exact S.sum_mem fun i _ => S.nsmul_mem (x := (X.system i).deg) (fun g p => ⟨le_add_of_le_of_nonneg p.1 (X.system_nonneg i), step g p.1 i p.2⟩) _
  exact add_sub_cancel a g ▸ (this (g - a) (sub_nonneg.2 l) a ⟨le_rfl, base⟩).2

theorem weight_eq (d : X.ι × ℕ →₀ ℕ) (i) : d.weight (fun s => Finsupp.single s.1 (1 : ℤ)) i = (∑ s ∈ d.support with s.1 = i, d s : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, Finset.sum_filter]

variable {X} {g : X.var.G} {a : X.var.A}

theorem mem_prod_pow {g : X.Degree} (h : a ∈ X.var.deg g) (n : X.ι → ℕ) (l : ∀ i, n i ≤ g i) : a ∈ ∏ i, X.vertex i ^ n i := by
  obtain ⟨p, h, rfl⟩ := h
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem _ fun d m => ?_
  have : ∏ s ∈ d.support, X.vertex s.1 ^ d s ≤ ∏ i, X.vertex i ^ n i := by
    rw [← Finset.prod_fiberwise _ Prod.fst]
    gcongr with i
    rw [Finset.prod_congr rfl fun s e => by rw [(Finset.mem_filter.1 e).2], Finset.prod_pow_eq_pow_sum]
    exact Ideal.pow_le_pow_right (Int.ofNat_le.1 (X.weight_eq d i ▸ h (mem_support_iff.1 m) ▸ l i))
  simp only [AlgHom.toLinearMap_apply, monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow]
  exact Ideal.mul_mem_left _ _ (this (Ideal.prod_mem_prod fun s _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := X.coord s.1) s.2)) _))

theorem mem_irr_pow {n : ℕ} (h : a ∈ X.var.deg g) (l : n • X.ones ≤ g) : a ∈ X.var.irr ^ n :=
  (Finset.prod_pow .univ n X.vertex).le (mem_prod_pow h _ fun i => X.nsmul_ones n i ▸ l i)

theorem mem_span_system {i} (h : a ∈ X.var.deg g) (l : (X.system i).deg ≤ g) : a ∈ Ideal.span (.range (X.system i).val) :=
  (X.vertex_eq i).le (by simpa [-Ideal.one_eq_top] using mem_prod_pow h (fun j => if i = j then 1 else 0) fun j => le_trans (by simp [system, Finsupp.single_apply]) (l j))

theorem eventually_mem {J : Ideal X.var.A} (h : X.var.irr ≤ J.radical) : ∀ᶠ g in atTop, ∀ a ∈ X.var.deg g, a ∈ J :=
  have ⟨n, e⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h X.var.irr_fg
  (eventually_ge_atTop (n • X.ones)).mono fun _ l _ m => e (mem_irr_pow m l)

theorem generated (l : 0 ≤ g) : X.var.Generated g := fun x => degree_induction l (zero_mem _) fun _ _ i h =>
  have ⟨j, n⟩ := X.isPoint_iff.2 x.relevant i
  add_mem h ⟨_, ⟨_, isWeightedHomogeneous_X k _ (i, j), rfl⟩, n⟩

variable (X) in
theorem polarises : X.var.Polarises X.ones where
  ample x g := (X.tendsto_ones.eventually_ge_atTop (-g)).mono fun _ l => generated (neg_le_iff_add_nonneg'.1 l) x
  irrelevant p h := Ideal.le_radical (Ideal.pow_le_self p.ne' (mem_irr_pow h le_rfl))

instance : X.var.Projective where
  noetherian := inferInstance
  finiteType := inferInstanceAs (Algebra.FiniteType k X.ring)
  fg_group := Module.Finite.iff_addGroup_fg.1 (inferInstanceAs (Module.Finite ℤ X.Degree))
  exists_polarises := ⟨_, X.polarises⟩
  fg_zero := .map _ <| (Submodule.fg_span_singleton (R := k) (1 : X.MultigradedPolynomial)).of_le fun a ha => by
    refine a.as_sum ▸ sum_mem fun d hd => ?_
    obtain rfl : d = 0 := Finsupp.ext fun s => by_contra fun n =>
      n (Finset.sum_eq_zero_iff.1 (Int.ofNat_inj.1 ((X.weight_eq d s.1).symm.trans (DFunLike.congr_fun (F := X.Degree) (ha (mem_support_iff.1 hd)) s.1))) s (by simpa using n))
    exact Submodule.mem_span_singleton.2 ⟨_, C_eq_smul_one.symm⟩

omit [X.Graded] in
theorem subst_mem (f : X.ι → Y.ι) {g p} (m : p ∈ X.forms g) : subst f p ∈ Y.forms (g.mapDomain f) := by
  rw [subst, rename_eq_aeval]
  exact Y.cone.aeval_mem (Finsupp.mapDomain.addMonoidHom f) (fun s => by
    simpa using! isWeightedHomogeneous_X k (fun s : Y.ι × ℕ => Finsupp.single s.1 (1 : ℤ)) (f s.1, s.2)) m

def hom [Y.Graded] (f : X.ι → Y.ι) (h : X.ideal.map (subst f) ≤ Y.ideal) : RamanujanBound.Variety.Map Y.var X.var where
  ring := Ideal.quotientMap Y.ideal (subst f).toRingHom (Ideal.map_le_iff_le_comap.1 h)
  deg := Finsupp.mapDomain.addMonoidHom f
  map_mem := fun ⟨_, m, e⟩ => ⟨_, subst_mem f m, e ▸ rfl⟩
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, _⟩ => by_contra fun n => X.isPoint_iff.1 (fun i => ?_) (Ideal.map_le_iff_le_comap.1 l)
    refine (Y.isPoint_iff.2 n (f i)).imp fun j n (m : Y.reduce (subst f (.X (i, j))) ∈ P) => n ?_
    rwa [subst, rename_X] at m

@[simp] theorem hom_reduce [Y.Graded] (f : X.ι → Y.ι) (h p) : (hom f h).ring (X.reduce p) = Y.reduce (subst f p) := rfl

instance [Y.Graded] (f : X.ι → Y.ι) (h) : (hom f h).Linear := ⟨(Y.reduce.comp (subst f)).commutes⟩

end GaussianCohomology.Statement.Variety
