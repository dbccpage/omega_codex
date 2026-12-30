import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.PermutationModules
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.TorusOperatorFormula
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartPermutationBaseChange
open CategoryTheory Polynomial _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx

variable {G R R' : Type} [Group G] [CommRing R] [CommRing R']

def bas (φ : R →+* R') (J : Subgroup G) : (G ⧸ J →₀ R) →ₛₗ[φ] (G ⧸ J →₀ R') where
  toFun := Finsupp.mapRange φ φ.map_zero
  map_add' := Finsupp.mapRange_add φ.map_add
  map_smul' c v := by ext; simp

theorem bas_single (φ : R →+* R') (J : Subgroup G) (x : G ⧸ J) (c : R) : bas φ J (Finsupp.single x c) = Finsupp.single x (φ c) :=
  Finsupp.mapRange_single (hf := φ.map_zero)

theorem span_bas (φ : R →+* R') (J : Subgroup G) : Submodule.span R' (Set.range (bas φ J)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  induction y using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
  | single a c =>
    have : Finsupp.single a c = c • bas φ J (Finsupp.single a 1) := by simp [bas_single]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem baseChange_hecke (φ : R →+* R') (J : Subgroup G) (g : G) (x : G ⧸ J →₀ R) :
    bas φ J (ArtinAllFields.Loc.hk R J J g x) = ArtinAllFields.Loc.hk R' J J g (bas φ J x) := by
  rcases subsingleton_or_nontrivial R' with s | s
  · exact Subsingleton.elim _ _
  have := φ.domain_nontrivial
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c =>
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, bas_single, map_one, map_smul]
    congr 1
    induction a using QuotientGroup.induction_on with | H a =>
    rw [ArtinAllFields.Loc.hecke_single₂, ArtinAllFields.Loc.hecke_single₂]
    by_cases fin : (MulAction.orbit J (g : G ⧸ J)).Finite
    · refine ((bas φ J).toAddMonoidHom.map_finsum_mem _ fin).trans (finsum_mem_congr rfl fun y _ => ?_)
      exact (bas_single φ J _ _).trans (by rw [map_one])
    · rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite, map_zero]
      · rwa [Set.inter_eq_left.2 fun y _ => by simp]
      · rwa [Set.inter_eq_left.2 fun y _ => by simp]

theorem perm_eqv (φ : R →+* R') (J : Subgroup G) (g : G) (x : perm R J) :
    bas φ J ((perm R J).ρ g x) = (perm R' J).ρ g (bas φ J x) :=
  (Finsupp.mapDomain_mapRange (g • ·) x φ φ.map_zero φ.map_add).symm

def Over (φ : R →+* R') {J : Subgroup G} (A : End (perm R J)) (A' : End (perm R' J)) : Prop :=
  ∀ x, bas φ J (A.hom x) = A'.hom (bas φ J x)

namespace Over
variable {φ : R →+* R'} {J : Subgroup G} {A B : End (perm R J)} {A' B' : End (perm R' J)}

theorem one : Over φ (1 : End (perm R J)) 1 := fun _ => rfl

theorem mul (hA : Over φ A A') (hB : Over φ B B') : Over φ (A * B) (A' * B') := fun x => (hA _).trans (congrArg _ (hB x))

theorem sub (hA : Over φ A A') (hB : Over φ B B') : Over φ (A - B) (A' - B') := fun x => by
  show bas φ J (A.hom x - B.hom x) = A'.hom (bas φ J x) - B'.hom (bas φ J x)
  rw [map_sub, hA x, hB x]

theorem add (hA : Over φ A A') (hB : Over φ B B') : Over φ (A + B) (A' + B') := fun x => by
  show bas φ J (A.hom x + B.hom x) = A'.hom (bas φ J x) + B'.hom (bas φ J x)
  rw [map_add, hA x, hB x]

theorem algebraMap (c : R) : Over φ (algebraMap R (End (perm R J)) c) (algebraMap R' (End (perm R' J)) (φ c)) := fun x => by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact LinearMap.map_smulₛₗ (bas φ J) c x

theorem aeval (hA : Over φ A A') (q : R[X]) : Over φ (Polynomial.aeval A q) (Polynomial.aeval A' (q.map φ)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add, Polynomial.map_add] using ha.add hb
  | monomial n c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial]
    refine (algebraMap c).mul ?_
    induction n with
    | zero => simpa only [pow_zero] using one
    | succ n ih => simpa only [pow_succ] using ih.mul hA

theorem range_subset (hA : Over φ A A') :
    Set.range A'.hom ⊆ Submodule.span R' (bas φ J '' Set.range A.hom) := by
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Submodule.span R' (Set.range (bas φ J)) := by rw [span_bas]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨x, rfl⟩, hA x⟩
  · rw [map_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

end Over

theorem gen_eq (φ : R →+* R') {J : Subgroup G} {α : Type} (A : α → End (perm R J)) (A' : α → End (perm R' J))
    (hA : ∀ a, Over φ (A a) (A' a)) :
    gen (perm R' J) (⋃ a, Set.range (A' a).hom) = Submodule.span R' (bas φ J '' (gen (perm R J) (⋃ a, Set.range (A a).hom) : Set _)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩
    obtain ⟨a, hy⟩ := Set.mem_iUnion.1 hy
    have : y ∈ Submodule.span R' (bas φ J '' Set.range (A a).hom) := (hA a).range_subset hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ this
    · rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨_, Submodule.subset_span (Set.mem_iUnion.2 ⟨g, x, Set.mem_iUnion.2 ⟨a, hx⟩, rfl⟩),
        perm_eqv φ J g x⟩
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩
      obtain ⟨a, z, rfl⟩ := Set.mem_iUnion.1 hy
      exact Submodule.subset_span (Set.mem_iUnion.2 ⟨g, (A' a).hom (bas φ J z), Set.mem_iUnion.2 ⟨a, _, rfl⟩,
        ((perm_eqv φ J g _).trans (congrArg _ (hA a z))).symm⟩)
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro c a _ ha; rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ ha

theorem basis_mapQ (φ : R →+* R') {J : Subgroup G} (S : Submodule R (G ⧸ J →₀ R)) (S' : Submodule R' (G ⧸ J →₀ R'))
    (e : S' = Submodule.span R' (bas φ J '' (S : Set _))) (le : S ≤ S'.comap (bas φ J))
    [Module.Free R ((G ⧸ J →₀ R) ⧸ S)] : IsBC (S.mapQ S' (bas φ J) le) := by
  let b := Module.Free.chooseBasis R ((G ⧸ J →₀ R) ⧸ S)
  set w := S.mapQ S' (bas φ J) le
  let P : (G ⧸ J →₀ R') →ₗ[R'] (_ →₀ R') :=
    Finsupp.linearCombination R' fun x => (b.repr (S.mkQ (Finsupp.single x 1))).mapRange φ φ.map_zero
  have hP : ∀ z, P (bas φ J z) = (b.repr (S.mkQ z)).mapRange φ φ.map_zero := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc, Finsupp.mapRange_add φ.map_add]
    | single a c =>
      rw [bas_single, show P _ = _ from Finsupp.linearCombination_single ..,
        ← Finsupp.smul_single_one a c, map_smul, map_smul]
      ext; simp
  have kill : S' ≤ LinearMap.ker P := by
    rw [e, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hP, show S.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero S).2 hz]
    simp
  let L : (_ →₀ R') →ₗ[R'] (G ⧸ J →₀ R') ⧸ S' := Finsupp.linearCombination R' fun k => w (b k)
  have hL : ∀ v, L ((b.repr v).mapRange φ φ.map_zero) = w v := fun v => by
    suffices ∀ c, L (c.mapRange φ φ.map_zero) = w (b.repr.symm c) by simpa using this (b.repr v)
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, Finsupp.mapRange_add φ.map_add, ha, hc]
    | single a c =>
      rw [Finsupp.mapRange_single, Module.Basis.repr_symm_single, LinearMap.map_smulₛₗ]
      exact Finsupp.linearCombination_single ..
  let Q := S'.liftQ P kill
  have LQ : L ∘ₗ Q = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext_on_range (span_bas φ J) fun z => ?_)
    exact (congrArg L (hP z)).trans (hL _)
  have hQ : ∀ v, Q (w v) = (b.repr v).mapRange φ φ.map_zero := fun v => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective S v
    exact hP z
  have QL : Q ∘ₗ L = LinearMap.id := by
    refine Finsupp.lhom_ext fun k c => ?_
    rw [LinearMap.comp_apply, show L _ = _ from Finsupp.linearCombination_single .., map_smul, hQ, b.repr_self]
    simp
  refine ⟨_, b, .ofRepr (LinearEquiv.ofLinearMap Q L QL LQ), fun k => ?_⟩
  exact (((Finsupp.linearCombination_single (v := fun k => w (b k)) R' (1 : R') k).trans (one_smul R' (w (b k)))).symm : _ = L (Finsupp.single k 1))

theorem lin_hom {V V' : Rep.{0} R G} (f : V →ₗ[R] V') (hf : ∀ g x, f (V.ρ g x) = V'.ρ g (f x)) (x : V) :
    (lin V V' f).hom x = f x := by
  have ex : ∃ φ : V ⟶ V', ⇑φ.hom = f := ⟨Rep.ofHom ⟨f, fun g => LinearMap.ext (hf g)⟩, rfl⟩
  rw [lin, dif_pos ex]
  exact congrFun ex.choose_spec x

variable {p N : ℕ} [Fact p.Prime] {K ι : Type} [Fintype ι] [Field K] [NumberField K] {g : ι → Gen K} {η : ι → R[X]} {I : Ideal R}

theorem over_hecke (φ : R →+* R') (J : Subgroup (GA K N)) (a : GA K N) : Over φ (hk N R J a) (hk N R' J a) := fun x => by
  rw [show (hk N R J a).hom x = _ from lin_hom _ (fun b f => ArtinAllFields.Loc.hecke_mapDomain_smul (Λ := _) J J a b f) x,
    show (hk N R' J a).hom _ = _ from lin_hom _ (fun b f => ArtinAllFields.Loc.hecke_mapDomain_smul (Λ := _) J J a b f) _]
  exact baseChange_hecke φ J a x

variable (p N g) in
def relOp (η : ι → R[X]) : (ι × Fin N) ⊕ (ι × {s : GA K N // ∃ σ : Equiv.Perm (Fin N), s.val = σ.permMatrix _}) →
    End (perm R (iwQ p N g)) :=
  Sum.elim (fun x => iwQDiagHeckeOperator p N R g x.2 (g x.1).τ - 1 - aeval (iwQDiagHeckeOperator p N R g x.2 (g x.1).ϖ - 1) (η x.1))
    fun x => hk N R (iwQ p N g) (part {(g x.1).w} x.2.1) - 1

omit [Fact p.Prime] [Fintype ι] in
theorem rel_eq (η : ι → R[X]) : chartRel p N g η ∪ weylRel p N g = ⋃ a, Set.range (relOp p N g η a).hom := by
  ext y
  simp [chartRel, weylRel, relOp]

theorem exists_chart_baseChange (h : IsChart p g η I) [Module.Free R (chart p N g η)] (φ : R →+* R') (η' : ι → R'[X])
    (e : ∀ j, η' j = (η j).map φ) : ∃ w : Semi φ (chart p N g η) (chart p N g η'), IsBC w.f ∧
      (∀ x, w.f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (bas φ (iwQ p N g) x)) ∧
      ∀ j i x, w.f ((chartT p N g η j i).hom x) = (chartT p N g η' j i).hom (w.f x) := by
  have h' : IsChart p g η' (I.map φ) :=
    { inj := h.inj
      valid := h.valid
      p_mem := map_natCast φ p ▸ Ideal.mem_map_of_mem φ h.p_mem
      coeff := fun j k => by rw [e, Polynomial.coeff_map]; exact Ideal.mem_map_of_mem φ (h.coeff j k)
      deep := fun j => by rw [← Ideal.map_pow, h.deep j, Ideal.map_bot] }
  have eS : gen (perm R' (iwQ p N g)) (chartRel p N g η' ∪ weylRel p N g) =
      Submodule.span R' (bas φ (iwQ p N g) '' (gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) : Set _)) := by
    rw [rel_eq, rel_eq]
    refine gen_eq φ _ _ ?_
    rintro (⟨j, i⟩ | ⟨j, s⟩)
    · simp only [relOp, Sum.elim_inl, e]
      exact ((over_hecke φ _ _).sub .one).sub (((over_hecke φ _ _).sub .one).aeval _)
    · exact (over_hecke φ _ _).sub .one
  have le : gen (perm R (iwQ p N g)) (chartRel p N g η ∪ weylRel p N g) ≤
      (gen (perm R' (iwQ p N g)) (chartRel p N g η' ∪ weylRel p N g)).comap (bas φ (iwQ p N g)) := fun x hx =>
    eS ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  refine ⟨⟨Submodule.mapQ _ _ (bas φ (iwQ p N g)) le, ?_⟩, basis_mapQ φ _ _ eS le, fun x => rfl, ?_⟩
  · intro a v
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ v
    exact congrArg Submodule.Quotient.mk (perm_eqv φ _ a x)
  · intro j i v
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ v
    refine (congrArg _ (ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h j i x)).trans (Eq.trans ?_ (ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h' j i (bas φ _ x)).symm)
    refine congrArg Submodule.Quotient.mk ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_))
    exact over_hecke φ _ _ x

end ArtinAllFieldsProofs.ChartPermutationBaseChange
