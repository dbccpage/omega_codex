import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial
open scoped Pointwise
attribute [local instance] Polynomial.algebra in
theorem bi_rel {A B Ω : Type} [Field A] [Field B] [Field Ω] [Algebra A B] [Algebra B Ω] [Algebra A Ω] [IsScalarTower A B Ω] (c : ∀ b : B, IsIntegral A b → ∃ a, algebraMap A Ω a = algebraMap B Ω b)
    {s x : Ω} (tr : Transcendental B s) (m : x ∈ B⟮s⟯) (h : IsAlgebraic A⟮s⟯ x) : x ∈ A⟮s⟯ := by
  obtain ⟨y, y0, i⟩ := (isAlgebraic_adjoin_iff.1 h).exists_integral_multiple
  have ym : y.1 ∈ A⟮s⟯ := algebra_adjoin_le_adjoin A _ y.2
  have le : ∀ z ∈ A⟮s⟯, z ∈ B⟮s⟯ := adjoin_le_subfield A _ (K := B⟮s⟯.toSubfield) (by
    rintro _ ⟨a, rfl⟩
    rw [IsScalarTower.algebraMap_apply A B Ω]
    exact IntermediateField.algebraMap_mem _ _) (Set.singleton_subset_iff.2 (mem_adjoin_simple_self B s))
  suffices y.1 * x ∈ A⟮s⟯ by simpa [mul_div_cancel_left₀ x (fun e => y0 (Subtype.ext e) : y.1 ≠ 0)] using div_mem this ym
  obtain ⟨a, b, e⟩ := (mem_adjoin_simple_iff B _).1 (mul_mem (le _ ym) m)
  let _ : Algebra A[X] Ω := (aeval s).toRingHom.toAlgebra
  let _ : Algebra B[X] Ω := (aeval s).toRingHom.toAlgebra
  have : IsScalarTower A[X] B[X] Ω := .of_algebraMap_eq fun f => (aeval_map_algebraMap B s f).symm
  have inj : Function.Injective (algebraMap B[X] Ω) := transcendental_iff_injective.1 tr
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  let _ := FractionRing.liftAlgebra B[X] Ω
  let φ := algEquivOfTranscendental A s (tr.restrictScalars (algebraMap A B).injective)
  have i' : IsIntegral A[X] (y.1 * x) := i.map_of_comp_eq φ.symm.toRingHom (RingHom.id Ω) (RingHom.ext fun z => by
    obtain ⟨f, rfl⟩ := φ.surjective z
    show aeval s (φ.symm (φ f)) = (φ f).1
    rw [φ.symm_apply_apply]
    simp [φ])
  have e' : y.1 * x = algebraMap (FractionRing B[X]) Ω (algebraMap _ _ a / algebraMap _ _ b) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact e
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (R := B[X]) (algebraMap (FractionRing B[X]) Ω).injective).1 (e' ▸ i'.tower_top))
  rw [← hf, ← IsScalarTower.algebraMap_apply] at e'
  have k := Polynomial.isIntegral_iff_isIntegral_coeff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff inj).1 (e' ▸ i'))
  rw [e']
  show aeval s f ∈ _
  rw [aeval_eq_sum_range]
  refine sum_mem fun n _ => ?_
  obtain ⟨a, ha⟩ := c _ (k n)
  rw [Algebra.smul_def, ← ha]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self A s) _)
theorem bi_mono {Ω : Type} [Field Ω] {A B : Subfield Ω} (h : A ≤ B) {x : Ω} (a : IsAlgebraic A x) : IsAlgebraic B x :=
  a.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id Ω) (Subfield.inclusion h).injective rfl
theorem bi_am {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {A B : Subfield Ω} (l : A ≤ B) (c : ∀ x, IsAlgebraic A x → x ∈ A) {s : Ω} (tr : Transcendental B s) (al : ∀ x : Ω, IsAlgebraic B⟮s⟯ x)
    (g : Ω ≃+* Ω) (g0 : ∀ x ∈ A, g x = x) (gs : g s = s) : ∃ h : Ω ≃+* Ω, (∀ x ∈ B⟮s⟯, h x = x) ∧ ∀ x, IsAlgebraic A⟮s⟯ x → h x = g x := by
  let _ : Algebra A B := (Subfield.inclusion l).toAlgebra
  have : IsScalarTower A B Ω := .of_algebraMap_eq fun _ => rfl
  let M : IntermediateField A⟮s⟯ Ω := B⟮s⟯.toSubfield.toIntermediateField fun x => adjoin_le_subfield A _ (K := B⟮s⟯.toSubfield) (by
    rintro _ ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem B⟮s⟯ ⟨a.1, l a.2⟩) (Set.singleton_subset_iff.2 (mem_adjoin_simple_self B s)) x.2
  have : Algebra.IsAlgebraic M Ω := ⟨al⟩
  let g' : Ω ≃ₐ[A⟮s⟯] Ω := .ofRingEquiv (f := g) fun x => adjoin_le_subfield A _ (K := g.toRingHom.eqLocusField (RingHom.id Ω)) (by
    rintro _ ⟨a, rfl⟩
    exact g0 _ a.2) (Set.singleton_subset_iff.2 gs) x.2
  obtain ⟨h, e⟩ := restrictToConstants_surjective₂ M (eq_bot_iff.2 fun x a => mem_bot.2 ⟨⟨x.1, bi_rel (fun b i => ⟨⟨b.1, c _ i.algebraMap.isAlgebraic⟩, rfl⟩) tr x.2
    (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 a))⟩, rfl⟩) (g'.restrictNormal _)
  refine ⟨h.toRingEquiv, fun x m => h.commutes ⟨x, m⟩, fun x a => ?_⟩
  have b := g'.restrictNormal_commutes (algebraicClosure A⟮s⟯ Ω) ⟨x, mem_algebraicClosure_iff.2 a⟩
  rw [← e] at b
  exact b
theorem bi_tr {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {s : Ω} (tr : Transcendental K s) (al : ∀ x : Ω, IsAlgebraic K⟮s⟯ x) : Algebra.trdeg K Ω = 1 := by
  have := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => s)).2 tr).isTranscendenceBasis_iff_isAlgebraic.2 (by
    rw [Set.range_const]
    exact ⟨fun x => isAlgebraic_adjoin_iff.1 (al x)⟩)
  rw [← this.cardinalMk_eq_trdeg, Cardinal.mk_unit]
theorem bi_fin {G : Type} [Group G] (M H : Subgroup G) [M.Normal] : M.relIndex H ≠ 0 ↔ (QuotientGroup.mk' M '' H).Finite := by
  conv_lhs => rw [← QuotientGroup.ker_mk' M, Subgroup.relIndex_ker, Nat.card_ne_zero]
  exact and_iff_right inferInstance
theorem bi_holds : GenericFibreGroupsFiniteIndex := by
  classical
  intro X N hN
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  obtain ⟨S, hS⟩ := X.fg
  obtain ⟨ι, _, t, tF, ht⟩ : ∃ (ι : Type) (_ : Fintype ι) (t : ι → X.Ω), (∀ i, t i ∈ X.F) ∧ IsTranscendenceBasis X.L t := by
    have : Algebra.IsAlgebraic (Algebra.adjoin X.L (S : Set X.Ω)) X.Ω := isAlgebraic_adjoin_iff_top.1 (hS ▸ X.g)
    obtain ⟨T, a, b⟩ := exists_isTranscendenceBasis_subset (R := X.L) (S : Set X.Ω)
    exact ⟨T, (S.finite_toSet.subset a).fintype, _, fun i => hS ▸ subset_adjoin _ _ (a i.2), b⟩
  have ae : ∀ x : X.Ω, IsAlgebraic (adjoin X.L (Set.range t)) x := fun x => isAlgebraic_adjoin_iff.2 (ht.isAlgebraic.1 x)
  have EF : adjoin X.L (Set.range t) ≤ X.F := adjoin_le_iff.2 (Set.range_subset_iff.2 tF)
  have AE : ∀ A, adjoin X.L (t '' A) ≤ adjoin X.L (Set.range t) := fun A => adjoin.mono _ _ _ (Set.image_subset_range _ _)
  have up : ∀ (K : Subfield X.Ω) (A : Set ι) i, (adjoin X.L (t '' A)).toSubfield ≤ K → (adjoin X.L (t '' insert i A)).toSubfield ≤ K⟮t i⟯.toSubfield := fun K A i l => adjoin_le_subfield _ _ (by
    rintro _ ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem K⟮t i⟯ ⟨_, l (IntermediateField.algebraMap_mem _ a)⟩) (by
    rintro _ ⟨j, rfl | m, rfl⟩
    exacts [mem_adjoin_simple_self _ _, IntermediateField.algebraMap_mem K⟮t i⟯ ⟨_, l (subset_adjoin _ _ ⟨j, m, rfl⟩)⟩])
  have up' : ∀ (K : Subfield X.Ω) i, (adjoin X.L (t '' {i}ᶜ)).toSubfield ≤ K → (adjoin X.L (Set.range t)).toSubfield ≤ K⟮t i⟯.toSubfield := fun K i l => by
    have := up K _ i l
    rwa [Set.insert_eq, Set.union_compl_self, Set.image_univ] at this
  have tr : ∀ i, Transcendental (adjoin X.L (t '' {i}ᶜ)) (t i) := fun i => transcendental_adjoin_iff.2 (ht.1.transcendental_adjoin (by simp))
  obtain ⟨C, hC, cl⟩ : ∃ C : Set ι → Subfield X.Ω, (∀ A x, x ∈ C A ↔ IsAlgebraic (adjoin X.L (t '' A)) x) ∧ ∀ A x, IsAlgebraic (C A) x → x ∈ C A :=
    ⟨fun A => (algebraicClosure (adjoin X.L (t '' A)) X.Ω).toSubfield, fun _ _ => mem_algebraicClosure_iff, fun A x a => mem_algebraicClosure_iff.2
      (IsAlgebraic.restrictScalars _ (S := algebraicClosure (adjoin X.L (t '' A)) X.Ω) a)⟩
  have lC : ∀ A, (adjoin X.L (t '' A)).toSubfield ≤ C A := fun A x m => (hC A x).2 (isAlgebraic_algebraMap (⟨x, m⟩ : adjoin X.L (t '' A)))
  obtain ⟨B, hB⟩ : ∃ B : Set ι → Subgroup (X.Ω ≃ₐ[adjoin X.L (Set.range t)] X.Ω), ∀ A g, g ∈ B A ↔ ∀ x ∈ C A, g x = x :=
    ⟨fun A => _root_.fixingSubgroup _ (C A : Set X.Ω), fun _ _ => _root_.mem_fixingSubgroup_iff _⟩
  have nB : ∀ A, (B A).Normal := fun A => ⟨fun g m b => (hB _ _).2 fun x a => (congrArg b ((hB _ _).1 m _ ((hC _ _).2 (((hC _ _).1 a).ringHom_of_comp_eq (RingHom.id _)
    b.symm.toRingEquiv.toRingHom Function.injective_id (RingHom.ext fun y => (b.symm.commutes ⟨y.1, AE A y.2⟩).symm))))).trans (b.apply_symm_apply x)⟩
  let r : X.G →* (X.Ω ≃ₐ[adjoin X.L (Set.range t)] X.Ω) := .mk' (fun g => { g with commutes' := fun x => g.commutes ⟨x.1, EF x.2⟩ }) fun _ _ => rfl
  have ri : Function.Injective r := fun a b e => AlgEquiv.ext fun y => (DFunLike.congr_fun e y :)
  have : r.range.FiniteIndex := by
    have := Subgroup.finiteIndex_iInf' (s := S) (fun x => MulAction.stabilizer (X.Ω ≃ₐ[adjoin X.L (Set.range t)] X.Ω) x) fun x _ => ⟨by
      obtain ⟨f, f0, e⟩ := ae x
      rw [MulAction.index_stabilizer]
      refine ((Set.ncard_pos ((f.rootSet_finite X.Ω).subset ?_)).2 ⟨x, MulAction.mem_orbit_self x⟩).ne'
      rintro _ ⟨g, rfl⟩
      exact mem_rootSet.2 ⟨f0, (aeval_algHom_apply g x f).trans (by rw [e, map_zero])⟩⟩
    refine Subgroup.finiteIndex_of_le (H := ⨅ x ∈ S, MulAction.stabilizer _ x) fun g m => ⟨{ g with commutes' := fun x => ?_ }, rfl⟩
    exact adjoin_le_subfield X.L _ (K := g.toRingEquiv.toRingHom.eqLocusField (RingHom.id _)) (by
      rintro _ ⟨a, rfl⟩
      exact g.commutes (algebraMap X.L _ a)) (fun y o => Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 m y) o) (hS.ge x.2)
  have one : ∀ i, (N.map r).normalCore.relIndex (B {i}ᶜ) ≠ 0 := fun i z => by
    have := nB {i}ᶜ
    have e : (({i}ᶜ : Finset ι).image t : Set X.Ω) = t '' {i}ᶜ := by simp
    have := Subgroup.relIndex_eq_zero_of_le_left (H := B {i}ᶜ ⊓ r.range.normalCore) (Subgroup.normal_le_normalCore.2 fun g m => by
      obtain ⟨k, rfl⟩ := r.range.normalCore_le m.2
      refine ⟨k, hN (({i}ᶜ : Finset ι).image t) ⟨e ▸ Set.image_subset_iff.2 fun j _ => tF j, e ▸ bi_tr (tr i) fun x => bi_mono (up' _ i le_rfl) (ae x)⟩
        ((_root_.mem_fixingSubgroup_iff _).2 fun x a => (hB _ _).1 m.1 x ((hC _ _).2 (e ▸ a))), rfl⟩) z
    rw [Subgroup.inf_relIndex_left] at this
    exact Subgroup.FiniteIndex.index_ne_zero this
  have all : ∀ D : Finset ι, (N.map r).normalCore.relIndex (B Dᶜ) ≠ 0 := fun D => by
    rw [bi_fin]
    induction D using Finset.induction_on with
    | empty =>
      refine ((Set.finite_singleton 1).subset fun g m => AlgEquiv.ext fun x => (hB _ _).1 m x ((hC _ _).2 ?_)).image _
      rw [Finset.coe_empty, Set.compl_empty, Set.image_univ]
      exact ae x
    | insert i D n ih =>
      refine (((bi_fin _ _).1 (one i)).mul ih).subset ?_
      rintro _ ⟨g, m, rfl⟩
      obtain ⟨h, h1, h2⟩ := bi_am (A := C (insert i D : Finset ι)ᶜ) (B := C {i}ᶜ) (fun x a => (hC _ _).2 (bi_mono (adjoin.mono X.L _ _ (Set.image_mono (by simp))) ((hC _ _).1 a))) (cl _)
        (fun a => tr i ((hC _ _).1 (cl _ _ a))) (fun x => bi_mono (up' _ i (lC _)) (ae x)) g.toRingEquiv ((hB _ _).1 m) (g.commutes ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)
      let k : X.Ω ≃ₐ[adjoin X.L (Set.range t)] X.Ω := { h with commutes' := fun x => h1 _ (up' _ i (lC _) x.2) }
      refine ⟨_, ⟨k, (hB _ _).2 fun x a => h1 _ (IntermediateField.algebraMap_mem (C {i}ᶜ)⟮t i⟯ ⟨x, a⟩), rfl⟩, _, ⟨k⁻¹ * g, (hB _ _).2 fun x a => k.symm_apply_eq.2 (h2 x ?_).symm, rfl⟩,
        (map_mul _ _ _).symm.trans (congrArg _ (mul_inv_cancel_left k g))⟩
      refine bi_mono (le_trans (adjoin.mono X.L _ _ (Set.image_mono fun j o => ?_)) (up _ _ i (lC _))) ((hC _ _).1 a)
      exact (em (j = i)).imp_right fun e f => (Finset.mem_insert.1 f).elim e o
  intro z
  have := Subgroup.relIndex_eq_zero_of_le_left ((Subgroup.comap_mono (N.map r).normalCore_le).trans (Subgroup.comap_map_eq_self_of_injective ri N).le) z
  rw [Subgroup.relIndex_comap] at this
  refine all Finset.univ (Subgroup.relIndex_eq_zero_of_le_right ?_ this)
  rintro _ ⟨g, m, rfl⟩
  refine (hB _ _).2 fun x a => (_root_.mem_fixingSubgroup_iff _).1 m x ?_
  rw [hC, Finset.coe_univ, Set.compl_univ, Set.image_empty, adjoin_empty] at a
  exact IsAlgebraic.restrictScalars X.L a
end ProPGrothendieck.Birational₂
