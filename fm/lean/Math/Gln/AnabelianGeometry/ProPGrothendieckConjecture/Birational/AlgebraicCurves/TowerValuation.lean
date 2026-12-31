import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem p5_v {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω} (h : ∀ c, algebraMap k Ω c ∈ V) {x} (a : IsAlgebraic k x) : x ∈ V := by
  let _ : Algebra k V := ((algebraMap k Ω).codRestrict V h).toAlgebra
  have : IsScalarTower k V Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (a.isIntegral.tower_top (A := V))
  exact y.2
theorem isAlgebraic_iff_isAlgebraic_rat {k Ω : Type} [Field k] [CharZero k] [Field Ω] [CharZero Ω] [Algebra k Ω] (h : Algebra.IsAlgebraic ℚ k) {x : Ω} : IsAlgebraic k x ↔ IsAlgebraic ℚ x :=
  ⟨fun a => a.restrictScalars ℚ, fun a => a.extendScalars (algebraMap ℚ k).injective⟩
theorem base_field_condition_of_covering (Y : Bd) : HyperbolicCurves.MissesAlgebraicNumber Y.L := by_contra fun h => Y.ncl (.of_exists_root _ fun q m i => by
  have : CharZero Y.Ω := charZero_of_injective_algebraMap (algebraMap Y.L Y.Ω).injective
  obtain ⟨z, e⟩ := IsAlgClosed.exists_aeval_eq_zero Y.Ω q (Polynomial.degree_pos_of_irreducible i).ne'
  obtain ⟨x, rfl⟩ := HyperbolicCurves.mem_range_of_not_missesAlgebraicNumber h (algebraMap Y.L Y.Ω) ((isAlgebraic_iff_isAlgebraic_rat Y.alg).1 ⟨q, m.ne_zero, e⟩)
  exact ⟨x, by simpa using e⟩)
theorem p5_fix (X : Bd) [IsGalois X.F X.T] (H : Subgroup X.P) (o : IsOpen (H : Set X.P)) : ∃ M : IntermediateField X.L X.Ω, M.FG ∧ (∀ x, x ∈ M ↔ ∃ z : X.T, z.1 = x ∧ ∀ g ∈ H, g z = z) ∧
    ∀ g : X.P, (∀ z : X.T, z.1 ∈ M → g z = z) → g ∈ H := by
  have u : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have : FiniteDimensional X.F (fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (u.symm ▸ o)
  have : FiniteDimensional X.F (lift (fixedField H)) := (liftAlgEquiv (fixedField H)).toLinearEquiv.finiteDimensional
  have := essFiniteType_iff.2 X.fg
  refine ⟨(lift (fixedField H)).restrictScalars X.L, essFiniteType_iff.1 (Algebra.EssFiniteType.comp X.L X.F (lift (fixedField H))), fun x => exists_congr fun z => ?_,
    fun g h => u.le ((mem_fixingSubgroup_iff _ _).2 fun z m => h z ⟨z, m, rfl⟩)⟩
  exact and_comm.trans (and_congr .rfl (mem_fixedField_iff _ _))
theorem p5_ker (X : Bd) : X.T.fixingSubgroup = (NuS X.F X.C Set.univ).map (Ge X.F).subtype :=
  have := isGalois_of_isAlgClosed_of_charZero X.F
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, (isClosed_Ge X.F).isClosedMap_subtype_val _ (ProSigmaSurfaceGroups.isClosed_NuS _ _ _)⟩
theorem exists_finset_inertia_mem_fixingSubgroup (X : Bd) : ∃ S : Finset X.Ω, (S : Set X.Ω) ⊆ X.F ∧ ∀ V : ValuationSubring X.Ω, (∀ x : X.kb, x.1 ∈ V) → (S : Set X.Ω) ⊆ V → ∀ s : X.G, (∀ x ∈ V, V.valuation (s x - x) < 1) → s ∈ X.T.fixingSubgroup := by
  classical
  have : ∀ W : ValuationSubring X.F, ∃ x, x ∈ W → W = ⊤ := fun W => by
    by_contra! h
    exact (h 0).2 (eq_top_iff.2 fun x _ => (h x).1)
  choose f hf using this
  refine ⟨X.fin.toFinset.image fun W => (f W).1, by simp [Set.subset_def], fun V a b s i => ?_⟩
  by_cases t : V = ⊤
  · exact (mem_fixingSubgroup_iff _ _).2 fun x _ => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (i x (t ▸ trivial))).resolve_right (· (t ▸ trivial)))
  have v : IsPlaceTrivialOnConstants X.L V := ⟨t, fun x o => a ⟨x, mem_algebraicClosure_iff.2 o⟩⟩
  refine (p5_ker X).ge ⟨⟨s, HyperbolicCurves.mem_geometricGroup_of_inertia v i⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (fun c => t (eq_top_iff.2 fun x _ => p5_v (k := X.F) (fun y => ?_) (Algebra.IsAlgebraic.isAlgebraic x))) _ i, rfl⟩
  exact (hf (V.comap (algebraMap X.F X.Ω)) (b (by simpa using ⟨_, c, rfl⟩))).ge (trivial : y ∈ ⊤)
theorem p5_t {K Ω Ω' : Type} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] {L : IntermediateField K Ω} {L' : IntermediateField K Ω'} [Normal L' Ω'] (θ : Ω' →ₐ[K] Ω)
    (h : ∀ z : L', θ z ∈ L) (s : Ω ≃ₐ[L] Ω) : ∃ t : Ω' ≃ₐ[L'] Ω', ∀ x, θ (t x) = s (θ x) := by
  let _ : Algebra Ω' Ω := θ.toRingHom.toAlgebra
  let u : Ω ≃ₐ[L'] Ω := { s.toRingEquiv with commutes' := fun z => s.commutes ⟨_, h z⟩ }
  exact ⟨u.restrictNormal Ω', u.restrictNormal_commutes Ω'⟩
set_option maxHeartbeats 400000 in
theorem p5_of (w0 : W0) : P5 := by
  classical
  intro X Y τ U r ⟨p, n, _, p2, gt⟩ c o h
  obtain ⟨_, x1, -⟩ := w0 X
  obtain ⟨_, y1, -⟩ := w0 Y
  have xt : ∀ a : X.kb, a.1 ∈ X.T := fun a => (x1 a).2 ((x1 a).1.2 a.2)
  have yt : ∀ a : Y.kb, a.1 ∈ Y.T := fun a => (y1 a).2 ((y1 a).1.2 a.2)
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have gk : ∀ (g : X.P) (a : X.kb), ∃ b : X.kb, (g ⟨a, xt a⟩ : X.Ω) = b := fun g a => ⟨⟨_, (x1 _).1.1 (((isAlgebraic_algHom_iff X.T.val.toRingHom.toIntAlgHom Subtype.val_injective).1
    (show IsAlgebraic ℤ (X.T.val ⟨a, xt a⟩) from (x1 _).1.2 a.2)).algHom (X.T.val.toRingHom.comp g.toRingEquiv.toRingHom).toIntAlgHom)⟩, rfl⟩
  obtain ⟨M, ⟨S, s⟩, m1, m2⟩ := p5_fix X U U.isOpen
  obtain ⟨M', f', m', -⟩ := p5_fix Y r.range o
  have mm : ∀ a : X.kb, a.1 ∈ M ↔ (τ a).1 ∈ M' := fun a => by
    rw [m1, m']
    refine ⟨fun ⟨z, e, u⟩ => ⟨⟨_, yt _⟩, rfl, by rintro _ ⟨g, rfl⟩; exact Subtype.ext (h g a a z _ e rfl ((congrArg _ (u g g.2)).trans e))⟩, fun ⟨z, e, u⟩ => ⟨⟨_, xt a⟩, rfl, fun g i => ?_⟩⟩
    obtain ⟨b, t⟩ := gk g a
    have := h ⟨g, i⟩ a b _ z rfl e t
    rw [u _ ⟨_, rfl⟩, e] at this
    exact Subtype.ext (t.trans (congrArg _ (τ.injective (Subtype.ext this)).symm))
  let _ : Algebra Y.L X.Ω := (X.kb.val.toRingHom.comp (τ.symm.toRingHom.comp (algebraMap Y.L Y.kb))).toAlgebra
  have kk : ∀ x : X.Ω, x ∈ X.kb ↔ x ∈ algebraicClosure Y.L X.Ω := fun x => by rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff, isAlgebraic_iff_isAlgebraic_rat X.alg, isAlgebraic_iff_isAlgebraic_rat Y.alg]
  let e : Y.kb ≃ₐ[Y.L] algebraicClosure Y.L X.Ω := { τ.symm.trans (RingEquiv.subfieldCongr (s := X.kb.toSubfield) (t := (algebraicClosure Y.L X.Ω).toSubfield) (Subfield.ext kk)) with commutes' := fun _ => rfl }
  have e1 : ∀ y, (e y : X.Ω) = τ.symm y := fun _ => rfl
  have mi : ∀ y : Y.kb, y.1 ∈ M' → (e y : X.Ω) ∈ M := fun y u => (mm (τ.symm y)).2 (by rwa [τ.apply_symm_apply])
  let L : IntermediateField Y.L X.Ω := M.toSubfield.toIntermediateField fun y => mi (algebraMap _ _ y) (M'.algebraMap_mem y)
  have fl : ∀ x ∈ X.F, x ∈ L := fun x u => (m1 x).2 ⟨algebraMap X.F X.T ⟨x, u⟩, rfl, fun g _ => g.commutes _⟩
  let ρ : (X.Ω ≃ₐ[L] X.Ω) →* X.G := .mk' (fun g => { g.toRingEquiv with commutes' := fun x => g.commutes ⟨x, fl _ x.2⟩ }) fun _ _ => rfl
  have : Algebra.IsAlgebraic L X.Ω := by
    let _ : Algebra X.F L := (X.F.val.toRingHom.codRestrict L fun x => fl _ x.2).toAlgebra
    have : IsScalarTower X.F L X.Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := X.F) L
  have ρ1 : ∀ g (z : X.T), (AlgEquiv.restrictNormalHom X.T (ρ g) z : X.Ω) = g z := fun g z => (ρ g).restrictNormal_commutes X.T z
  let π : (X.Ω ≃ₐ[L] X.Ω) →* U := ((AlgEquiv.restrictNormalHom X.T).comp ρ).codRestrict U fun g => m2 _ fun z u => Subtype.ext ((ρ1 g z).trans (g.commutes ⟨z, u⟩))
  have lf : ∀ g : X.G, AlgEquiv.restrictNormalHom X.T g ∈ U → ∃ s, ρ s = g := fun g u => ⟨.ofRingEquiv (f := g.toRingEquiv) fun x => ((m1 _).1 x.2).elim fun z t =>
    (congrArg g t.1).symm.trans ((g.restrictNormal_commutes X.T z).symm.trans ((congrArg Subtype.val (t.2 _ u)).trans t.1)), rfl⟩
  have πs : Function.Surjective π := fun g => by
    obtain ⟨γ, t⟩ := AlgEquiv.restrictNormalHom_surjective X.Ω g.1
    obtain ⟨s, rfl⟩ := lf γ (t ▸ g.2)
    exact ⟨s, Subtype.ext t⟩
  have π1 : ∀ g, ρ g ∈ X.T.fixingSubgroup → π g = 1 := fun g u => Subtype.ext (X.T.restrictNormalHom_ker.ge u)
  obtain ⟨K, k1, k2, k3⟩ := NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg f'
  let ι : K →ₐ[Y.L] X.Ω := (val _).comp (e.toAlgHom.comp (inclusion (le_algebraicClosure Y.L Y.Ω K)))
  have : FiniteDimensional Y.L ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  obtain ⟨S', s'⟩ := essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType Y.L ι.fieldRange)
  obtain ⟨S'', s1, s2⟩ := exists_finset_inertia_mem_fixingSubgroup X
  have eL : L = adjoin Y.L (S ∪ S' ∪ S'' : Finset X.Ω) := by
    refine le_antisymm (fun x (u : x ∈ M) => ?_) (adjoin_le_iff.2 ?_)
    · let J := adjoin Y.L ((S ∪ S' ∪ S'' : Finset X.Ω) : Set X.Ω)
      have j : ∀ y, algebraMap X.L X.Ω y ∈ J := fun y => adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_union_right.trans Finset.subset_union_left))
        (s'.ge ⟨⟨_, k3 _ ((mm (algebraMap _ _ y)).1 (M.algebraMap_mem y)) (mem_algebraicClosure_iff.1 (τ _).2)⟩, congrArg Subtype.val (τ.symm_apply_apply (algebraMap _ _ y))⟩)
      have : adjoin X.L (S : Set X.Ω) ≤ J.toSubfield.toIntermediateField j := adjoin_le_iff.2 fun y v => subset_adjoin Y.L _ (Finset.mem_union_left _ (Finset.mem_union_left _ v))
      exact this (s.ge u)
    · simp only [Finset.coe_union, Set.union_subset_iff]
      refine ⟨⟨fun x u => s.le (subset_adjoin _ _ u), fun x u => ?_⟩, fun x u => fl x (s1 u)⟩
      obtain ⟨y, rfl⟩ := s'.le (subset_adjoin _ _ u)
      exact mi _ (k1 y.2)
  have : T2Space Y.P := krullTopology_t2
  have jc : ∀ (t : Y.G) (y : Y.T), (AlgEquiv.restrictNormalHom Y.T t y : Y.Ω) = t y := fun t y => t.restrictNormal_commutes Y.T y
  obtain ⟨f, ⟨θ, t1, t2, t3⟩, -⟩ := HyperbolicCurves.towerMapsGeometric_and.1 n p Set.univ Y.L X.Ω Y.Ω Y.P L Y.F Y.C _ e (r.comp π) (AlgEquiv.restrictNormalHom Y.T) p2 trivial gt eL Y.fg Y.one Y.fin
    (InfiniteGalois.restrictNormalHom_continuous _) (AlgEquiv.restrictNormalHom_surjective _) (Y.T.restrictNormalHom_ker.trans (p5_ker Y)) (Y.hyp p Fact.out)
    (c.comp (((InfiniteGalois.restrictNormalHom_continuous _).comp (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ ρ fun t z => RestrictedRamification.eventually_algEquiv_apply_eq₃ t z)).subtype_mk _))
    (by rwa [MonoidHom.range_comp, MonoidHom.range_eq_top.2 πs, ← MonoidHom.range_eq_map])
    (fun V a b g i => (congrArg r (π1 g (s2 V (fun x => p5_v a (mem_algebraicClosure_iff.1 ((kk _).1 x.2))) (fun x u => b (Finset.mem_union_right _ u)) _ i))).trans r.map_one)
    (fun g t u x y v => by
      obtain ⟨b, w⟩ := gk (π g) (τ.symm x)
      have := h (π g) _ b _ ⟨x, yt x⟩ rfl (by rw [τ.apply_symm_apply]) w
      rw [show r (π g) = _ from u, jc, ← v] at this
      rw [e1, Subtype.ext this, τ.symm_apply_apply, ← w]
      exact ρ1 g _) (.inr (.inr ⟨rfl, base_field_condition_of_covering Y⟩))
  have q : ∀ g (y : Y.T), θ (r (π g) y) = g (θ y) := fun g y => by
    obtain ⟨t, u⟩ := p5_t θ (fun z => t2 z ▸ (f z).2) g
    rw [← u, ← jc, t3 g t u]; rfl
  have tt : ∀ y : Y.T, θ y ∈ X.T := fun y => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup X.T, mem_fixedField_iff]
    intro g u
    obtain ⟨s, rfl⟩ := lf g (X.T.restrictNormalHom_ker.ge u ▸ U.one_mem)
    have := q s y
    rw [π1 s u, map_one] at this
    exact this.symm
  refine ⟨(θ.toRingHom.comp Y.T.val.toRingHom).codRestrict X.T tt, fun a y u => ?_, fun g y => ?_⟩
  · exact (congrArg θ u).trans ((t1 _).trans (congrArg Subtype.val (τ.symm_apply_apply a)))
  · obtain ⟨g, rfl⟩ := πs g
    exact Subtype.ext ((q g y).trans (ρ1 g ⟨_, tt y⟩).symm)
end ProPGrothendieck.Birational₂
