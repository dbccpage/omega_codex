import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Assembly.KummerAndValuations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.OpenImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.LocalLift

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup Filter Topology
theorem exists_map_eq_of_isAlgebraic_int {A B : Type} [Field A] [CharZero A] [IsAlgClosed A] [Field B] (f : A →+* B) (z : B) (h : IsAlgebraic ℤ z) : ∃ a, f a = z := by
  let := f.toAlgebra
  have : IsIntegral A z := (h.extendScalars (algebraMap ℤ A).injective_int).isIntegral
  exact minpoly.mem_range_of_degree_eq_one A z (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible this))
theorem exists_nontrivial_sn_subgroup_lifting_to_openSubgroup {p n : ℕ} [Fact p.Prime] (p0 : P0) (X : CurveDefinedOverAlgebraicNumbers) (tw : IsGaloisOrFiniteTower ℚ_[p] n X.L) : ∃ (ι : X.kb →+* X.T) (_ : Algebra ℚ_[p] X.kb) (_ : IsAlgClosure ℚ_[p] X.kb), (∀ a, (ι a : X.Ω) = a) ∧
    (∀ g : X.P, ∃ h : X.kb ≃ₐ[ℚ_[p]] X.kb, ∀ a, ι (h a) = g (ι a)) ∧ ∀ U : OpenSubgroup X.P, ∃ (m : ℕ) (B : Subgroup (X.kb ≃ₐ[ℚ_[p]] X.kb)), IsSubnormalUpToFiniteIndex m B ∧ B ≠ ⊥ ∧ ∀ h ∈ B, ∃ g ∈ U, ∀ a, ι (h a) = g (ι a) := by
  classical
  obtain ⟨_, mT⟩ := p0 X
  let A := algebraicClosure X.L X.Ω
  obtain ⟨_, _, _, al, sn⟩ := auxiliary_proposition_holds ℚ_[p] X.L A n tw
  have : IsAlgClosure ℚ_[p] A := ⟨IsAlgClosure.isAlgClosed X.L, .trans ℚ_[p] X.L A⟩
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have : MeasureValuedCocycles.Pf X.G := {}
  have : MeasureValuedCocycles.Pf (A ≃ₐ[ℚ_[p]] A) := {}
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.G →* (A ≃ₐ[ℚ_[p]] A), ∀ g z, (ρ g z).1 = g z := by
    have e : ∀ (g : X.G) (z : A), ((((g.restrictScalars X.L).restrictNormal A).restrictScalars ℚ_[p]) z).1 = g z := fun g z => (g.restrictScalars X.L).restrictNormal_commutes A z
    exact ⟨.mk' (fun g => ((g.restrictScalars X.L).restrictNormal A).restrictScalars ℚ_[p]) fun g h => AlgEquiv.ext fun z => Subtype.ext (by rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e]), e⟩
  have c : Continuous ρ := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g z => (RestrictedRamification.eventually_algEquiv_apply_eq₃ g z.1).mono fun s e => Subtype.ext ((hρ _ _).trans (e.trans (hρ _ _).symm))
  generalize hE : (IsScalarTower.toAlgHom ℚ_[p] X.L A).fieldRange = E at sn
  have mE : ∀ g, g ∈ E.fixingSubgroup ↔ ∀ y, g (algebraMap X.L A y) = algebraMap X.L A y := fun g => (IntermediateField.mem_fixingSubgroup_iff _ _).trans
    (hE ▸ ⟨fun h y => h _ ⟨y, rfl⟩, by rintro h _ ⟨y, rfl⟩; exact h y⟩)
  have le : ρ.range ≤ E.fixingSubgroup := by
    rintro _ ⟨g, rfl⟩
    exact (mE _).2 fun y => Subtype.ext ((hρ _ _).trans (g.commutes (algebraMap X.L X.F y)))
  have ix : ρ.range.relIndex E.fixingSubgroup ≠ 0 := by
    obtain ⟨S, a, b⟩ := top_has_open_image X.toFd
    let U := ⨅ z : S, MulAction.stabilizer (A ≃ₐ[ℚ_[p]] A) (⟨z, mem_algebraicClosure_iff.2 ((al_empty_iff_isAlgebraic _ _).1 (a z z.2))⟩ : A)
    have := U.quotient_finite_of_isOpen (by rw [coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
    refine fun o => U.index_ne_zero_of_finite (index_eq_zero_of_relIndex_eq_zero ((inf_relIndex_right U _).symm.trans (relIndex_eq_zero_of_le_left ?_ o)))
    rintro g ⟨u, v⟩
    obtain ⟨τ, e⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := X.Ω) g.toRingEquiv
    obtain ⟨s, -, f⟩ := b (.ofRingEquiv (f := τ) fun y => (e (algebraMap X.L A y)).trans (congrArg Subtype.val ((mE g).1 v y))) (by simp) fun x i =>
      (e ⟨x, _⟩).trans (congrArg Subtype.val (mem_iInf.1 u ⟨x, i⟩))
    exact ⟨s, AlgEquiv.ext fun z => Subtype.ext ((hρ _ _).trans ((f _ ((mem_algebraicClosure_iff.1 z.2).tower_top _)).trans (e z)))⟩
  have ie := (k2_of kf_holds (k0_of k0a_holds) subnormalKummerSpanBound_holds p ℚ_[p] A (.inr ⟨.refl _⟩) _ _ sn fun o => X.ncl (by
    have t : E = ⊤ := by rw [← InfiniteGalois.fixedField_fixingSubgroup E, o, IntermediateField.fixedField_bot]
    have := IsAlgClosure.isAlgClosed (K := A) X.L
    exact .of_ringEquiv A _ (RingEquiv.ofBijective (algebraMap X.L A) ⟨RingHom.injective _, fun z => (hE.trans t).ge IntermediateField.mem_top⟩).symm)).1
  let ι : A →+* X.T := (algebraMap A X.Ω).codRestrict X.T fun a => mT a a.2
  let π : X.G →* X.P := AlgEquiv.restrictNormalHom X.T
  have e (s : X.G) a : ι (ρ s a) = π s (ι a) := Subtype.ext ((hρ s a).trans (s.restrictNormal_commutes X.T (ι a)).symm)
  refine ⟨ι, _, inferInstance, fun _ => rfl, fun g => (AlgEquiv.restrictNormalHom_surjective X.Ω g).elim fun s q => ⟨ρ s, q ▸ e s⟩, fun U => ?_⟩
  let D := U.comap π (InfiniteGalois.restrictNormalHom_continuous _)
  have := D.toSubgroup.quotient_finite_of_isOpen D.isOpen
  have i2 : (D.toSubgroup.map ρ).relIndex E.fixingSubgroup ≠ 0 := relIndex_ne_zero_trans (index_comap _ ρ ▸ ne_zero_of_dvd_ne_zero D.toSubgroup.index_ne_zero_of_finite (index_dvd_of_le (le_comap_map _ _))) ix
  refine ⟨n + 2, D.toSubgroup.map ρ, ⟨(D.isClosed.isCompact.image c).isClosed, _, (map_le_range _ _).trans le, .inl i2, sn⟩, fun o => i2 (by rw [o, relIndex_bot_left, Nat.card_eq_zero_of_infinite]), ?_⟩
  rintro _ ⟨s, m, rfl⟩
  exact ⟨_, m, e s⟩
theorem not_algebraicIndependent_and_exists_algClosed_hom (w0 : W0) (Z : Bd) : (∀ u v : Z.T, ¬ AlgebraicIndependent ℤ ![u, v]) ∧ ∃ (A : Type) (_ : Field A) (_ : CharZero A) (_ : IsAlgClosed A) (_ : A →+* Z.T), ∀ a : A, IsAlgebraic ℤ a := by
  obtain ⟨-, a, -⟩ := w0 Z
  refine ⟨fun u v h => ?_, Z.kb, _, algebraRat.charZero _, IsAlgClosure.isAlgClosed Z.L, (algebraMap Z.kb Z.Ω).codRestrict Z.T fun x => (a x).2 ((a x).1.2 x.2),
    fun x => (ringHom_isAlgebraic_int_iff (algebraMap Z.kb Z.Ω) x).1 ((a x).1.2 x.2)⟩
  have : Algebra.IsAlgebraic ℤ Z.L := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 Z.alg
  have d := trdeg_add_eq Z.L Z.F (A := Z.Ω)
  rw [trdeg_eq_zero_iff.2 Z.g, add_zero, Z.one] at d
  have := ((h.map' (f := (algebraMap Z.T Z.Ω).toIntAlgHom) (algebraMap Z.T Z.Ω).injective).extendScalars Z.L).cardinalMk_le_trdeg
  rw [← d] at this
  simp at this
theorem isAlgebraic_base_of_isAlgebraic_int (X : CurveDefinedOverAlgebraicNumbers) {z : X.T} (h : IsAlgebraic ℤ z) : IsAlgebraic X.L (z : X.Ω) := ((ringHom_isAlgebraic_int_iff (algebraMap X.T X.Ω) z).2 h).extendScalars (algebraMap ℤ X.L).injective_int
theorem mem_range_of_isAlgebraic_int (w0 : W0) {Z : Bd} {T : Type} [Field T] (i : Z.T →+* T) (z : T) (h : IsAlgebraic ℤ z) : z ∈ i.range := by
  obtain ⟨-, A, _, _, _, j, -⟩ := not_algebraicIndependent_and_exists_algClosed_hom w0 Z
  exact (exists_map_eq_of_isAlgebraic_int (i.comp j) z h).elim fun a e => ⟨_, e⟩
theorem fx_map_iff_of_md {p n : ℕ} [Fact p.Prime] (p0 : P0) (w0 : W0) (sg : FaithfulOnAlgebraicNumbersTower) {X : CurveDefinedOverAlgebraicNumbers} (tw : IsGaloisOrFiniteTower ℚ_[p] n X.L) {U Z i r} (m : IsModelOverAlgebraicNumbers X U Z i r) (g : U) : FixesAlgebraicNumbers (r g) ↔ X.FixesConstants₃ g.1 := by
  refine ⟨fun h z a => ?_, fun h z a => i.injective ((m.2.1 g z).trans (h _ (isAlgebraic_base_of_isAlgebraic_int X ((ringHom_isAlgebraic_int_iff i z).2 a))))⟩
  obtain ⟨ι, _, _, v, e, b⟩ := exists_nontrivial_sn_subgroup_lifting_to_openSubgroup p0 X tw
  obtain ⟨k, B, s, o, -⟩ := b ⊤
  obtain ⟨f, e⟩ := e g.1
  obtain rfl : f = 1 := (sg p _ k B s o).1 f fun x c => ι.injective (by
    obtain ⟨y, q⟩ := mem_range_of_isAlgebraic_int w0 i _ ((ringHom_isAlgebraic_int_iff ι x).2 c)
    rw [e, ← q, ← m.2.1, h y ((ringHom_isAlgebraic_int_iff i y).1 (q ▸ (ringHom_isAlgebraic_int_iff ι x).2 c))])
  obtain ⟨x, rfl⟩ : ∃ x, ι x = z := ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, Subtype.ext (v _)⟩
  exact (e _).symm
theorem exists_factor_through_constants_of_isAlgebraic_int {X : CurveDefinedOverAlgebraicNumbers} {ι : X.kb →+* X.T} (v : ∀ a, (ι a : X.Ω) = a) : (ι.fieldRange : Set X.T) = {z : X.T | IsAlgebraic X.L (z : X.Ω)} ∧
    ∀ {A : Type} [Field A] (f : A →+* X.T), (∀ a : A, IsAlgebraic ℤ a) → ∃ f' : A →+* X.kb, ∀ a, ι (f' a) = f a :=
  ⟨Set.ext fun z => ⟨fun ⟨a, e⟩ => by rw [← e, Set.mem_ofPred, v]; exact mem_algebraicClosure_iff.1 a.2, fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, Subtype.ext (v _)⟩⟩,
    fun f h => ⟨((algebraMap X.T X.Ω).comp f).codRestrict X.kb fun a => mem_algebraicClosure_iff.2 (isAlgebraic_base_of_isAlgebraic_int X ((ringHom_isAlgebraic_int_iff f a).2 (h a))), fun _ => Subtype.ext (v _)⟩⟩
theorem exists_openSubgroup_fixing_finset (X : CurveDefinedOverAlgebraicNumbers) (S : Finset X.T) : ∃ U : OpenSubgroup X.P, ∀ g ∈ U, ∀ x ∈ S, g x = x :=
  ⟨⟨⨅ z : S, MulAction.stabilizer X.P z.1, show IsOpen ((⨅ z : S, MulAction.stabilizer X.P z.1 : Subgroup X.P) : Set X.P) by rw [coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _⟩, fun g a x i => mem_iInf.1 a ⟨x, i⟩⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_ringEquiv_equivariant_on_openSubgroup {p n : ℕ} [Fact p.Prime] (p0 : P0) (w0 : W0) (wb : GrothendieckOverSubPadicTowers) (sg : FaithfulOnAlgebraicNumbersTower) (et : EquivariantMapExtendsLinearly) (ds : ModelOverAlgebraicNumbersExists) (gu : GluingOnCompositum) {X Y : CurveDefinedOverAlgebraicNumbers} (α : X.P ≃ₜ* Y.P) (p2 : p ≠ 2) (x : IsGaloisOrFiniteTower ℚ_[p] n X.L) (y : IsGaloisOrFiniteTower ℚ_[p] n Y.L)
    (k : ∀ g, Y.FixesConstants₃ (α g) ↔ X.FixesConstants₃ g) : ∃ (Θ : X.T ≃+* Y.T) (U : OpenSubgroup X.P), ∀ g ∈ U, ∀ x, Θ (g x) = α g (Θ x) := by
  obtain ⟨S, hS⟩ := ds p n X p2 x
  obtain ⟨S', hS'⟩ := ds p n Y p2 y
  obtain ⟨V, hV⟩ := exists_openSubgroup_fixing_finset X S
  obtain ⟨V', hV'⟩ := exists_openSubgroup_fixing_finset Y S'
  let U := V ⊓ V'.comap α.toMulEquiv.toMonoidHom α.continuous
  let U' := U.comap α.symm.toMulEquiv.toMonoidHom α.symm.continuous
  obtain ⟨Z, i, r, m⟩ := hS U fun g a => hV g a.1
  obtain ⟨Z', i', r', m'⟩ := hS' U' fun g a => hV' g (by rw [← α.apply_symm_apply g]; exact a.2)
  let a : U ≃ₜ* U' := ⟨⟨⟨fun g => ⟨α g, show α.symm (α g) ∈ U by rw [α.symm_apply_apply]; exact g.2⟩, fun g => ⟨α.symm g, g.2⟩, fun g => Subtype.ext (α.symm_apply_apply _), fun g => Subtype.ext (α.apply_symm_apply _)⟩,
    fun g h => Subtype.ext (map_mul α _ _)⟩, (α.continuous.comp continuous_subtype_val).subtype_mk _, (α.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have b (g : U) : r.symm.trans (a.trans r') (r g) = r' (a g) := congrArg (fun g => r' (a g)) (r.symm_apply_apply g)
  obtain ⟨θ, hθ, -⟩ := wb Z Z' (r.symm.trans (a.trans r')) m.1 m'.1 (r.surjective.forall.2 fun g => by rw [b, fx_map_iff_of_md p0 w0 sg y m', fx_map_iff_of_md p0 w0 sg x m]; exact k g)
  replace hθ (g : U) z : i' (θ (r g z)) = α g (i' (θ z)) := by rw [hθ, b, m'.2.1]; rfl
  obtain ⟨ι, _, _, v, e, c⟩ := exists_nontrivial_sn_subgroup_lifting_to_openSubgroup p0 X x
  obtain ⟨ι', _, _, v', e', -⟩ := exists_nontrivial_sn_subgroup_lifting_to_openSubgroup p0 Y y
  obtain ⟨l, B, s, o, c⟩ := c U
  obtain ⟨t, A, _, _, _, j, al⟩ := not_algebraicIndependent_and_exists_algClosed_hom w0 Z
  obtain ⟨f, hf⟩ := (exists_factor_through_constants_of_isAlgebraic_int v).2 (i.comp j) al
  obtain ⟨f', hf'⟩ := (exists_factor_through_constants_of_isAlgebraic_int v').2 (i'.comp (θ.toRingHom.comp j)) al
  have q (g : U) (h : X.kb → X.kb) (h' : Y.kb → Y.kb) (u : ∀ a, ι (h a) = g.1 (ι a)) (u' : ∀ a, ι' (h' a) = α g (ι' a)) a : ∃ b, f b = h (f a) ∧ f' b = h' (f' a) :=
    (exists_map_eq_of_isAlgebraic_int j (r g (j a)) ((ringHom_isAlgebraic_int_iff ((r g : Z.T →+* Z.T).comp j) a).2 (al a))).imp fun b w =>
      ⟨ι.injective (by rw [u, hf, hf, RingHom.comp_apply, w, m.2.1]; rfl), ι'.injective (by rw [u', hf', hf']; exact (congrArg (fun z => i' (θ z)) w).trans (hθ g _))⟩
  have := IsAlgClosed.of_ringEquiv _ _ f.rangeRestrictFieldEquiv
  obtain ⟨σ, hσ⟩ := et p _ l B s o Y.kb f.fieldRange (f'.comp f.rangeRestrictFieldEquiv.symm.toRingHom) fun h u => by
    obtain ⟨g, u, w⟩ := c h u
    refine (e' (α g)).imp fun h' w' => f.rangeRestrictFieldEquiv.surjective.forall.2 fun a => ?_
    obtain ⟨b, w, w'⟩ := q ⟨g, u⟩ h h' w w' a
    exact ⟨f.rangeRestrictFieldEquiv b, w, by simpa using w'⟩
  replace hσ a : σ (f a) = f' a := by simpa using hσ (f.rangeRestrictFieldEquiv a)
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  have := IsAlgClosed.of_ringEquiv _ _ ι.rangeRestrictFieldEquiv
  have : CharZero X.T := charZero_of_injective_ringHom (i.comp j).injective
  obtain ⟨Θ, h1, h2⟩ := gu X.T Y.T Z.T Z'.T ι.fieldRange ι'.fieldRange i i' θ (ι.rangeRestrictFieldEquiv.symm.trans (σ.toRingEquiv.trans ι'.rangeRestrictFieldEquiv)) (mem_range_of_isAlgebraic_int w0 i) (mem_range_of_isAlgebraic_int w0 i') t
    (fun z u => m.2.2.1 z ((exists_factor_through_constants_of_isAlgebraic_int v).1.le u)) (fun z u => m'.2.2.1 z ((exists_factor_through_constants_of_isAlgebraic_int v').1.le u)) ((exists_factor_through_constants_of_isAlgebraic_int v).1 ▸ m.2.2.2) ((exists_factor_through_constants_of_isAlgebraic_int v').1 ▸ m'.2.2.2) fun z => ι.rangeRestrictFieldEquiv.surjective.forall.2 fun c u => by
      obtain ⟨a, rfl⟩ := exists_map_eq_of_isAlgebraic_int j z (m.2.2.1 z ((exists_factor_through_constants_of_isAlgebraic_int v).1.le ⟨c, u.symm⟩))
      obtain rfl : f a = c := ι.injective ((hf a).trans u)
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
      exact (hf' a).symm.trans (congrArg ι' (hσ a).symm)
  replace h2 c : Θ (ι c) = ι' (σ c) := (h2 (ι.rangeRestrictFieldEquiv c)).trans (by rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]; rfl)
  refine ⟨Θ, U, fun g u => DFunLike.congr_fun (RingHom.eq_of_eqOn_of_field_closure_eq_top m.2.2.2 (f := Θ.toRingHom.comp (g : X.T →+* X.T)) (g := (α g : Y.T →+* Y.T).comp Θ.toRingHom) ?_)⟩
  rw [← (exists_factor_through_constants_of_isAlgebraic_int v).1]
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · exact (congrArg Θ (m.2.1 ⟨g, u⟩ z).symm).trans ((h1 _).trans ((hθ ⟨g, u⟩ z).trans (congrArg (α g) (h1 z).symm)))
  · obtain ⟨h, w⟩ := e g
    obtain ⟨h', w'⟩ := e' (α g)
    have := (sg p _ l B s o).1 (h.trans (σ.trans (h'.symm.trans σ.symm))) fun z c => by
      obtain ⟨a, rfl⟩ := exists_map_eq_of_isAlgebraic_int f z c
      obtain ⟨b, w, w'⟩ := q ⟨g, u⟩ h h' w w' a
      exact σ.symm_apply_eq.2 (h'.symm_apply_eq.2 (by rw [hσ, ← w', ← hσ, w]; rfl))
    show Θ (g (ι z)) = α g (Θ (ι z))
    rw [← w, h2, h2, ← w']
    exact congrArg ι' (h'.symm_apply_eq.1 (σ.symm_apply_eq.1 (DFunLike.congr_fun this z)))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem measureValuedCocycles_of_gluingOnCompositum (p0 : P0) (w0 : W0) (wb : GrothendieckOverSubPadicTowers) (sg : FaithfulOnAlgebraicNumbersTower) (et : EquivariantMapExtendsLinearly) (ds : ModelOverAlgebraicNumbersExists) (gu : GluingOnCompositum) (z3 : Z3) (kl : PadicTowerIsoGeometricElements) : IsomorphismsOverPadicTowers := by
  intro p n _ X Y α p2 x y k
  obtain ⟨Θ, U, e⟩ := exists_ringEquiv_equivariant_on_openSubgroup p0 w0 wb sg et ds gu α p2 x y (k.elim id fun k g => ⟨fun a => by simpa using kl p n Y X α.symm y x k.1 _ a, kl p n X Y α x y k.2 g⟩)
  have u (Φ : X.T ≃+* Y.T) (V : OpenSubgroup X.P) (o : ∀ g ∈ V, ∀ x, Φ (g x) = α g (Φ x)) z : Φ z = Θ z := Θ.symm_apply_eq.1
    (z3 p n X p2 x (Φ.trans Θ.symm) (U ⊓ V) (fun g c z => Θ.symm_apply_eq.2 ((o g c.2 z).trans (by simp [e g c.1]))) z)
  refine ⟨Θ, fun g z => (α g).symm_apply_eq.1 (u (g.toRingEquiv.trans (Θ.trans (α g).symm.toRingEquiv)) (U.comap (MulAut.conj g).toMonoidHom (IsTopologicalGroup.continuous_conj g)) (fun s o z => (α g).symm_apply_eq.2 ?_) z),
    fun Φ o => RingEquiv.ext (u Φ ⊤ fun g _ => o g)⟩
  simpa using e (g * s * g⁻¹) o (g z)
end ProPGrothendieck.Birational₂
