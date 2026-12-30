import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.DescentLevels
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem exists_algebraic_closure_simple_embedding {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] (f : K →+* Ω) (u : Ω) : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (J : W →+* Ω) (t : W),
    (∀ c, J (algebraMap K W c) = f c) ∧ J t = u ∧ Algebra.IsAlgebraic K⟮t⟯ W ∧ ∀ a, IsAlgebraic (Algebra.adjoin ℤ {u}) a → ∃ z, J z = a := by
  let _ := f.toAlgebra
  obtain ⟨W, _, _, _, J, a, b, c⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K⟮u⟯ W) (J : W →+* Ω), Algebra.IsAlgebraic K⟮u⟯ W ∧ (∀ y, J (algebraMap K⟮u⟯ W y) = y) ∧
      ∀ x, IsAlgebraic K⟮u⟯ x → ∃ z, J z = x := ⟨algebraicClosure K⟮u⟯ Ω, _, (algebraicClosure.isAlgClosure K⟮u⟯ Ω).isAlgClosed, _, algebraMap _ Ω, inferInstance, fun _ => rfl,
        fun x o => ⟨⟨x, mem_algebraicClosure_iff.2 o⟩, rfl⟩⟩
  let _ : Algebra K W := ((algebraMap K⟮u⟯ W).comp (algebraMap K K⟮u⟯)).toAlgebra
  let j : W →ₐ[K] Ω := { J with commutes' := fun y => b _ }
  have e : K⟮algebraMap K⟮u⟯ W (AdjoinSimple.gen K u)⟯.map j = K⟮u⟯ := by rw [adjoin_map, Set.image_singleton]; exact congrArg (K⟮·⟯) (b _)
  have l : ∀ y ∈ Algebra.adjoin ℤ {u}, y ∈ K⟮u⟯ := fun y o => Algebra.adjoin_le (S := subalgebraOfSubring K⟮u⟯.toSubfield.toSubring) (Set.singleton_subset_iff.2 (mem_adjoin_simple_self K u)) o
  refine ⟨W, _, ‹_›, _, J, algebraMap K⟮u⟯ W (AdjoinSimple.gen K u), fun y => b _, b _, isAlgebraic_intermediateField_of_algebraMap_mem (A := K⟮u⟯) _ fun y => ?_, fun x o => c x ?_⟩
  · obtain ⟨z, m, q⟩ := e.ge y.2
    rwa [← J.injective (q.trans (b y).symm)]
  · exact o.ringHom_of_comp_eq ((algebraMap _ Ω).codRestrict K⟮u⟯ fun y => l _ y.2) (RingHom.id Ω) (fun _ _ q => Subtype.ext (congrArg (algebraMap K⟮u⟯ Ω) q)) rfl
theorem exists_subfield_of_algebraic_elements (sg : FaithfulOnAlgebraicNumbersTower) {p n : ℕ} [Fact p.Prime] {L k : Type} [Field L] [Field k] [Algebra L k] [IsAlgClosure L k] (tw : IsGaloisOrFiniteTower ℚ_[p] n L) (nc : ¬ IsAlgClosed L) :
    Nonempty (k →+* PadicAlgCl p) ∧ (∀ g : k ≃ₐ[L] k, FixesAlgebraicNumbers g → ∀ x, g x = x) ∧ ∃ (K : Type) (_ : Field K) (φ : K →+* L), HyperbolicCurves.IsGaloisTowerOverSubPadic p (n + 1) K ∧ ¬ IsAlgClosed K ∧ ∀ c, IsAlgebraic ℤ c ↔ ∃ y, φ y = c := by
  obtain ⟨_, _, _, _, s⟩ := auxiliary_proposition_holds ℚ_[p] L k n tw
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure ℚ_[p] k := ⟨this, .trans ℚ_[p] L k⟩
  have : IsGalois ℚ_[p] k := {}
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have fx := InfiniteGalois.fixedField_fixingSubgroup (IsScalarTower.toAlgHom ℚ_[p] L k).fieldRange
  obtain ⟨a, b⟩ := sg p k _ _ s fun z => nc (.of_ringEquiv k L (RingEquiv.ofBijective (algebraMap L k) ⟨(algebraMap L k).injective, fun x => fx.le ((mem_fixedField_iff _ _).2 fun g o => by
    rw [z, Subgroup.mem_bot] at o
    rw [o]
    rfl)⟩).symm)
  obtain ⟨M, m⟩ : ∃ M : Subfield k, ∀ z, z ∈ M ↔ IsAlgebraic ℤ z ∧ z ∈ (IsScalarTower.toAlgHom ℚ_[p] L k).fieldRange :=
    ⟨(algebraicClosure ℚ k).toSubfield ⊓ (IsScalarTower.toAlgHom ℚ_[p] L k).fieldRange.toSubfield, fun z => Subfield.mem_inf.trans (and_congr_left' (mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ k).symm))⟩
  obtain ⟨g, c⟩ := b M fun z => (m z).trans (and_congr_right' ((SetLike.ext_iff.1 fx z).symm.trans (mem_fixedField_iff _ _)))
  let e := (IsScalarTower.toAlgHom ℚ_[p] L k).equivFieldRange
  obtain ⟨φ, q⟩ : ∃ φ : M →+* L, ∀ y, algebraMap L k (φ y) = y := ⟨e.symm.toRingEquiv.toRingHom.comp (M.subtype.codRestrict _ fun y => ((m _).1 y.2).2), fun y => congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨⟨(IsAlgClosed.lift (R := ℚ_[p])).toRingHom⟩, fun g o x => DFunLike.congr_fun (a (g.restrictScalars ℚ_[p]) o) x, M, _, φ, g, c, fun x => ⟨fun o => ?_, ?_⟩⟩
  · exact ⟨⟨_, (m _).2 ⟨(isAlgebraic_int_ringHom_apply_iff (algebraMap L k) x).2 o, x, rfl⟩⟩, (algebraMap L k).injective (q _)⟩
  · rintro ⟨y, rfl⟩
    exact (isAlgebraic_int_ringHom_apply_iff (algebraMap L k) _).1 (q y ▸ ((m _).1 y.2).1)
theorem exists_continuousMulEquiv_restriction {F T Ω E S W : Type} [Field F] [Field T] [Field Ω] [Algebra F T] [Algebra T Ω] [Algebra F Ω] [IsScalarTower F T Ω] [IsGalois F T] [IsGalois F Ω]
    [Field E] [Field S] [Field W] [Algebra E S] [Algebra S W] [Algebra E W] [IsScalarTower E S W] [IsGalois E S] [IsGalois E W] (U : OpenSubgroup (T ≃ₐ[F] T)) (J : W →+* Ω) (i : S →+* T)
    (e : ∀ z, algebraMap T Ω (i z) = J (algebraMap S W z))
    (a : ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ fixedField U.toSubgroup, s (algebraMap T Ω y) = algebraMap T Ω y) → ∃ σ : W ≃ₐ[E] W, ∀ z, s (J z) = J (σ z))
    (b : ∀ σ : W ≃ₐ[E] W, ∃ s : Ω ≃ₐ[F] Ω, (∀ y ∈ fixedField U.toSubgroup, s (algebraMap T Ω y) = algebraMap T Ω y) ∧ ∀ z, s (J z) = J (σ z))
    (c : ∀ s : Ω ≃ₐ[F] Ω, (∀ z, s (algebraMap T Ω (i z)) = algebraMap T Ω (i z)) → ∀ y, s (algebraMap T Ω y) = algebraMap T Ω y) : ∃ r : U ≃ₜ* (S ≃ₐ[E] S), ∀ g z, i (r g z) = g.1 (i z) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have j := (algebraMap T Ω).injective
  let R : Subgroup (U × (S ≃ₐ[E] S)) :=
    { carrier := {x | ∀ z, i (x.2 z) = x.1.1 (i z)}
      one_mem' := fun _ => rfl
      mul_mem' := fun {x y} p q z => (p _).trans (congrArg x.1.1 (q z))
      inv_mem' := fun {x} p z => x.1.1.eq_symm_apply.2 ((p _).symm.trans (congrArg i (x.2.apply_symm_apply z))) }
  refine exists_continuousMulEquiv_of_closed_graph R (Set.ofPred_forall _ ▸ isClosed_iInter fun z => ⟨((((MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := E) z).comp i).comp_continuous continuous_snd).prodMk
    ((MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := F) (i z)).comp_continuous (continuous_subtype_val.comp continuous_fst))) {y | y.1 = y.2}ᶜ⟩ :) (fun g => ?_) (fun h => ?_) fun x p => ⟨fun o => ?_, fun o => ?_⟩
  · obtain ⟨σ, q⟩ := a (g.1.liftNormal Ω) fun y m => by rw [AlgEquiv.liftNormal_commutes, (mem_fixedField_iff _ _).1 m _ g.2]
    exact ⟨σ.restrictNormal S, fun z => j (by rw [e, AlgEquiv.restrictNormal_commutes, ← q, ← e, AlgEquiv.liftNormal_commutes])⟩
  · obtain ⟨s, o, q⟩ := b (h.liftNormal W)
    exact ⟨⟨s.restrictNormal T, (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩).le ((mem_fixingSubgroup_iff _ _).2 fun y m => j ((s.restrictNormal_commutes T y).trans (o y m)))⟩,
      fun z => j (by rw [AlgEquiv.restrictNormal_commutes, e, e, q, AlgEquiv.liftNormal_commutes])⟩
  · exact AlgEquiv.ext fun z => i.injective ((p z).trans (by rw [o]; rfl))
  · exact Subtype.ext (AlgEquiv.ext fun y => j ((x.1.1.liftNormal_commutes Ω y).symm.trans (c _ (fun z => by rw [AlgEquiv.liftNormal_commutes, ← p, o]; rfl) y)))
theorem descent_H (sg : FaithfulOnAlgebraicNumbersTower) {p n : ℕ} [Fact p.Prime] (X : CurveDefinedOverAlgebraicNumbers) (tw : IsGaloisOrFiniteTower ℚ_[p] n X.L) {u : X.Ω} (nu : Transcendental X.L u) : Nonempty (X.kb →+* PadicAlgCl p) ∧ ∃ (K W : Type) (_ : Field K) (_ : CharZero K) (_ : Field W)
    (_ : IsAlgClosed W) (_ : Algebra K W) (φ : K →+* X.L) (J : W →+* X.Ω) (t : W), J t = u ∧ dsH φ J t ∧ HyperbolicCurves.IsGaloisTowerOverSubPadic p (n + 1) K ∧ ¬ IsAlgClosed K ∧ Algebra.IsAlgebraic ℚ K ∧
      (∀ z : W, IsAlgebraic K z → IsAlgebraic ℤ z) ∧ (∀ a, IsAlgebraic (Algebra.adjoin ℤ {u}) a → ∃ z, J z = a) ∧ ∀ a, IsAlgebraic ℤ a → ∃ z, J z = a := by
  obtain ⟨em, fx, K, _, φ, gt, nc, q⟩ := exists_subfield_of_algebraic_elements sg (k := X.kb) tw X.ncl
  have : CharZero K := φ.charZero
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have : Algebra.IsAlgebraic ℤ K := ⟨fun c => (isAlgebraic_int_ringHom_apply_iff φ c).1 ((q _).2 ⟨c, rfl⟩)⟩
  obtain ⟨W, _, _, _, J, t, c, rfl, a, b⟩ := exists_algebraic_closure_simple_embedding ((algebraMap X.L X.Ω).comp φ) u
  have b' : ∀ a, IsAlgebraic ℤ a → ∃ z, J z = a := fun a o => b a (o.extendScalars fun _ _ q => (algebraMap ℤ X.Ω).injective_int (congrArg Subtype.val q))
  have al : ∀ z : W, IsAlgebraic K z → IsAlgebraic ℤ z := fun z o => o.restrictScalars ℤ
  refine ⟨em, K, W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ, J, t, rfl, ⟨c, nu, a, AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (by rw [← hs_tr X.F, X.one]) _ nu, fun z y o e => ?_, fun s o y m => ?_⟩, gt, nc,
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).1 this, al, b, b'⟩
  · obtain ⟨y, rfl⟩ := (q y).1 ((isAlgebraic_int_ringHom_apply_iff (algebraMap X.L X.Ω) y).1 (e ▸ (isAlgebraic_int_ringHom_apply_iff J z).2 (al z o)))
    exact ⟨y, J.injective ((c y).trans e.symm)⟩
  · have r : ∀ x : X.kb, (s.restrictNormal X.kb x : X.Ω) = s x := s.restrictNormal_commutes X.kb
    refine (r ⟨y, mem_algebraicClosure_iff.2 m⟩).symm.trans (congrArg Subtype.val (fx _ (fun x w => Subtype.ext ((r x).trans ?_)) _))
    have w := (isAlgebraic_int_ringHom_apply_iff (algebraMap X.kb X.Ω) x).2 w
    obtain ⟨z, e⟩ := b' _ w
    rw [← e, isAlgebraic_int_ringHom_apply_iff] at w
    exact (congrArg (fun v => s v = v) e).mp (o z (w.extendScalars (algebraMap ℤ K).injective_int))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem padicDescent_statement_of (p0 : P0) (sg : FaithfulOnAlgebraicNumbersTower) (bf : OpenCurveGroupBaseChange) : ModelOverAlgebraicNumbersExists := by
  intro p n _ X p2 tw
  obtain ⟨u, A, u1, u2, e, al, cu⟩ := X.nf
  obtain ⟨em, K, W, _, _, _, _, _, φ, J, t, rfl, H, gt, nc, _, az, b, b'⟩ := descent_H sg X tw u1.1
  obtain ⟨_, kt⟩ := p0 X
  have := hs_gal X.F
  replace cu : ∀ V, IsPlaceTrivialOnConstants X.L V → V.comap (algebraMap X.F X.Ω) ∈ X.C → V.comap J ≠ ⊤ := fun V v o z => by
    obtain ⟨c, a, q⟩ := cu V v o
    obtain ⟨c, rfl⟩ := b' c a
    have m : ∀ y, J y ∈ V := fun y => z.ge trivial
    rw [← map_sub] at q
    refine q ((HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ fun y => u1.1 ?_).2 ⟨m _, map_inv₀ J _ ▸ m _⟩)
    rw [map_sub, sub_eq_zero] at y
    exact y ▸ a.extendScalars (algebraMap ℤ X.L).injective_int
  have uT := (mem_tower_iff_fixed₂ X _).2 u1.2.1
  have k : ∀ x ∈ X.T, dsK X.L J x := by
    obtain ⟨-, -, -, -, -, -, -, -, cl⟩ := descent_level_fixes_tower bf p2 X em H u1 u2 cu (M := X.F ⊔ X.L⟮J t⟯) le_sup_left (fg_sup X.fg (fg_adjoin_of_finite (Set.finite_singleton _)))
      (adjoin_simple_le_iff.1 le_sup_right) (sup_le (c := X.T.restrictScalars X.L) (fun x m => X.T.algebraMap_mem ⟨x, m⟩) (adjoin_simple_le_iff.2 uT)) fun x m s o q =>
        w0_fix (A := {y | s y = y}) s (fun _ => id) x (sup_le ((le_sup_left.trans e.le).trans (sup_le (adjoin.mono _ _ _ fun y w => let ⟨z, v⟩ := b y (al y w); v ▸ q z)
          fun y w => subset_adjoin _ _ (o y (mem_algebraicClosure_iff.1 w)))) (adjoin_simple_le_iff.2 (subset_adjoin _ _ (q t))) m)
    exact fun x m s o q => cl s o (fun z _ => q z) x m
  refine ⟨{⟨_, uT⟩}, fun U hU => ?_⟩
  have fx : (fixedField U.toSubgroup).fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩
  obtain ⟨M, h, f, m'⟩ : ∃ M : IntermediateField X.L X.Ω, X.F ≤ M ∧ M.FG ∧ ∀ x, x ∈ M ↔ ∃ y ∈ fixedField U.toSubgroup, y.1 = x := by
    have : FiniteDimensional X.F (fixedField U.toSubgroup) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fx]; exact U.isOpen)
    have : FiniteDimensional X.F (lift (fixedField U.toSubgroup)) := Module.Finite.equiv (liftAlgEquiv _).toLinearEquiv
    have : Algebra.EssFiniteType X.L X.F := essFiniteType_iff.2 X.fg
    exact ⟨(lift (fixedField U.toSubgroup)).restrictScalars X.L, fun x m => (lift (fixedField U.toSubgroup)).algebraMap_mem ⟨x, m⟩,
      essFiniteType_iff.1 (Algebra.EssFiniteType.comp X.L X.F (lift (fixedField U.toSubgroup))), fun _ => .rfl⟩
  have u : J t ∈ M := (m' _).2 ⟨⟨_, uT⟩, (mem_fixedField_iff _ _).2 fun g o => hU g o _ (Finset.mem_singleton_self _), rfl⟩
  have l : ∀ x ∈ M, x ∈ X.T := fun x o => let ⟨y, _, q⟩ := (m' x).1 o; q ▸ y.2
  obtain ⟨E, C, m, d0, fC, hy, tri, q, cl⟩ := descent_level_fixes_tower bf p2 X em H u1 u2 cu h f u l fun x o => k x (l x o)
  have := (H.al m u).1
  let Z : Bd := ⟨⟨K, W, E, H.fg m u f, d0 ▸ one_ne_zero⟩, C, fC, d0, ‹_›, nc, hy, t, tri⟩
  replace q : ∀ z : W, z ∈ Z.T ↔ J z ∈ X.T := fun z => (mem_towerField_iff_forall_fixed Z z).trans (q z)
  obtain ⟨i, ei⟩ : ∃ i : Z.T →+* X.T, ∀ z, (i z : X.Ω) = J z.1 := ⟨(J.comp (algebraMap Z.T W)).codRestrict X.T fun z => (q _).1 z.2, fun _ => rfl⟩
  have := (w0_holds Z).1
  have := hs_gal Z.F
  have ci : ∀ s : X.Ω ≃ₐ[X.L] X.Ω, (∀ z, s (i z) = i z) → ∀ x ∈ X.T, s x = x := fun s o =>
    have w : ∀ z, J z ∈ X.T → s (J z) = J z := fun z a => (congrArg (fun v => s v = v) (ei ⟨z, (q z).2 a⟩)).mp (o _)
    cl s (H.s s fun z a => w z (kt _ (mem_algebraicClosure_iff.2 (H.aj a)))) w
  obtain ⟨r, hr⟩ := exists_continuousMulEquiv_restriction (Ω := X.Ω) (E := Z.F) (W := Z.Ω) U J i ei (fun s o => H.rs m u (s.restrictScalars X.L) fun z a => let ⟨y, v, w⟩ := (m' _).1 ((m z).1 a); w ▸ o y v) (fun σ => by
    obtain ⟨s, o⟩ := H.up m u σ
    obtain ⟨g, w⟩ := exists_algEquiv_of_ringEquiv_fixes X.F s.toRingEquiv fun x a => s.commutes ⟨x, h a⟩
    exact ⟨g, fun y a => (w _).trans (s.commutes ⟨_, (m' _).2 ⟨y, a, rfl⟩⟩), fun z => (w _).trans (o z)⟩) fun s o y => ci (s.restrictScalars X.L) o y y.2
  refine ⟨Z, i, r, ⟨p, n + 1, _, p2, gt⟩, hr, fun z o => (isAlgebraic_int_ringHom_apply_iff (algebraMap Z.T W) z).1 (az _ (H.kb.1 (ei z ▸ o))), top_unique fun x _ => ?_⟩
  obtain ⟨N, v⟩ : ∃ N : IntermediateField X.L X.Ω, ∀ x, x ∈ N ↔ ∃ y ∈ Subfield.closure (Set.range i ∪ {z : X.T | IsAlgebraic X.L (z : X.Ω)}), y.1 = x :=
    ⟨(Subfield.map (algebraMap X.T X.Ω) _).toIntermediateField fun c => ⟨⟨_, kt _ (X.kb.algebraMap_mem c)⟩, Subfield.subset_closure (.inr (isAlgebraic_algebraMap c)), rfl⟩, fun _ => .rfl⟩
  have w : ∀ z, (i z).1 ∈ N := fun z => (v _).2 ⟨_, Subfield.subset_closure (.inl ⟨z, rfl⟩), rfl⟩
  have := H.b
  have := hs_alg (M := N) (adjoin_simple_le_iff.2 ((congrArg (· ∈ N) (ei ⟨t, (q t).2 uT⟩)).mp (w _)))
  obtain ⟨y, a, o⟩ := (v _).1 (mem_intermediateField_of_forall_fixes_via_galois N fun s o => ci s (fun z => o _ (w z)) x x.2)
  exact Subtype.ext o ▸ a
end ProPGrothendieck.Birational₂
