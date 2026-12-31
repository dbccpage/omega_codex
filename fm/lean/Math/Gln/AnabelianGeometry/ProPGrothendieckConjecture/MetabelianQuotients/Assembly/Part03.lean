import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem m_can (mq : compactGroupSixthProperty) (tw : aTW) (uw : compactGroupSeventhProperty) {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {U U' : BranchedGaloisCover (Qb p) G} (h : IsMetabelianTower p U' ⊤) (hs : U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] (Tr p)) :
    ∃ f : fx (Qb p) U'.af ⊤ →ₐ[Qb p] U.KK, ∀ (σ : padicAbsGaloisGroup p) τ τ' κ, U.LiesOverWithActionFixing σ τ κ ∅ → U'.LiesOverWithActionFixing σ τ' κ ∅ →
      ∀ z : fx (Qb p) U'.af ⊤, τ' z = z → τ (f z) = f z := by
  obtain ⟨f, hf⟩ := mq p G U U' h hs
  refine ⟨f, fun σ τ τ' κ a b z hz => ?_⟩
  obtain ⟨f', h1, h2⟩ := tw p G U U' ⊤ ⊤ σ τ τ' κ f a b isOpen_univ (fun _ _ => trivial) hf
  rw [← h2 z z hz.symm, uw p G U U' h f' f h1 hf]

theorem m1_of (hk : SourceTargetTowersExist) (rd : closedFieldGroupSecondProperty) (mx : twoClosedFieldsFirstProperty) (mf : towerGroupProPFinitelyGenerated) (mq : compactGroupSixthProperty) (tw : aTW) (uw : compactGroupSeventhProperty) (sz : twoClosedFieldsSecondProperty) : M1 := by
  intro p _ K Ω E _ _ _ _ _ L L' C _ _ _ _ N φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 _ sp
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hι := (emb p (algebraicClosure K Ω) K sp).1
  obtain ⟨-, _, _, T, e, T', e', -, -, st, me, l1, l2⟩ := hk p K Ω E L L' C N φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 hι
  obtain ⟨-, -, fg, up⟩ := mf p _ _ T' _ me
  obtain ⟨k0, _, _, _, ι, ι', T0, T0', U, U', ⟨J1, x1⟩, ⟨J2, x2⟩, ⟨J3, x3⟩, ⟨J4, x4⟩, su⟩ := rd p _ _ K sp fg T T' st
  obtain ⟨f, hf⟩ := m_can mq tw uw ((mx p _ _ _ ι' T0' U' J4 ⊤ ⟨RingHom.id _⟩ x4).1 ((mx p _ _ _ ι T0' T' J2 ⊤ hι x2).2 (up ⊤ le_top))) su
  obtain ⟨f0⟩ := (sz _ _ _ ι T0 T0' T T' J1 J2 x1 x2).1 ((sz _ _ _ ι' T0 T0' U U' J3 J4 x3 x4).2
    ⟨f.codRestrict (fx (Qb p) U.af ⊤).toSubalgebra fun z => ((ga_holds₂ _ _ U).1 ⊤ _).2 fun d _ =>
      hf 1 _ _ _ (tower_lift_conj U d) (tower_lift_conj U' d) z (((ga_holds₂ _ _ U').1 ⊤ _).1 z.2 d trivial)⟩)
  let a := e'.comp (fx _ T'.af ⊤).val
  let b := (e.comp (fx _ T.af ⊤).val).comp f0
  have := a3.2.2.2.1
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range a.toRingHom (algebraMap L' Ω) fun z => by
    obtain ⟨y, hy, e1⟩ := l2.ge (subset_adjoin _ _ z.2)
    exact ⟨⟨y, hy⟩, e1⟩
  have hc : ∀ x (hx : IsAlgebraic K x), ∃ y, a y = x ∧ b y = x := fun x hx =>
    ⟨algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 hx⟩, a.commutes _, b.commutes _⟩
  let g : L' →ₐ[K] Ω := ⟨b.toRingHom.comp w, fun c => by
    obtain ⟨y, hy, hy'⟩ := hc (algebraMap K Ω c) (isAlgebraic_algebraMap c)
    exact (congrArg b (a.toRingHom.injective ((hw _).trans hy.symm))).trans hy'⟩
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange a.toRingHom b.toRingHom (isAlgebraic_subfield_of_trdeg_eq_one a3.2.1 a3.2.1 (AlgHom.id K L') _ fun z => ⟨w z, hw z⟩)
    (isAlgebraic_subfield_of_trdeg_eq_one a3.2.1 ((hs_tr L').symm.trans a3.2.1) g _ fun z => ⟨w z, rfl⟩)
  have h1 : ∀ x, IsAlgebraic K x → θ x = x := fun x hx => by
    obtain ⟨y, hy, hy'⟩ := hc x hx
    exact (congrArg θ hy.symm).trans ((hθ y).trans hy')
  refine ⟨AlgEquiv.ofRingEquiv (f := θ) fun c => h1 _ (isAlgebraic_algebraMap c), h1, fun z hz => ?_⟩
  have h2 : θ z ∈ CurvesBelowTowersStatements.GeometricFunctionField L := l1.le ⟨_, (f0 (w ⟨z, hz⟩)).2, ((congrArg θ (hw ⟨z, hz⟩).symm).trans (hθ _)).symm⟩
  exact (adjoin_le_iff.2 fun x hx => (le_sup_left : L ≤ L ⊔ algebraicClosure K Ω) hx :
    CurvesBelowTowersStatements.GeometricFunctionField L ≤ extendScalars (le_sup_right : algebraicClosure K Ω ≤ L ⊔ algebraicClosure K Ω)) h2

theorem m2_iso (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : ∃ ι : k ≃+* Qb p, (∀ c, ι (algebraMap K k (algebraMap ℚ_[p] K c)) = algebraMap ℚ_[p] _ c) ∧
      FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => (ι : k →+* Qb p) (algebraMap K k c))) := by
  let _ : Algebra ℚ_[p] k := ((algebraMap K k).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure ℚ_[p] k := ⟨inferInstance, Algebra.IsAlgebraic.trans _ K _⟩
  let ι := IsAlgClosure.equiv ℚ_[p] k (Qb p)
  let g : K →ₐ[ℚ_[p]] Qb p := ι.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] K k)
  refine ⟨ι.toRingEquiv, ι.commutes, ?_⟩
  rw [show adjoin ℚ_[p] (Set.range fun c : K => (ι.toRingEquiv : k →+* Qb p) (algebraMap K k c)) = g.fieldRange from adjoin_self _ g.fieldRange]
  exact (AlgEquiv.ofInjectiveField g).toLinearEquiv.finiteDimensional

theorem m2_of (hk : SourceTargetTowersExist) (bs : aBS) (mx : twoClosedFieldsFirstProperty) (mf : towerGroupProPFinitelyGenerated) (mq : compactGroupSixthProperty) (tw : aTW) (uw : compactGroupSeventhProperty) : M2 := by
  intro p _ K Ω E _ _ _ _ _ L L' C _ _ _ _ N φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 _ _ _
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := a2.2.2.2.1
  have := hs_gal L
  obtain ⟨ι, i1, i2⟩ := m2_iso p K (algebraicClosure K Ω)
  obtain ⟨-, _, _, T, e, T', e', R, R', st, me, -, -⟩ := hk p K Ω E L L' C N φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 ⟨ι⟩
  obtain ⟨U, J, x⟩ := bcx_holds _ _ _ (ι : _ →+* Qb p) T
  obtain ⟨U', J', x'⟩ := bcx_holds _ _ _ (ι : _ →+* Qb p) T'
  obtain ⟨f, hf⟩ := m_can mq tw uw ((mx p _ _ _ _ T' U' J' ⊤ ⟨RingHom.id _⟩ x').1 ((mf p _ _ T' _ me).2.2.2 ⊤ le_top))
    (bs p _ _ K _ T T' U U' J J' i2 x x' st)
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range e'.toRingHom (algebraMap L' Ω) R'.base
  have hw' : ∀ z, e' (w z) = z := hw
  have m : ∀ z, J' (w z) ∈ fx (Qb p) U'.af ⊤ := fun z => ((ga_holds₂ _ _ U').1 ⊤ _).2 fun d _ => by
    obtain ⟨s, s1, s2⟩ := R'.sur d
    rw [← x'.eqv]
    exact congrArg J' (e'.toRingHom.injective ((R'.act s s1 d s2 _).trans (by rw [hw']; exact (s.commutes z).trans (hw' z).symm)))
  obtain ⟨v, hv⟩ := exists_ringHom_factor_of_mem_range J (f.toRingHom.comp ((J'.comp w).codRestrict _ m)) fun z => mem_subfield_of_constants_of_tower x J.fieldRange
    (fun c => ⟨algebraMap _ _ (ι.symm c), (x.cst _).trans (congrArg _ (ι.apply_symm_apply c))⟩) (fun z => ⟨z, rfl⟩) _
  have hv' : ∀ z, J (v z) = f ⟨_, m z⟩ := hv
  obtain ⟨f0, h0⟩ := exists_ringHom_factor_of_mem_range (algebraMap L Ω) (e.toRingHom.comp v) fun z =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (e (v z))).2 fun s => by
      obtain ⟨t, ht⟩ := a6 (φ s)
      obtain ⟨τ, hτ⟩ := R.tau s
      obtain ⟨τ', hτ'⟩ := R'.tau t
      obtain ⟨κ, hκ⟩ := exists_mulAut_conj_map_geometricGroup φ s
      obtain ⟨σ0, hσ⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) (algebraMap (algebraicClosure K Ω) Ω) s.toRingEquiv fun c => (s.restrictScalars K).commutes c
      let σ : padicAbsGaloisGroup p := AlgEquiv.ofRingEquiv (f := (ι.symm.trans σ0.toRingEquiv).trans ι) fun c => by
        show ι (σ0 (ι.symm _)) = _
        rw [← i1, ι.symm_apply_apply, σ0.commutes]
      have hs : ∀ c, (ι : _ →+* Qb p) (σ0.toRingEquiv c) = σ.toRingEquiv ((ι : _ →+* Qb p) c) := fun c =>
        congrArg (fun y => ι (σ0 y)) (ι.symm_apply_apply c).symm
      obtain ⟨u, u1, u2⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ _ _ _) x σ0.toRingEquiv σ.toRingEquiv hs (τ := τ) (κ := κ) (B := ∅)
        ⟨fun c => tower_aut_algebraMap_const_eq hτ c _ (hσ c).symm, fun d => R.conj hτ d _ (hκ d), by simp⟩
      obtain ⟨u', u3, u4⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ _ _ _) x' σ0.toRingEquiv σ.toRingEquiv hs (τ := τ') (κ := κ) (B := ∅)
        ⟨fun c => tower_aut_algebraMap_const_eq hτ' c _ ((b2 s t ht.symm _ (mem_algebraicClosure_iff.1 c.2)).symm.trans (hσ c).symm),
          fun d => R'.conj hτ' d _ (by rw [hκ, ht]), by simp⟩
      have h3 := hf σ u u' κ u1 u3 ⟨_, m z⟩ ((u4 _).trans (congrArg J' (e'.toRingHom.injective ((hτ' _).trans (by
        rw [hw']; exact (t.commutes z).trans (hw' z).symm)))))
      rw [← hv', u2] at h3
      rw [← hτ, J.injective h3]
  refine ⟨⟨f0, fun c => Subtype.ext ((h0 _).trans ?_)⟩⟩
  have h4 : w (algebraMap K L' c) = algebraMap _ _ (algebraMap K (algebraicClosure K Ω) c) :=
    e'.toRingHom.injective ((hw' _).trans (e'.commutes (algebraMap K _ c)).symm)
  have h5 : v (algebraMap K L' c) = algebraMap _ _ (algebraMap K (algebraicClosure K Ω) c) := J.injective (by
    rw [hv', x.cst, ← f.commutes]
    exact congrArg f (Subtype.ext ((congrArg J' h4).trans (x'.cst _))))
  exact (congrArg e h5).trans (e.commutes (algebraMap K _ c))
end ProPGrothendieck.MetabelianQuotients
