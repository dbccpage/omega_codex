import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part06.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.Q
open Module Function Subgroup ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.TowerLevels₃
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {𝓘 : Set (Set P)}
theorem exists_open_subextension_continuous_surjective [NumberField K] [IsAlgClosure K κ] (xt : IsGaloisExtensionByGroup j π) (hI : ∀ e : E, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) (O : OpenSubgroup P) {P' : Type} [Group P'] [TopologicalSpace P'] [Pf P'] (r : O.toSubgroup →* P') (fi : FillsCusps 𝓘 r) :
    ∃ (k : IntermediateField K κ) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : P' →* E') (π' : E' →* (κ ≃ₐ[k] κ)) (R : OpenSubgroup E) (m : R →* E'), FiniteDimensional K k ∧ IsGaloisExtensionByGroup j' π' ∧ Continuous m ∧ Surjective m ∧
      (∀ q, j q ∈ R ↔ q ∈ O) ∧ (∀ (u : O) (e : R), e.1 = j u → m e = j' (r u)) ∧ ∀ e y, π' (m e) y = π e.1 y := by
  obtain ⟨ac, ks, kc⟩ := k_act xt
  have inj := xt.2.1
  have cA : IsClosed (j '' (O : Set P)ᶜ) := (O.isOpen.isClosed_compl.isCompact.image xt.1).isClosed
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cA.isOpen_compl (by
    rintro ⟨q, hq, e⟩
    exact hq ((inj (e.trans (map_one _).symm)) ▸ O.one_mem))
  have h1 : ∀ q, j q ∈ V.toSubgroup → q ∈ O.toSubgroup := fun q hq => by_contra fun h => hV hq ⟨q, h, rfl⟩
  have wO : ∀ v ∈ V.toSubgroup, ∀ u ∈ O.toSubgroup, ac v u ∈ O.toSubgroup := fun v hv u hu => by
    have : ac v u * u⁻¹ ∈ O.toSubgroup := h1 _ (by
      rw [map_mul, ks, map_inv, show v * j u * v⁻¹ * (j u)⁻¹ = v * (j u * v⁻¹ * (j u)⁻¹) by group]
      exact mul_mem hv ((inferInstance : V.toSubgroup.Normal).conj_mem _ (inv_mem hv) _))
    simpa using mul_mem this hu
  have hg : ∀ u : O.toSubgroup, u.1 ∈ ⋃₀ 𝓘 → r u = 1 := fun u a => show u ∈ (r.ker : Set O.toSubgroup) from fi.2.2 ▸ subset_closure (Subgroup.subset_closure a)
  have h2 : ∀ v ∈ V.toSubgroup, ∀ u : O.toSubgroup, ∃ w : O.toSubgroup, j w = v * j u * v⁻¹ ∧ (r u = 1 → r w = 1) := fun v hv u => by
    let c : O.toSubgroup →* O.toSubgroup := { toFun := fun u => ⟨ac v u.1, wO v hv u.1 u.2⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have cc : Continuous c := Continuous.subtype_mk (kc.comp (continuous_const.prodMk continuous_subtype_val)) _
    have ck : IsClosed ((r.ker.comap c : Subgroup O.toSubgroup) : Set O.toSubgroup) := (isClosed_singleton.preimage fi.1).preimage cc
    refine ⟨c u, ks v u.1, fun e => ?_⟩
    exact closure_minimal ((Subgroup.closure_le (r.ker.comap c)).2 fun w hw => hg (c w) (by
      obtain ⟨z, a, b⟩ := hI v w.1 hw
      rw [← ks] at b
      show ac v w.1 ∈ ⋃₀ 𝓘
      exact inj b ▸ a)) ck (fi.2.2 ▸ (show u ∈ (r.ker : Set O.toSubgroup) from e))
  obtain ⟨R, E', gE, tE, pE, m, j', ms, ji, RO, -, -, mj, mk⟩ := sq_ext (⟨j, xt.1⟩ : P →ₜ* E) inj O.toSubgroup r O.isOpen fi.1 fi.2.1 V.toSubgroup V.isOpen h1 h2
  replace RO : ∀ q, j q ∈ R ↔ q ∈ O := RO
  replace mj : ∀ (u : O) (e : R), e.1 = j u → m e = j' (r u) := mj
  replace mk : ∀ e : R, m e = 1 → ∃ u : O, e.1 = j u := mk
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  let f : R →* (κ ≃ₐ[K] κ) := π.comp (SubgroupClass.subtype R)
  have cf : Continuous f := xt.2.2.1.comp continuous_subtype_val
  have of : IsOpen (f.range : Set (κ ≃ₐ[K] κ)) := by
    have q : Topology.IsQuotientMap π := xt.2.2.1.isClosedMap.isQuotientMap xt.2.2.1 xt.2.2.2.1
    have := (MonoidHom.isOpenQuotientMap_of_isQuotientMap q).isOpenMap _ R.isOpen
    convert this using 1
    ext s
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e, e.2, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
  obtain ⟨k, φ, fd, cφ, sφ, aφ⟩ := sq_gal f cf of
  have jπ : ∀ q, π (j q) = 1 := fun q => xt.2.2.2.2.ge ⟨q, rfl⟩
  let π₀ : E' →* (κ ≃ₐ[k] κ) := m.toMonoidHom.liftOfSurjective ms ⟨φ, fun e he => by
    obtain ⟨u, h⟩ := mk e he
    refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun y => ?_)
    rw [aφ]
    change π e.1 y = y
    rw [h, jπ]
    rfl⟩
  have a : ∀ e, π₀ (m e) = φ e := fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e
  have qm : Topology.IsQuotientMap m := m.continuous.isClosedMap.isQuotientMap m.continuous ms
  have cπ : Continuous π₀ := qm.continuous_iff.2 (cφ.congr fun e => (a e).symm)
  have b : ∀ (e : R) y, π₀ (m e) y = π e.1 y := fun e y => by rw [a, aφ]; rfl
  have ex : ∀ e', π₀ e' = 1 ↔ ∃ d, j' d = e' := fun e' => by
    obtain ⟨e, rfl⟩ := ms e'
    constructor
    · intro h
      obtain ⟨q, hq⟩ := xt.2.2.2.2.le (show e.1 ∈ π.ker from AlgEquiv.ext fun y => by rw [← b, h]; rfl)
      have qO : q ∈ O := (RO q).1 (hq ▸ e.2)
      exact ⟨r ⟨q, qO⟩, (mj ⟨q, qO⟩ e hq.symm).symm⟩
    · rintro ⟨d, hd⟩
      obtain ⟨u, rfl⟩ := fi.2.1 d
      rw [← hd, ← mj u ⟨j u, (RO _).2 u.2⟩ rfl]
      exact AlgEquiv.ext fun y => by rw [b, jπ]; rfl
  have su : Surjective π₀ := fun s => by
    obtain ⟨e, rfl⟩ := sφ s
    exact ⟨m e, a e⟩
  have xt' : IsGaloisExtensionByGroup j'.toMonoidHom π₀ := ⟨j'.continuous, ji, cπ, su, Subgroup.ext fun e' => MonoidHom.mem_ker.trans ((ex e').trans MonoidHom.mem_range.symm)⟩
  exact ⟨k, E', gE, tE, pE, j'.toMonoidHom, π₀, R, m.toMonoidHom, fd, xt', m.continuous, ms, RO, mj, b⟩
theorem curveOfFilledLayers_of_padicSubfieldFreeCriterion (fl : T1.K.FilledLayersClosedSurfaces) : CurveOfFilledLayers := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 x kp rf H
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl l).toRingHom
  obtain ⟨L, _, m⟩ := exists_finiteDimensional_padic_field_containing (K := K) ι
  have sp : IsSubPadic l K := ⟨L, _, _, IntermediateField.fg_of_noetherian _, ⟨(ι.comp (algebraMap K κ)).codRestrict L m⟩⟩
  obtain ⟨c, hc, -⟩ := k_act x
  have V : ∀ v : TowerLevels₃.ProPLevel l (⋃₀ 𝓘), ∃ T, v.ActsOnLevelTowerNearOne π c T := fun v => by
    obtain ⟨P', _, _, _, r, g, a, b, fi, pa⟩ := fl l K κ P E 𝓘 j π l2 x kp rf v.O.toOpenSubgroup
    obtain ⟨k, E', _, _, _, j', π', R, m, fk, xt', mc, ms, RO, m1, m3⟩ := exists_open_subextension_continuous_surjective x kp v.O.toOpenSubgroup r fi
    have m2 := fun u => (RO u).2
    have : Pf v.Y.Q := {}
    have : CompactSpace v.O.toSubgroup := isCompact_iff_compactSpace.1 (v.O.toSubgroup.isClosed_of_isOpen v.O.isOpen').isCompact
    obtain ⟨q', qc, qs, hq, kq⟩ := exists_lift_ker_eq_primeSetResidualKernel Fact.out v.Y.pro r fi.1 fi.2.1 fi.2.2 v.q v.con v.sur v.ker
    have : NumberField k := NumberField.of_module_finite K k
    have aK : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
    have : Algebra.IsAlgebraic k κ := Algebra.IsAlgebraic.tower_top (K := K) k
    have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
    have hg : 2 ≤ g := by
      by_contra n
      obtain ⟨x, y, ne⟩ := mvN v.Y.sf
      obtain ⟨x', rfl⟩ := qs x
      obtain ⟨y', rfl⟩ := qs y
      exact ne (by rw [← map_mul, sq_ab pa (by omega) x' y', map_mul])
    obtain ⟨p₀, gm⟩ := H _ P' E' r k j' π' R m g a b inferInstance fi xt' mc ms RO m1 m3 hg pa
    obtain ⟨κa, k1, k2⟩ := k_act xt'
    have nm : (q'.ker.map j').Normal := ⟨by
      rintro _ ⟨x, hx, rfl⟩ e
      refine ⟨κa e x, ?_, k1 e x⟩
      rw [SetLike.mem_coe, kq] at hx ⊢
      exact klA (κa e).toMonoidHom (k2.comp (continuous_const.prodMk continuous_id)) (fun w hw => by simp [Set.mem_singleton_iff.1 hw]) hx⟩
    obtain ⟨E'', _, _, _, j'', π'', φ, xt'', φc, φs, h1, h2, h3⟩ := exists_quotient_extension_of_surjective xt' q' qc qs nm
    have gc := complete_curve_group_quotient (l := l) xt' gm q' kq φc φs h1 h2 h3
    obtain ⟨κ'', k1'', -⟩ := k_act xt''
    have : Algebra.IsAlgebraic ℚ κ := Algebra.IsAlgebraic.trans ℚ K κ
    obtain ⟨T, auxiliaryFullCondition, ov⟩ := TowerLevels₃.familyTower_holds l v.Y κ k E'' j'' π'' κ'' ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] AbsoluteGrothendieck.L0.Qb l).toRingHom⟩
      ⟨xt''.1, xt''.2.1, xt''.2.2.1, by rw [MonoidHom.range_eq_top.2 xt''.2.2.2.1]; exact isOpen_univ, xt''.2.2.2.2, k1''⟩ gc
    refine ⟨T, auxiliaryFullCondition, fun B => ?_⟩
    obtain ⟨U, hU⟩ := ov B
    refine ⟨⟨(U.toSubgroup.comap (φ.comp m)).map (SubgroupClass.subtype R), R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage (φc.comp mc))⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨τ, hτ⟩ := hU (φ (m e)) he
    refine ⟨τ, κ'' (φ (m e)), ?_, fun u w e' => xt''.2.1 ?_⟩
    · have : (⇑(π'' (φ (m e))) : κ → κ) = ⇑(π e.1) := funext fun y => by rw [h2, m3]
      exact this ▸ hτ
    · rw [k1'', ← hq, ← hq, ← h1, ← h1, ← m1 w ⟨j w, m2 w w.2⟩ rfl, ← m1 u ⟨j u, m2 u u.2⟩ rfl, ← map_mul, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
      exact congrArg (fun z => φ (m z)) (Subtype.ext (by simp [e', hc]))
  have ex : IsGaloisExtensionBy j π c := ⟨x.1, x.2.1, x.2.2.1, by rw [MonoidHom.range_eq_top.2 x.2.2.2.1]; exact isOpen_univ, x.2.2.2.2, hc⟩
  obtain ⟨k, κ₀, _, _, _, _, ⟨i⟩, h⟩ := rf
  have := IsAlgClosure.isAlgClosed k (K := κ₀)
  have := i.charZero
  obtain ⟨-, k₁, _, _, _, T₀, i, ty, rfl⟩ := exists_tower_placeStabilizers_eq curveTower_F0 l2 (Set.mem_univ _) ⟨i⟩ h
  obtain ⟨T, Φ, a, b, u, d⟩ := levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM l κ P l2 ⟨ι⟩ K E j π c sp ex _ k₁ T₀ i ty
    (fun e y o => let ⟨_, a, b⟩ := kp e y o; x.2.1 (b.trans (hc e y).symm) ▸ a) fun v _ => V v
  exact b ▸ curveTower_FN curveTower_F0 l κ P l2 ⟨ι⟩ K E j π c sp ex x.2.2.2.1 _ T Φ a u d
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.Q
