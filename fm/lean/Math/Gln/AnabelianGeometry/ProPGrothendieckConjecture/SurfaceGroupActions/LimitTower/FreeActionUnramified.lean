import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulCompactAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois

theorem fin_gal {M L Ω E : Type} [Field M] [Field L] [CharZero L] [Field Ω] [IsAlgClosed Ω] [Algebra M L] [Algebra L Ω] [Algebra M Ω]
    [IsScalarTower M L Ω] [Algebra.IsAlgebraic L Ω] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (Φ : E →* RingAut L) (hi : Function.Injective Φ) (hO : ∀ z, IsOpen {e | Φ e z = z})
    (hF : ∀ z, (∀ e, Φ e z = z) → z ∈ Set.range (algebraMap M L)) (hM : ∀ e m, Φ e (algebraMap M L m) = algebraMap M L m) :
    Algebra.IsAlgebraic M Ω ∧ ∃ i : (Ω ≃ₐ[M] Ω) →* E, Continuous i ∧ Function.Surjective i ∧
      (∀ s z, algebraMap L Ω (Φ (i s) z) = s (algebraMap L Ω z)) ∧ ∀ x, (∀ s, i s = 1 → s x = x) → x ∈ Set.range (algebraMap L Ω) := by
  have := isGalois_of_isOpen_stabiliser hO hF
  have hA : Algebra.IsAlgebraic M Ω := Algebra.IsAlgebraic.trans M L Ω
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have hb : Function.Bijective (actionToAlgEquiv hM) := ⟨fun a b h => hi (RingEquiv.ext fun z => AlgEquiv.congr_fun h z), fun δ => by
    obtain ⟨f, hf⟩ := exists_group_element_eq_algEquiv hO hF hM δ
    exact ⟨f, AlgEquiv.ext hf⟩⟩
  let φ := MulEquiv.ofBijective _ hb
  let i : (Ω ≃ₐ[M] Ω) →* E := φ.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom L)
  have h1 : ∀ s z, algebraMap L Ω (Φ (i s) z) = s (algebraMap L Ω z) := fun s z => by
    have : Φ (i s) z = AlgEquiv.restrictNormalHom L s z := AlgEquiv.congr_fun (φ.apply_symm_apply _) z
    rw [this]
    exact AlgEquiv.restrictNormal_commutes s L z
  refine ⟨hA, i, continuous_of_isLocallyConstant_action hi hO i fun z => ?_, φ.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω), h1, fun x hx => ?_⟩
  · refine IsLocallyConstant.desc _ (algebraMap L Ω) ?_ (algebraMap L Ω).injective
    have := isLocallyConstant_orbit_map₂ (G := Ω ≃ₐ[M] Ω) (af := MulSemiringAction.toRingAut _ Ω) (fun y => stabilizer_isOpen_of_isIntegral (K := M) y) (algebraMap L Ω z)
    convert this using 1
    exact funext fun s => h1 s z
  · refine (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 fun t => hx (t.restrictScalars M) (hi (RingEquiv.ext fun z => ?_))
    refine (algebraMap L Ω).injective ?_
    rw [h1, map_one]
    exact t.commutes z

section
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group Q] [TopologicalSpace Q]
theorem fin_tr (T : BranchedGaloisCover k Q) {n : ℕ} (hT : T.IsFreeOnPlacesWithGenus n) (σ : k ≃+* k') : ∃ (T' : BranchedGaloisCover k' Q) (J : T'.KK ≃+* T.KK), T'.IsFreeOnPlacesWithGenus n ∧
    (∀ c, J (algebraMap k' _ (σ c)) = algebraMap k _ c) ∧ ∀ d z, J (T'.af d z) = T.af d (J z) := by
  let iA : Algebra k' T.KK := ((algebraMap k T.KK).comp σ.symm.toRingHom).toAlgebra
  have he : ∀ c, algebraMap k' T.KK (σ c) = algebraMap k _ c := fun c => congrArg (algebraMap k T.KK) (σ.symm_apply_apply c)
  have hL : ProfiniteSurfaceGroupLocal.Lin k' T.af := ⟨fun d c => T.lin.1 d _, T.lin.2⟩
  have hm : ∀ z, z ∈ fx k' T.af ⊤ ↔ z ∈ fx k T.af ⊤ := fun z => by rw [mem_fixedField_top_iff₂ _ hL.1, mem_fixedField_top_iff₂ _ T.lin.1]
  let f : fx k T.af ⊤ →+* fx k' T.af ⊤ := (fx k T.af ⊤).subtype.codRestrict (fx k' T.af ⊤) fun z => (hm z.1).2 z.2
  have hf : Function.Bijective f := ⟨f.injective, fun z => ⟨⟨z.1, (hm _).1 z.2⟩, rfl⟩⟩
  have h3 : IsFunctionFieldOfGenus k' (fx k' T.af ⊤) n := @genus_transport_of_ringEquiv k k' _ _ _ _ _ _ σ.toRingHom.toAlgebra σ.surjective _ _ _ _ _ _
    (RingEquiv.ofBijective f hf) (fun c => Subtype.ext (he c).symm) n hT.1
  have h4 : ∀ (O : Place k' T.KK) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1 := fun O d h =>
    hT.2 ⟨O.1, fun c => he c ▸ O.2.1 _, O.2.2⟩ d h
  exact ⟨⟨T.KK, T.af, hL, T.inj, ⟨n, h3⟩, ∅, fun O d hd hO => (hd (h4 O d hO)).elim⟩, RingEquiv.refl _, ⟨h3, h4⟩, he, fun _ _ => rfl⟩
end

theorem fin_nu (p : ℕ) [Fact p.Prime] {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω}
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hC : Cv L ∅) (hP : ProP p Q) {h : Ge L →* Q} (hc : Continuous h)
    (hs : Function.Surjective h) {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e} (hR : Rep L h T e) {g : ℕ} (hT : T.IsFreeOnPlacesWithGenus g) : MaxProPUnramifiedKernel L ∅ p ≤ h.ker := by
  obtain ⟨-, -, -, hi, -⟩ := geometricGroup_comparison p K Ω L ∅ hC
  have := hC.2.2.2.1
  intro m hm
  by_contra hm1
  obtain ⟨N, n4⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := {h m}ᶜ) isOpen_compl_singleton
    fun e => hm1 e.symm
  refine n4 (a := h m) (Subgroup.mem_sInf.1 hm (N.toSubgroup.comap h) ⟨N.isNormal'.comap _, N.isOpen'.preimage hc, ?_, fun V hV _ s hsV => ?_⟩) rfl
  · rw [N.toSubgroup.index_comap_of_surjective hs]
    exact hP _ N.isOpen' N.isNormal'
  · obtain ⟨O, hO⟩ := rep_dn (L := L) e (fun a => (hR.1 _).2 fun s _ => s.1.commutes a) hV
    have := hT.2 O (h s) fun z => by rw [← hO, ← hO, hR.2]; exact (hi V hV s).2 hsV _
    rw [Subgroup.mem_comap, this]
    exact N.toSubgroup.one_mem

theorem fin_cl {F k Ω : Type} [Field F] [Field k] [IsAlgClosed k] [Field Ω] [Algebra F k] [Algebra.IsAlgebraic F k] [Algebra F Ω]
    (θ : k →ₐ[F] Ω) : ∃ σ : k ≃+* algebraicClosure F Ω, ∀ c, (σ c : Ω) = θ c := by
  let f : k →+* algebraicClosure F Ω := θ.toRingHom.codRestrict _ fun c =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ)
  let _ := f.toAlgebra
  have : IsScalarTower F k (algebraicClosure F Ω) := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (θ.commutes c).symm
  have : Algebra.IsAlgebraic k (algebraicClosure F Ω) := Algebra.IsAlgebraic.tower_top (K := F) k
  exact ⟨RingEquiv.ofBijective f IsAlgClosed.algebraMap_bijective_of_isIntegral, fun _ => rfl⟩

theorem fin_hom {A B C : Type} [Field A] [Field B] [Field C] (f : A →+* C) (e : B →+* C) (h : ∀ a, ∃ b, e b = f a) :
    ∃ u : A →+* B, ∀ a, e (u a) = f a := by
  choose u hu using h
  exact ⟨⟨⟨⟨u, e.injective (by simp [hu])⟩, fun _ _ => e.injective (by simp [hu])⟩, e.injective (by simp [hu]),
    fun _ _ => e.injective (by simp [hu])⟩, hu⟩

theorem fin_grp {A B C : Type} [Group A] [Group B] [Group C] (f : A →* C) (e : B →* C) (he : Function.Injective e) (h : ∀ a, ∃ b, e b = f a) :
    ∃ u : A →* B, ∀ a, e (u a) = f a := by
  choose u hu using h
  exact ⟨⟨⟨u, he (by simp [hu])⟩, fun _ _ => he (by simp [hu])⟩, hu⟩

theorem fin_of : allTowerAction → allFiniteLevelExtension → allTowerFiniteness := by
  intro hACT hFN p _ k _ _ _ Q _ _ _ _ _ _ g a b F E _ _ _ _ _ _ _ _ j π κ hS hSf hι hjc hj hπc hπ hk hκ T hT hov
  obtain ⟨Φ, hΦ, hΦj, hO⟩ := hACT p k Q a b F E j π κ hS hSf hι hjc hj hπc hπ hk hκ T hT hov
  replace hFN := hFN p k Q a b F E j π κ hS hSf hι hjc hj hπc hπ hk hκ T Φ hΦ hΦj hO
  have hi : Function.Injective Φ := (injective_iff_map_eq_one Φ).2 fun e he => by
    have h1 : e ∈ π.ker := AlgEquiv.ext fun c => (algebraMap k T.KK).injective (by rw [← (hΦ e).1, he]; rfl)
    obtain ⟨q, rfl⟩ := hk ▸ h1
    rw [hΦj, ← map_one T.af] at he
    rw [T.inj he, map_one]
  obtain ⟨Ω, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω), IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω :=
    ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k T.KK).injective
  have : CharZero F := (algebraMap F k).charZero
  obtain ⟨_, θ, hθ⟩ : ∃ (_ : Algebra F Ω) (θ : k →ₐ[F] Ω), ∀ c, θ c = algebraMap T.KK Ω (algebraMap k _ c) := by
    let _ : Algebra F Ω := (((algebraMap T.KK Ω).comp (algebraMap k _)).comp (algebraMap F k)).toAlgebra
    exact ⟨inferInstance, ⟨(algebraMap T.KK Ω).comp (algebraMap k _), fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F Ω, ∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z :=
    ⟨{ carrier := {y | ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z}
       mul_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x * y, by rw [map_mul, hx, hy], fun e => by rw [map_mul, hx', hy']⟩
       add_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, by rw [map_add, hx, hy], fun e => by rw [map_add, hx', hy']⟩
       algebraMap_mem' := fun c => ⟨_, (hθ _).symm.trans (θ.commutes c), fun e => by rw [(hΦ e).1, AlgEquiv.commutes]⟩
       inv_mem' := fun _ ⟨x, hx, hx'⟩ => ⟨x⁻¹, by rw [map_inv₀, hx], fun e => by rw [map_inv₀, hx']⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨c1, c2, c3⟩ := hFN Ω (algebraMap T.KK Ω) M (fun c => (hθ _).symm.trans (θ.commutes c)) hM
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) (algebraMap T.KK Ω) fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  let _ := u.toAlgebra
  have : IsScalarTower M T.KK Ω := IsScalarTower.of_algebraMap_eq fun m => (hu m).symm
  obtain ⟨c4, i, hic, his, hie, hif⟩ := fin_gal (M := M) (Ω := Ω) Φ hi hO
    (fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, (algebraMap T.KK Ω).injective (hu _)⟩) fun e m => by
      obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
      have : algebraMap M T.KK m = z := (algebraMap T.KK Ω).injective ((hu m).trans hz.symm)
      rw [this, hz']
  have hC : Cv M ∅ := ⟨c1, c2, c3, c4, Set.finite_empty⟩
  have hπi : ∀ s y, θ (π (i s) y) = s (θ y) := fun s y => by rw [hθ, hθ, ← hie, (hΦ _).1]
  obtain ⟨σ, hσ⟩ := fin_cl θ
  have hG : ∀ s, s ∈ Ge M ↔ i s ∈ j.range := fun s => by
    rw [← hk, mem_Ge_iff_fixes_algebraic]
    refine ⟨fun H => AlgEquiv.ext fun c => θ.injective ?_, fun H x hx => ?_⟩
    · exact (hπi s c).trans (H _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ))
    · obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
      obtain rfl : θ c = x := (hσ c).symm.trans (congrArg Subtype.val hc)
      rw [← hπi, MonoidHom.mem_ker.1 H]
      rfl
  obtain ⟨h, hh⟩ := fin_grp (i.comp (Ge M).subtype) j hj fun s => (hG s.1).1 s.2
  replace hh : ∀ s : Ge M, j (h s) = i s.1 := hh
  have hc : Continuous h := by
    rw [(hjc.isClosedEmbedding hj).isInducing.continuous_iff]
    exact (hic.comp continuous_subtype_val).congr fun s => (hh s).symm
  have hs : Function.Surjective h := fun q => by
    obtain ⟨s, e⟩ := his (j q)
    exact ⟨⟨s, (hG s).2 ⟨q, e.symm⟩⟩, hj ((hh _).trans e)⟩
  have hker : i.ker = h.ker.map (Ge M).subtype := by
    ext s
    refine ⟨fun H => ⟨⟨s, (hG s).2 ⟨1, (map_one j).trans H.symm⟩⟩, hj ((hh _).trans (H.trans (map_one j).symm)), rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact (hh t).symm.trans ((congrArg j ht).trans (map_one j))
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosed.of_ringEquiv k _ σ
  obtain ⟨T', J, hT', hJ, hJa⟩ := fin_tr T hT σ
  let e : T'.KK →ₐ[algebraicClosure F Ω] Ω := ⟨(algebraMap T.KK Ω).comp J.toRingHom, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg (algebraMap T.KK Ω) (hJ c)).trans ((hθ c).symm.trans (hσ c).symm)⟩
  have he : ∀ z, e z = algebraMap T.KK Ω (J z) := fun _ => rfl
  have h2 : ∀ s z, e (T'.af (h s) z) = s.1 (e z) := fun s z => by rw [he, he, hJa, ← hΦj, hh, hie]
  have hR : Rep M h T' e := by
    refine ⟨fun x => ⟨?_, fun H => ?_⟩, h2⟩
    · rintro ⟨z, rfl⟩ s hs
      rw [← h2, MonoidHom.mem_ker.1 hs, map_one]
      rfl
    · obtain ⟨z, rfl⟩ := hif x fun s hs => by
        obtain ⟨t, ht, rfl⟩ := hker.le hs
        exact H t ht
      exact ⟨J.symm z, by rw [he, J.apply_symm_apply]⟩
  have hQ : IsStableUnramifiedProPQuotient M ∅ p h := ⟨hc, hs, fin_nu p hC hS.2.1 hc hs hR hT', hker ▸ i.normal_ker⟩
  have hN := (genusOverAlgebraicClosure_holds p F Ω Q M ∅ g _ _ h hS.1 hC hSf hQ (hι.map (·.comp σ.symm.toRingHom)) T' e hR).1 hT'
  exact ⟨Ω, _, _, inferInstance, M, θ, i, hC, hic, his, hN ▸ hker, hπi⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
