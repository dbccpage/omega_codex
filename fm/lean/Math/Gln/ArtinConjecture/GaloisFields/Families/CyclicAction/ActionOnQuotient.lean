import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.FixedClassicalPoint
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F12_zero
open ArtinGalois.Fam ArtinGalois.Fam.F12_zero
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

variable {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ} {Y : Cyc A A' f} (G : Gd Y)

include G in
theorem Gd.bijective_sS (hS : WeightRingProperties) : Function.Bijective (Y.sS c) := by
  obtain ⟨m, ⟨e⟩⟩ := (hS B D' c).1
  have : CompactSpace (Multiplicative (Fin m → ℤ_[B.p])) := inferInstanceAs (CompactSpace (Fin m → ℤ_[B.p]))
  have : T2Space (Multiplicative (Fin m → ℤ_[B.p])) := inferInstanceAs (T2Space (Fin m → ℤ_[B.p]))
  have : CompactSpace (WeightGroup D') := e.toHomeomorph.symm.compactSpace
  have : T2Space (WeightGroup D') := e.toHomeomorph.symm.t2Space
  have : CompactSpace (Dg D') := inferInstanceAs (CompactSpace (Fin D'.r → ℤ_[B.p]))
  have : T2Space (Dg D') := inferInstanceAs (T2Space (Fin D'.r → ℤ_[B.p]))
  let s : WeightGroup D' × Dg D' ≃* WeightGroup D' × Dg D' := MulEquiv.ofBijective Y.σ G.bij
  have hc : Continuous s.toEquiv := Y.cont
  have hi : Continuous s.symm.toMonoidHom := hc.continuous_symm_of_equiv_compact_to_t2
  have hid : ∀ x : WeightDiamondIwasawaAlgebra D' c, iwasawaAlgebraMap (RingHom.id c.O) (MonoidHom.id _) continuous_id x = x := fun x => by
    simp only [iwasawaAlgebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ArtinSoluble.Iwasawa.mapCoeff_id]
    exact ArtinSoluble.Iwasawa.push_id x
  refine ⟨Function.LeftInverse.injective (g := iwasawaAlgebraMap (RingHom.id _) s.symm.toMonoidHom hi) fun x => ?_,
    Function.RightInverse.surjective (g := iwasawaAlgebraMap (RingHom.id _) s.symm.toMonoidHom hi) fun x => ?_⟩
  · exact (ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_comp _ Y.cont _ hi (MonoidHom.id _) continuous_id (fun g => s.symm_apply_apply g) x).trans (hid x)
  · exact (ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_comp _ hi _ Y.cont (MonoidHom.id _) continuous_id (fun g => s.apply_symm_apply g) x).trans (hid x)

include G in
theorem Gd.sm_sS_eq_sm (s : WeightDiamondIwasawaAlgebra D' c) : Y.L.sm c (Y.sS c s) = Y.L.sm c s :=
  ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_comp _ Y.cont _ Y.L.cont _ Y.L.cont G.hν s

theorem Gd.heckeEvaluation_conjugate {χ χ' : Arith D'}
    (hχ : ∀ z : WeightGroup D' × Dg D', (χ'.μ z.1 : Ql B.p) * χ'.δ z.2 = (χ.μ (Y.σ z).1 : Ql B.p) * χ.δ (Y.σ z).2)
    {n : ℕ} (ho : G.Ok n) {φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {g : AbstractLevelHeckeAlgebra D' c n →+* Ql B.p} (hg : EvF n χ φ g)
    (hsat : ∀ w w' : RamanujanSelberg.Pl D'.K, MvP Y.γ w w' → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ∀ a, HasSatakeParameters₂ w φ' a → HasSatakeParameters₂ w' φ a) :
    EvF n χ' φ' (g.comp (G.tN c ho)) := by
  obtain ⟨⟨⟨ho', hgl, hcont⟩, hd⟩, hT⟩ := hg
  refine ⟨⟨⟨fun o => ?_, fun x => ?_, fun k => ?_⟩, fun d => ?_⟩, fun w i a hi hiN ha => ?_⟩
  · simp only [RingHom.comp_apply]
    rw [G.tN_algebraMap_eq_algebraMap_sN c ho, G.sN_algebraMap_eq c n]
    rw [show iwasawaGeneratorAction c (Y := Y) (algebraMap c.O _ o) = algebraMap c.O _ o from ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg _ _ o]
    exact ho' o
  · simp only [RingHom.comp_apply]
    rw [G.tN_algebraMap_eq_algebraMap_sN c ho, G.sN_algebraMap_eq c n]
    rw [show iwasawaGeneratorAction c (Y := Y) (gl x) = gl (sW (Y := Y) x) from ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄ _ _ _]
    refine (hgl _).trans ?_
    have := hχ (x, 1)
    rw [G.σ_inl] at this
    simpa using this.symm
  · obtain ⟨U, hU⟩ := hcont k
    obtain ⟨V, hV⟩ := ArtinGaloisProofs.F8R_T.proj_iwasawaAlgebraMap₂ (O := c.O) (sW (Y := Y)) continuous_sW U
    refine ⟨V, fun x hx => ?_⟩
    simp only [RingHom.comp_apply]
    rw [G.tN_algebraMap_eq_algebraMap_sN c ho, G.sN_algebraMap_eq c n]
    exact hU _ ((hV x).1 hx)
  · simp only [RingHom.comp_apply]
    rw [G.tN_algebraMap_eq_algebraMap_sN c ho, G.sN_of_eq_of_dn c n]
    refine (hd _).trans ?_
    have h := hχ (1, diamondRepresentativeLift d)
    have e : Y.σ (1, diamondRepresentativeLift d) = (1, diamondRepresentativeLift (G.dn n d)) :=
      (G.σ_inr _).trans rfl
    rw [e] at h
    simpa using h.symm
  · rw [RingHom.comp_apply, G.tN_hecke_eq_hecke_mvG, hT _ i a hi hiN (hsat _ _ (mv_spec Y w.1) w.2 a ha)]
    simp only [RamanujanSelberg.q, Gd.mvG, mv_norm]

variable [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕0 : FamilyThroughAnchor 𝔊 φ0}
  {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝓕' : FamilyThroughAnchor 𝔊' φ0'} {t0 : 𝓕'.TT →+* 𝓕0.TT}

theorem cl_norm (up : Up) (af : FamilyThroughAnchorTheorems) {χ : Arith D'} {x : 𝓕'.TT →+* Ql B.p} (hx : 𝓕'.Cl χ x) (a : 𝓕'.TT) :
    ‖x a‖ ≤ 1 := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb, -⟩ := (af B D' c H C 𝓕'.can h0).2 φ0' 𝓕'
  exact (hb χ x a hx).1

include G in
theorem Gd.ht_t0 (hle : ContainsBadPlacesAbove D D') (hm : IsHeckeRootPowerMap 𝓕' 𝓕0 (Y.L.sm c) t0) (w : ℕ → RamanujanSelberg.Pl D'.K) (hw : Off D' w) :
    (𝓕'.FamilyHeckePolynomial fun n => mv Y (w n)).map t0 = (𝓕'.FamilyHeckePolynomial w).map t0 := by
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8T_form.reach_le Y.L.reach
  obtain ⟨e, he⟩ := ArtinGaloisProofs.F9o_uniq.deg_const hK w
  have ho : Off D fun n => AutomorphicTensorProduct.und hK (w n) := by
    filter_upwards [hw, Y.L.hR] with n hn hR
    refine ArtinGaloisProofs.F8T_form.out_of hle hK n (fun _ i v' hv => ?_) (w n) hn
    obtain ⟨i', -, h⟩ := hR.2.1 i v' hv
    exact ⟨i', h⟩
  refine ArtinGaloisProofs.F9o_uniq.unique (hm.2 _ _ e (G.off_mv hw) ho (he.mono fun n hn => ⟨?_, ?_⟩)) (hm.2 _ _ e hw ho he)
  · refine liesOver_of_movedPlace hK (generator_inv_apply_mem_K Y) (mv_spec Y _) hn.1
      (fun x hx => by rw [mem_gal.1 (inv_mem Y.hγ.1) x hx]; exact hx) ?_
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies (AutomorphicTensorProduct.und hK (w n))
    refine ⟨P, hP, smul_max hP.1, ?_⟩
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul Y.hγ.1 P]
    exact hP.2
  · rw [mv_norm]
    exact hn.2

include G in
theorem Gd.t0_fix (hS : WeightRingProperties) (up : Up) (af : FamilyThroughAnchorTheorems) (hle : ContainsBadPlacesAbove D D') (hm : IsHeckeRootPowerMap 𝓕' 𝓕0 (Y.L.sm c) t0)
    {χ' : Arith D'} {x : 𝓕0.TT →+* Ql B.p} {Fs' : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ} (hA : 𝓕'.Appr χ' (x.comp t0) Fs')
    (t : bT D' c) : x (t0 (𝓕'.πT (G.bt c t))) = x (t0 (𝓕'.πT t)) := by
  refine G.inv_point 𝓕' hS hA (cl_norm up af hA.1) (fun s => ?_) (fun w hw => ?_) t
  · simp only [RingHom.comp_apply, hm.1, G.sm_sS_eq_sm]
  · rw [← Polynomial.map_map, G.ht_t0 hle hm w hw, Polynomial.map_map]

theorem Gd.fA (hI : AutomorphicInputs) (hS : WeightRingProperties) (up : Up) (af : FamilyThroughAnchorTheorems) (hRec : ApiRec) (hP : WeightGaloisActionBijective) (hC : ConjugateIsFormOfSameLevel)
    (hSd : Seed A' c φ0') (hle : ContainsBadPlacesAbove D D') (hb : IsFamilyBaseChangeMap 𝓕' 𝓕0 Y.L t0) :
    ∃ φ : 𝓕'.A ≃+* 𝓕'.A, (∀ t, φ (𝓕'.π t) = 𝓕'.π (G.bt c t)) ∧
      ∀ s, φ (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s) = algebraMap (WeightDiamondIwasawaAlgebra D' c) _ (Y.sS c s) := by
  obtain ⟨hm, -, -, h, hh, hbc⟩ := hb
  obtain ⟨χ0, x, Fs, hA, hx⟩ := ArtinGaloisProofs.F9o_uniq.dense 𝓕0 up af (h := algebraMap _ _ h) fun h0 =>
    hh (by rw [(map_eq_zero_iff _ (ArtinGaloisProofs.F9o_uniq.alg_inj 𝓕0)).1 h0, map_zero])
  obtain ⟨χ1, Fs1, hA1, -⟩ := hbc χ0 x Fs hA hx
  have hfix := G.t0_fix hS up af hle hm hA1
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, -, -, -, -, -, -, hden, hApx, hd⟩ := ((af B D' c H C 𝓕'.can h0).2 φ0' 𝓕').1
  have compat : ∀ s x, IsLimS D' c s x →
      (𝓕'.π.comp (G.bt c)) (levelwiseAlgebraMap D' c s) = ((algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A).comp (Y.sS c)) x := by
    intro s x hl
    let s' : bS D' c := fun n => if G.Ok n then G.sN c n (s n) else s n
    have e : G.bt c (levelwiseAlgebraMap D' c s) = levelwiseAlgebraMap D' c s' := by
      funext n
      show (if ho : G.Ok n then G.tN c ho else RingHom.id _) (algebraMap _ _ (s n)) = algebraMap _ _ (s' n)
      by_cases ho : G.Ok n
      · rw [dif_pos ho, G.tN_algebraMap_eq_algebraMap_sN, show s' n = _ from if_pos ho]
      · rw [dif_neg ho, RingHom.id_apply, show s' n = _ from if_neg ho]
    rw [RingHom.comp_apply, e, RingHom.comp_apply]
    refine 𝓕'.compat _ _ fun U k => ?_
    filter_upwards [G.lim c s x hl U k, G.ok] with n hn ho
    rw [show s' n = G.sN c n (s n) from if_pos ho]
    exact hn
  obtain ⟨⟨φ, hφ⟩, -⟩ := (hRec B D' c C.loci φ0' 𝓕').2 𝓕'.A (𝓕'.π.comp (G.bt c))
    ((algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A).comp (Y.sS c)) compat
    (fun r hr => by
      by_contra hcon
      apply hr
      rw [← Ideal.mem_bot, ← hden, Ideal.mem_sInf]
      rintro _ ⟨χ, z, hz, rfl⟩
      by_contra hzr
      obtain ⟨⟨Fz, hFz⟩, -⟩ := hApx χ z hz
      obtain ⟨χ', hfin', hχ', hev⟩ := hC hI hS hP B D D' c A A' f Y φ0' hSd χ hz.2.1
      obtain ⟨g, hg, hglim⟩ := hFz.1
      let F' : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ := fun n => Classical.epsilon fun φ' => IsForm n χ' φ' ∧
        ∀ w w' : RamanujanSelberg.Pl D'.K, MvP Y.γ w w' → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ∀ a, HasSatakeParameters₂ w φ' a → HasSatakeParameters₂ w' (Fz n) a
      let g' : ∀ n, AbstractLevelHeckeAlgebra D' c n →+* Ql B.p := fun n => if ho : G.Ok n then (g n).comp (G.tN c ho) else g n
      refine hcon ⟨Ql B.p, inferInstance, z, hzr, (hRec B D' c C.loci φ0' 𝓕').1 χ'
        (z.comp (𝓕'.π.comp (G.bt c))) F' hfin' ⟨g', ?_, fun t => ?_⟩⟩
      · filter_upwards [hg, hev, hFz.2, hd χ z Fz hz hFz, G.ok] with n hn hv hs htor ho
        have hex := Classical.epsilon_spec (hv (Fz n) hn.1 hs.1 htor.2.2)
        refine ⟨hex.1, ?_⟩
        rw [show g' n = _ from dif_pos ho]
        exact G.heckeEvaluation_conjugate hχ' ho hn.2 hex.2
      · refine (hglim (G.bt c t)).congr' (G.ok.mono fun n ho => ?_)
        dsimp only [g']
        rw [dif_pos ho]
        exact congrArg (g n) (G.bt_at_eq_tN c ho t))
    ⟨Ql B.p, inferInstance, (x.comp t0).comp (algebraMap 𝓕'.A 𝓕'.TT), by
      rw [show ((x.comp t0).comp (algebraMap 𝓕'.A 𝓕'.TT)).comp (𝓕'.π.comp (G.bt c)) = (x.comp t0).comp 𝓕'.πT from
        RingHom.ext fun t => hfix t]
      exact hA1.1.1, fun a ha => by
      rw [RingHom.mem_ker] at ha ⊢
      show x (t0 (𝓕'.πT (G.bt c a))) = 0
      rw [hfix a]
      show x (t0 (algebraMap _ _ (𝓕'.π a))) = 0
      rw [ha, map_zero, map_zero, map_zero]⟩
  have hφs : ∀ s, φ (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s) = algebraMap (WeightDiamondIwasawaAlgebra D' c) _ (Y.sS c s) := by
    intro s
    obtain ⟨l, hls, hl⟩ := (hS B D' c).2.1
    obtain ⟨s0, rfl⟩ := hls s
    rw [← 𝓕'.compat s0 (l s0) ((hl _ _).2 rfl)]
    exact (RingHom.congr_fun hφ _).trans (compat s0 _ ((hl _ _).2 rfl))
  have := 𝓕'.fin
  have hinj : Function.Injective φ := @ArtinGaloisProofs.FamilyLevelIndependence.ker_eq (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A 𝓕'.A _ _ _ _
    ((algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A).comp (Y.sS c)).toAlgebra _ _ φ hφs
    (𝓕'.inj.comp (G.bijective_sS hS).1)
  have hsurj : Function.Surjective φ := fun a => by
    obtain ⟨t, rfl⟩ := 𝓕'.surj a
    obtain ⟨u, rfl⟩ := G.surjective_bt c hS t
    exact ⟨𝓕'.π u, RingHom.congr_fun hφ u⟩
  exact ⟨RingEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun t => RingHom.congr_fun hφ t, hφs⟩

end ArtinGaloisProofs.F12_zero
