import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.ActionOnQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F12_zero
open ArtinGalois.Fam ArtinGalois.Fam.F12_zero
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem map_ringZPow {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {x : R} (h : IsUnit x) (e : ℤ) :
    g (ringZPow x e) = ringZPow (g x) e := by
  unfold ringZPow
  split_ifs
  · exact map_pow g x _
  · obtain ⟨u, rfl⟩ := h
    rw [map_pow, Ring.inverse_unit, show g ↑u = ↑(Units.map (g : R →* S) u) from rfl, Ring.inverse_unit]
    simp

theorem extend {A : Type} [CommRing A] [IsDomain A] (φ : A ≃+* A) :
    ∃ g : integralClosure A (FractionRing A) ≃+* integralClosure A (FractionRing A),
      ∀ a, g (algebraMap A _ a) = algebraMap A _ (φ a) := by
  have hmem : ∀ (ψ : A ≃+* A) (u : FractionRing A), IsIntegral A u →
      IsIntegral A (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing A) (L := FractionRing A) ψ u) := by
    rintro ψ u ⟨p, hp, hu⟩
    refine ⟨p.map (ψ : A →+* A), hp.map _, ?_⟩
    rw [eval₂_map]
    have := congrArg (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing A) (L := FractionRing A) ψ).toRingHom hu
    rw [Polynomial.hom_eval₂, map_zero] at this
    refine Eq.trans ?_ this
    congr 1
    ext a
    simp
  let Φ := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing A) (L := FractionRing A) φ
  refine ⟨{ toFun := fun u => ⟨Φ u.1, hmem φ _ u.2⟩
            invFun := fun u => ⟨Φ.symm u.1, ?_⟩
            left_inv := fun u => Subtype.ext (Φ.symm_apply_apply u.1)
            right_inv := fun u => Subtype.ext (Φ.apply_symm_apply u.1)
            map_mul' := fun u v => Subtype.ext (map_mul Φ u.1 v.1)
            map_add' := fun u v => Subtype.ext (map_add Φ u.1 v.1) }, fun a => Subtype.ext ?_⟩
  · have := hmem φ.symm u.1 u.2
    simp only [Φ, IsFractionRing.ringEquivOfRingEquiv, IsLocalization.ringEquivOfRingEquiv_symm]
    exact this
  · show Φ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (φ a)
    simp [Φ]

variable {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ} {Y : Cyc A A' f} (G : Gd Y)

theorem Gd.tN_coeff_Hn_eq_coeff_Hn_mvG {n : ℕ} (ho : G.Ok n) (w : PlaceOutsideLevel D' n) (k : ℕ) :
    G.tN c ho ((LevelHeckePolynomial D' c n w).coeff k) = (LevelHeckePolynomial D' c n (G.mvG ho w)).coeff k := by
  by_cases hk : k ≤ D'.N
  · rw [coeff_heckePolynomial n w k hk, coeff_heckePolynomial n _ k hk, map_mul, G.tN_hecke_eq_hecke_mvG, map_mul, map_pow, map_neg, map_one, map_ringZPow _ ?_,
      map_natCast, show Ideal.absNorm (G.mvG ho w).1.asIdeal = Ideal.absNorm w.1.asIdeal from mv_norm _]
    simpa using ((ArtinGaloisProofs.OldFormDetection.isUnit_q (c := c) w).map (algebraMap c.O (WeightIwasawaAlgebra D' c))).map
      ((algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n)).comp (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n)))
  · simp [LevelHeckePolynomial, finsetSum_coeff, coeff_monomial, hk]

variable [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕0 : FamilyThroughAnchor 𝔊 φ0}
  {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝓕' : FamilyThroughAnchor 𝔊' φ0'} {t0 : 𝓕'.TT →+* 𝓕0.TT}

theorem Gd.gam_mk (up : Up) (af : FamilyThroughAnchorTheorems) (φ : 𝓕'.A ≃+* 𝓕'.A) (hφ : ∀ t, φ (𝓕'.π t) = 𝓕'.π (G.bt c t))
    (hs : ∀ s, φ (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s) = algebraMap (WeightDiamondIwasawaAlgebra D' c) _ (Y.sS c s)) :
    ∃ g : 𝓕'.TT ≃+* 𝓕'.TT, Y.IsGam 𝓕' g ∧ ∀ t, g (𝓕'.πT t) = 𝓕'.πT (G.bt c t) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓕'.TT ≃+* 𝓕'.TT,
      ∀ a, g (algebraMap 𝓕'.A 𝓕'.TT a) = algebraMap 𝓕'.A 𝓕'.TT (φ a) := extend φ
  have hπ : ∀ t, g (𝓕'.πT t) = 𝓕'.πT (G.bt c t) := fun t =>
    (hg (𝓕'.π t)).trans (congrArg (algebraMap 𝓕'.A 𝓕'.TT) (hφ t))
  refine ⟨g, ⟨fun s => (hg _).trans (congrArg (algebraMap 𝓕'.A 𝓕'.TT) (hs s)), fun w w' hw hww => ?_⟩, hπ⟩
  ext k
  rw [Polynomial.coeff_map, FamilyThroughAnchor.FamilyHeckePolynomial, FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map, Polynomial.coeff_map]
  refine (hπ _).trans ?_
  rw [← sub_eq_zero, ← map_sub]
  refine ArtinGaloisProofs.F9o_uniq.vanish 𝓕' up af _ ?_
  filter_upwards [hw, hww, G.ok] with n hn hnn ho f
  obtain ⟨P, hP, hP'⟩ := hnn
  have e : w' n = mv Y (w n) := (mv_eq Y ⟨P, hP, hP'⟩).symm
  have hn' : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) (w' n) := fun h => hn ((G.in_mv ho _).1 (e ▸ h))
  have e1 := congrArg (fun P => P.coeff k) (ArtinGaloisProofs.F9o_uniq.map_heckePolynomial_levelProj (c := c) w n hn)
  have e2 := congrArg (fun P => P.coeff k) (ArtinGaloisProofs.F9o_uniq.map_heckePolynomial_levelProj (c := c) w' n hn')
  rw [Polynomial.coeff_map] at e1 e2
  have e3 : G.mvG ho ⟨w n, hn⟩ = ⟨w' n, hn'⟩ := Subtype.ext e.symm
  show f (prT D' c n (G.bt c ((LimitHeckePolynomial₂ D' c w).coeff k) - (LimitHeckePolynomial₂ D' c w').coeff k)) = 0
  rw [map_sub, show prT D' c n (G.bt c ((LimitHeckePolynomial₂ D' c w).coeff k)) = G.tN c ho (prT D' c n ((LimitHeckePolynomial₂ D' c w).coeff k)) from
    G.bt_at_eq_tN c ho _, e1, e2]
  refine (congrArg f (sub_eq_zero.2 ((G.tN_coeff_Hn_eq_coeff_Hn_mvG (c := c) ho ⟨w n, hn⟩ k).trans ?_))).trans (map_zero f)
  exact congrArg (fun v => (LevelHeckePolynomial D' c n v).coeff k) e3

theorem gam_unique (up : Up) (af : FamilyThroughAnchorTheorems) {g g' : 𝓕'.TT ≃+* 𝓕'.TT} (h : Y.IsGam 𝓕' g) (h' : Y.IsGam 𝓕' g') :
    g' = g := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, ⟨a0, ha0, hxa⟩, hgood, -⟩, -⟩ := ((af B D' c H C 𝓕'.can h0).2 φ0' 𝓕').1
  let k : 𝓕'.TT ≃+* 𝓕'.TT := g'.trans g.symm
  refine RingEquiv.ext fun u => ?_
  suffices hu : k u = u by
    exact (g.apply_symm_apply (g' u)).symm.trans (congrArg g hu)
  by_contra hne
  have ha : algebraMap 𝓕'.A 𝓕'.TT a0 ≠ 0 := fun h0 =>
    hxa (by rw [(map_eq_zero_iff _ (ArtinGaloisProofs.F9o_uniq.alg_inj 𝓕')).1 h0, map_zero])
  obtain ⟨χ, x, Fs, hA, hx⟩ := ArtinGaloisProofs.F9o_uniq.dense 𝓕' up af
    (mul_ne_zero (sub_ne_zero.2 hne) (fun h => ha (k.injective (h.trans (map_zero k).symm))))
  rw [map_mul, map_sub] at hx
  obtain ⟨hx0, hxa'⟩ := mul_ne_zero_iff.1 hx
  have hks : ∀ s, k (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s) = algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s := fun s => by
    show g.symm (g' _) = _
    rw [h'.1, ← h.1]
    exact g.symm_apply_apply _
  have hcl : 𝓕'.Cl χ (x.comp k.toRingHom) := by
    refine ⟨(hgood (Ql B.p) (((x.comp k.toRingHom)).comp (algebraMap 𝓕'.A 𝓕'.TT))).2 ⟨a0, ha0, hxa'⟩, hA.1.2.1, ?_⟩
    rw [show (x.comp k.toRingHom).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) = x.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) from
      RingHom.ext fun s => congrArg x (hks s)]
    exact hA.1.2.2
  have := ArtinGaloisProofs.F9o_uniq.sep 𝓕' up af hcl hA.1 fun w hw => by
    rw [← Polynomial.map_map]
    congr 1
    have hm : ∀ᶠ n in NatHyperfilter₂, MvP Y.γ (w n) (mv Y (w n)) := Eventually.of_forall fun n => mv_spec Y _
    ext i
    have e1 := congrArg (fun P => P.coeff i) (h.2 w _ hw hm)
    have e2 := congrArg (fun P => P.coeff i) (h'.2 w _ hw hm)
    rw [Polynomial.coeff_map] at e1 e2 ⊢
    show g.symm (g' _) = _
    refine (g.symm_apply_eq).2 ?_
    exact (e2.trans e1.symm)
  exact hx0 (sub_eq_zero.2 (RingHom.congr_fun this u))

theorem Gd.t0_gam (hS : WeightRingProperties) (up : Up) (af : FamilyThroughAnchorTheorems) (hle : ContainsBadPlacesAbove D D') (hb : IsFamilyBaseChangeMap 𝓕' 𝓕0 Y.L t0)
    {g : 𝓕'.TT ≃+* 𝓕'.TT} (hπ : ∀ t, g (𝓕'.πT t) = 𝓕'.πT (G.bt c t)) (a : 𝓕'.TT) : t0 (g a) = t0 a := by
  obtain ⟨hm, -, -, h, hh, hbc⟩ := hb
  by_contra hne
  obtain ⟨χ, x, Fs, hA, hx⟩ := ArtinGaloisProofs.F9o_uniq.dense 𝓕0 up af
    (mul_ne_zero (sub_ne_zero.2 hne) (show algebraMap 𝓕0.A 𝓕0.TT h ≠ 0 from fun h0 =>
      hh (by rw [(map_eq_zero_iff _ (ArtinGaloisProofs.F9o_uniq.alg_inj 𝓕0)).1 h0, map_zero])))
  rw [map_mul, map_sub] at hx
  obtain ⟨hx0, hxh⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨χ', Fs', hA', -⟩ := hbc χ x Fs hA hxh
  have hfix : ((x.comp t0).comp g.toRingHom).comp 𝓕'.πT = (x.comp t0).comp 𝓕'.πT := RingHom.ext fun t => by
    show x (t0 (g (𝓕'.πT t))) = x (t0 (𝓕'.πT t))
    rw [hπ]
    exact G.t0_fix hS up af hle hm hA' t
  have hcl : 𝓕'.Cl χ' ((x.comp t0).comp g.toRingHom) := by
    refine ⟨?_, hA'.1.2.1, ?_⟩
    · show 𝔊'.good _ _
      rw [hfix]
      exact hA'.1.1
    · rw [show ((x.comp t0).comp g.toRingHom).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) =
        (x.comp t0).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) from RingHom.ext fun s => ?_]
      · exact hA'.1.2.2
      · obtain ⟨t, ht⟩ := 𝓕'.surj (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A s)
        have := RingHom.congr_fun hfix t
        show x (t0 (g (algebraMap 𝓕'.A 𝓕'.TT _))) = x (t0 (algebraMap 𝓕'.A 𝓕'.TT _))
        rw [← ht]
        exact this
  have := ArtinGaloisProofs.F9o_uniq.sep 𝓕' up af hcl hA'.1 fun w _ => by
    rw [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map, Polynomial.map_map, hfix]
  exact hx0 (sub_eq_zero.2 (RingHom.congr_fun this a))

end ArtinGaloisProofs.F12_zero
