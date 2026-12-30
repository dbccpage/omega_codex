import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem in_zero {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w :=
  ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (Set.union_subset Set.subset_union_left (by simp [Datum.AuxiliaryPlaceSet₂])) h

theorem g0 {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w :=
  fun h' => h (in_zero h')

theorem T_one (n : ℕ) (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    T D c n w (i.val + 1) = AbstractLevelHeckeAlgebra.mk D c (X (Sum.inl (w, i))) := by
  unfold T; rw [dif_pos ⟨Nat.succ_pos _, i.2⟩]; rfl

theorem T_inv (n : ℕ) (w : PlaceOutsideLevel D n) : AbstractLevelHeckeAlgebra.mk D c (X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (X (Sum.inr w)) = 1 := by
  have h : AbstractLevelHeckeAlgebra.mk D c (X (Sum.inl (w, lastIndex₂ D)) * X (Sum.inr w)) = AbstractLevelHeckeAlgebra.mk D c 1 :=
    Ideal.Quotient.eq.2 (Ideal.subset_span ⟨w, rfl⟩)
  exact h

theorem hom_ext {n : ℕ} {R : Type} [CommRing R] {f g : AbstractLevelHeckeAlgebra D c n →+* R}
    (hs : ∀ s, f (algebraMap (LevelWeightDiamondAlgebra D c n) _ s) = g (algebraMap (LevelWeightDiamondAlgebra D c n) _ s))
    (hw : ∀ w i, 0 < i → i ≤ D.N → f (T D c n w i) = g (T D c n w i)) : f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => hs s) fun x => ?_)
  have key : ∀ w i, f (AbstractLevelHeckeAlgebra.mk D c (X (Sum.inl (w, i)))) = g (AbstractLevelHeckeAlgebra.mk D c (X (Sum.inl (w, i)))) := fun w i => by
    rw [← T_one]; exact hw w _ (Nat.succ_pos _) i.2
  rcases x with ⟨w, i⟩ | w
  · exact key w i
  · show f (AbstractLevelHeckeAlgebra.mk D c (X (Sum.inr w))) = g (AbstractLevelHeckeAlgebra.mk D c (X (Sum.inr w)))
    have h1 := congrArg f (T_inv (c := c) n w)
    have h2 := congrArg g (T_inv (c := c) n w)
    rw [map_mul, map_one] at h1 h2
    rw [← key] at h2
    exact inv_unique h1 h2

abbrev sc (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* MvPolynomial (Gen D 0) (LevelWeightDiamondAlgebra D c 0) :=
  (C : LevelWeightDiamondAlgebra D c 0 →+* MvPolynomial (Gen D 0) (LevelWeightDiamondAlgebra D c 0)).comp (sn0 n)

def mvPolynomialToLevelZero (n : ℕ) : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →+* MvPolynomial (Gen D 0) (LevelWeightDiamondAlgebra D c 0) :=
  eval₂Hom (sc n) (Sum.elim (fun wi => X (Sum.inl (⟨wi.1.1, g0 wi.1.2⟩, wi.2))) fun w => X (Sum.inr ⟨w.1, g0 w.2⟩))

def psi (n : ℕ) : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c 0 :=
  Ideal.Quotient.lift (heckeRelationIdeal D c n) ((Ideal.Quotient.mk (heckeRelationIdeal D c 0)).comp (mvPolynomialToLevelZero n)) (by
    show heckeRelationIdeal D c n ≤ RingHom.ker ((Ideal.Quotient.mk (heckeRelationIdeal D c 0)).comp (mvPolynomialToLevelZero n))
    refine Ideal.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨w.1, g0 w.2⟩, ?_⟩)
    simp [mvPolynomialToLevelZero])

theorem psi_mk (n : ℕ) (P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : psi n (AbstractLevelHeckeAlgebra.mk D c P) = AbstractLevelHeckeAlgebra.mk D c (mvPolynomialToLevelZero n P) := rfl

theorem psi_alg (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) : psi n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c 0) _ (sn0 n s) := by
  show psi n (AbstractLevelHeckeAlgebra.mk D c (C s)) = AbstractLevelHeckeAlgebra.mk D c (C (sn0 n s))
  rw [psi_mk]; simp [mvPolynomialToLevelZero]

theorem psi_T (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) : psi (c := c) n (T D c n w i) = T D c 0 ⟨w.1, g0 w.2⟩ i := by
  unfold T
  split_ifs with h h'
  · rw [psi_mk]; simp [mvPolynomialToLevelZero]
  · exact map_one _
  · exact map_zero _

theorem psi_heckeMapsToLevelZero (n : ℕ) (t : AbstractLevelHeckeAlgebra D c n) : HeckeMapsToLevelZero n t (psi n t) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective t
  change HeckeMapsToLevelZero n (AbstractLevelHeckeAlgebra.mk D c P) (psi n (AbstractLevelHeckeAlgebra.mk D c P))
  rw [psi_mk]
  refine ⟨P, rfl, congrArg (AbstractLevelHeckeAlgebra.mk D c) (RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_) P)⟩
  · simp only [mvPolynomialToLevelZero, eval₂Hom_C]
  · simp only [mvPolynomialToLevelZero, eval₂Hom_X']
    rcases x with ⟨⟨w, hw⟩, i⟩ | ⟨w, hw⟩
    · exact dif_pos (g0 hw)
    · exact dif_pos (g0 hw)

set_option maxHeartbeats 800000 in
theorem exists_f0 {χ : Arith D} (hδ : χ.δ = 1) {y : bT D c →+* Ql B.p} (h : LiesOverCharacter χ y) :
    ∃ f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p, EvS χ 0 f0 := by
  obtain ⟨fS, ⟨h1, h2, h3⟩, -⟩ := h
  have hw : IsIwasawaCharacterExtension χ (fS.comp (inW D c)) := by
    refine ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩
    · show fS (inW D c (algebraMap c.O _ o)) = _
      rw [show inW D c (algebraMap c.O _ o) = algebraMap c.O _ o by simp [inW, iwasawaAlgebraMap], h1]
    · show fS (inW D c (gl g)) = _
      rw [show inW D c (gl g) = gl (g, 1) by simp [inW, iwasawaAlgebraMap, gl]; rfl, h2]
      simp [hδ]
    · obtain ⟨U, hU⟩ := h3 k
      obtain ⟨U', hU'⟩ := ArtinSoluble.Iwasawa.exists_level
        (⟨MonoidHom.inl (WeightGroup D) (Dg D), Continuous.prodMk_left 1⟩ : WeightGroup D →ₜ* (WeightGroup D × Dg D)) U
      refine ⟨U', fun x hx => hU _ ?_⟩
      simp only [inW, iwasawaAlgebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [ArtinSoluble.Iwasawa.proj_push _ U' U hU', ArtinSoluble.Iwasawa.mapCoeff_id, hx, map_zero]
  refine ⟨MonoidAlgebra.liftNCRingHom (fS.comp (inW D c)) (1 : DiamondGroupModPow D 0 →* Ql B.p) (fun _ _ => Commute.all _ _), ?_, ?_⟩
  · convert hw using 1
    refine RingHom.ext fun s => ?_
    simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact (MonoidAlgebra.liftNC_single _ _ _ _).trans (mul_one _)
  · intro d
    rw [hδ]
    refine ((MonoidAlgebra.liftNC_single _ _ _ _).trans (by simp))

theorem mv_exists {g : AbsGaloisRat} (w : RamanujanSelberg.Pl D.K) : ∃ w', MapsPlaceTo₅ D g w w' := by
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w
  have hpr : (g • P).IsMaximal := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g)
  have hbot : (g • P).under (𝓞 D.K) ≠ ⊥ := by
    intro h
    have hm : (Ideal.absNorm w.asIdeal : 𝓞 D.K) ∈ P.under (𝓞 D.K) := hPw ▸ Ideal.absNorm_mem _
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at hm
    have hm' : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 D.K) ∈ (g • P).under (𝓞 D.K) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      convert hm using 1
      exact map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g⁻¹) _
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff] at hm'
    exact w.ne_bot hm'
  exact ⟨⟨(g • P).under (𝓞 D.K), hpr.isPrime.under _, hbot⟩, P, hP, hPw, rfl⟩

theorem mvF_spec {g : AbsGaloisRat} (w : RamanujanSelberg.Pl D.K) : MapsPlaceTo₅ D g w (mvF g w) := Classical.epsilon_spec (mv_exists w)

theorem mv_in {g : AbsGaloisRat} (hg : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') (Z : Set (RamanujanSelberg.Pl D.F)) :
    D.LiesAbovePlaceSet₂ Z w' ↔ D.LiesAbovePlaceSet₂ Z w := by
  obtain ⟨P, hP, h1, h2⟩ := h
  have e : ArtinGaloisProofs.LevelGaloisStability.dn D.hFK w' = ArtinGaloisProofs.LevelGaloisStability.dn D.hFK w := by
    rw [← ArtinGaloisProofs.LevelGaloisStability.under_dn D.hFK h1, ← ArtinGaloisProofs.LevelGaloisStability.under_dn D.hFK h2]
    exact ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hg.1 P
  simp only [Datum.LiesAbovePlaceSet₂, ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK, e]

end ArtinGaloisProofs.f7_72
