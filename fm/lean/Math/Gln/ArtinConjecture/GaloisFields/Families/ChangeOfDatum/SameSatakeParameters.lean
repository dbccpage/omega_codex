import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.SameFields
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact

set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B}

theorem ne_zero_of_cuspidal {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ) : φ ≠ 0 := h.1.ne

theorem cuspidal_of_isForm {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : IsAlmostSphericalCuspForm φ := by
  refine ⟨h.1, ?_⟩
  obtain ⟨ψ, hψ, hne, -⟩ := h.2.2.2.2.1
  by_contra hs
  refine hne ?_
  have : ArtinGalois.Aut.SatakeSpan φ = ⊥ := by
    rw [ArtinGalois.Aut.SatakeSpan, Submodule.span_eq_bot]
    exact fun x hx => absurd hx.1 hs
  rw [this] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

theorem pair {K K' : Fld} [NumberField K] [NumberField K'] (hK : K' = K) {n : ℕ} {φ1 φ2 : RamanujanSelberg.G K n → ℂ}
    {φ1' φ2' : RamanujanSelberg.G K' n → ℂ} (h1 : IsCuspidalBaseChange₃ φ1 φ1') (h2 : IsCuspidalBaseChange₃ φ2 φ2')
    (he : ∀ᶠ w in cofinite, ∀ a b, RamanujanSelberg.Sat w φ1' a → RamanujanSelberg.Sat w φ2' b → a = b) : ArtinGalois.Aut.SatakeSpan φ1 = ArtinGalois.Aut.SatakeSpan φ2 := by
  subst hK
  have key : ∀ᶠ w in cofinite, ∀ a b, RamanujanSelberg.Sat w φ1 a → RamanujanSelberg.Sat w φ2 b → a = b := by
    filter_upwards [he, h1.2.2.2.2, h2.2.2.2.2] with w hw e1 e2 a b ha hb
    have d : LiesOverWithResidueDegree w w 1 := ⟨liesOver_self w, (pow_one _).symm⟩
    have r1 := e1 w 1 a d ha
    have r2 := e2 w 1 b d hb
    simp only [pow_one, Multiset.map_id'] at r1 r2
    exact hw a b r1 r2
  simp only [ArtinGalois.Aut.SatakeSpan]
  congr 1
  ext ψ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hc, hψ⟩
    refine ⟨h2.2.2.1, hc, ?_⟩
    filter_upwards [hψ, key, h1.2.2.1] with w hw hk hs b hb
    obtain ⟨a, ha⟩ := hs
    obtain rfl := hk a b ha hb
    exact hw a ha
  · rintro ⟨-, hc, hψ⟩
    refine ⟨h1.2.2.1, hc, ?_⟩
    filter_upwards [hψ, key, h2.2.2.1] with w hw hk hs a ha
    obtain ⟨b, hb⟩ := hs
    obtain rfl := hk a b ha hb
    exact hw a hb

theorem q_ne (w : RamanujanSelberg.Pl D.K) : ((Real.sqrt (RamanujanSelberg.q w) : ℝ) : ℂ) ≠ 0 := by
  have : 0 < RamanujanSelberg.q w := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 this)

theorem sat_eq {n : ℕ} {χ : Arith D} {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hc : IsAlmostSphericalCuspForm φ) (hc' : IsAlmostSphericalCuspForm φ')
    (h : EvF n χ φ f) (h' : EvF n χ φ' f) :
    ∀ᶠ w in cofinite, ∀ a b, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' b → a = b := by
  have hfin : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}.Finite := ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.union (by
    unfold Datum.AuxiliaryPlaceSet₂
    split_ifs
    · exact Set.finite_empty
    · exact Set.finite_range _))
  filter_upwards [hfin.eventually_cofinite_notMem] with w hw a b ha hb
  refine ArtinGaloisProofs.DescentRationality.eq_of_esymm ((ArtinGaloisProofs.DescentRationality.sat_card ha).trans (ArtinGaloisProofs.DescentRationality.sat_card hb).symm) fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Multiset.esymm]
  rw [ArtinGaloisProofs.DescentRationality.sat_card ha] at hj
  have e1 := h.2 ⟨w, hw⟩ j a hj0 hj ⟨φ, ArtinGaloisProofs.DescentRationality.self_mem_span_of_cuspidal hc, ne_zero_of_cuspidal hc, ha⟩
  have e2 := h'.2 ⟨w, hw⟩ j b hj0 hj ⟨φ', ArtinGaloisProofs.DescentRationality.self_mem_span_of_cuspidal hc', ne_zero_of_cuspidal hc', hb⟩
  exact mul_left_cancel₀ (pow_ne_zero _ (q_ne w)) (B.iC.symm.injective (e1.symm.trans e2))

theorem eigensystem_eq_of_span_eq {n : ℕ} {χ : Arith D} {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} {f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hs : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (hF : IsForm n χ φ) (h : EvF n χ φ f) (h' : EvF n χ φ' f') : f = f' := by
  refine ArtinGaloisProofs.f6_kt3.heckeAlgebra_ringHom_ext₂ f f' (ArtinGaloisProofs.ComplexRankBound.characterEvaluation_unique₂ χ h.1 h'.1) fun w i h0 hi => ?_
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hF w
  rw [h.2 w i a h0 hi ha, h'.2 w i a h0 hi (by unfold HasSatakeParameters₂ at ha ⊢; rwa [← hs])]

theorem isLim_unique {y y' : bT D c →+* Ql B.p} {f f' : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (h : IsLim y f) (h' : IsLim y' f')
    (e : ∀ᶠ n in NatHyperfilter₂, f n = f' n) : y = y' := by
  refine RingHom.ext fun t => ?_
  exact tendsto_nhds_unique (h t) ((h' t).congr' (e.mono fun n hn => (DFunLike.congr_fun hn (t n)).symm))

theorem exists_finOrder_char_iwasawa_ne_zero {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {O L : Type} [CommRing O] [Field L] [IsAlgClosed L] [CharZero L] (i0 : O →+* L) (hi : Function.Injective i0)
    {s : ArtinSoluble.Iwasawa O G} (hs : s ≠ 0) :
    ∃ (U : OpenSubgroup G) (ψ : G →* Lˣ) (hψ : ∀ g ∈ U, ψ g = 1),
      IsOfFinOrder ψ ∧ ArtinSoluble.Iwasawa.evalLevel i0 ψ U hψ (ArtinSoluble.Iwasawa.proj U s) ≠ 0 := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ArtinSoluble.Iwasawa.proj U s ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hs (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  let Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  let v : Q → ((Q →* Lˣ) →* L) := fun q => (Units.coeHom L).comp (MonoidHom.eval q)
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : L) := NeZero.charZero
  have hv : Function.Injective v := fun q r hqr => by
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q L
      (a := q / r) (by simpa [div_eq_one] using hne)
    exact hφ (by rw [_root_.map_div, div_eq_one]; exact Units.ext (DFunLike.congr_fun hqr φ))
  have li := (linearIndependent_monoidHom (Q →* Lˣ) L).comp v hv
  set x := ArtinSoluble.Iwasawa.proj U s with hx
  obtain ⟨φ, hφ⟩ : ∃ φ : Q →* Lˣ, (x.coeff.sum fun q a => i0 a * v q φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : x.coeff.mapRange i0 i0.map_zero = 0 := by
      refine linearIndependent_iff.1 li _ ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      funext φ
      simpa [Finsupp.sum, Finset.sum_apply] using hc φ
    refine hU (MonoidAlgebra.coeff_injective ?_)
    ext q
    refine hi ?_
    simpa using DFunLike.congr_fun h0 q
  refine ⟨U, φ.comp (QuotientGroup.mk' U.toSubgroup), fun g hg => ?_,
    isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card Q, Nat.card_pos, MonoidHom.ext fun g => ?_⟩, ?_⟩
  · show φ (g : Q) = 1
    rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]
  · show φ (g : Q) ^ Nat.card Q = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  · rw [← hx]
    refine fun he => hφ (Eq.trans ?_ he)
    have : x = x.coeff.sum fun q a => MonoidAlgebra.single q a := (MonoidAlgebra.sum_coeff_single x).symm
    conv_rhs => rw [this]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl

theorem fin_comp {G H M : Type} [Monoid G] [Monoid H] [CommMonoid M] (ψ : G →* M) (h : IsOfFinOrder ψ) (j : H →* G) :
    IsOfFinOrder (ψ.comp j) := by
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, MonoidHom.ext fun g => DFunLike.congr_fun e (j g)⟩

theorem prod_val {G H M : Type} [Monoid G] [Monoid H] [CommMonoid M] (ψ : G × H →* M) (g : G × H) :
    ψ g = ψ.comp (MonoidHom.inl G H) g.1 * ψ.comp (MonoidHom.inr G H) g.2 := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul]
  simp

set_option maxHeartbeats 800000 in
theorem char_ex (hS : WeightRingProperties) {s : WeightDiamondIwasawaAlgebra D c} (hs : s ≠ 0) :
    ∃ (χ : Arith D) (e : WeightDiamondIwasawaAlgebra D c →+* Ql B.p), IsOfFinOrder χ.μ ∧ EvSr χ e ∧ e s ≠ 0 := by
  have hz := (ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D).1
  have hc : CompactSpace (WeightGroup D) := hz.compactSpace
  have ht : IsTopologicalGroup (WeightGroup D) := hz.isTopologicalGroup
  obtain ⟨U, ψ, hψ, fin, hne⟩ := exists_finOrder_char_iwasawa_ne_zero (G := WeightGroup D × Dg D) (Oof B c.Ep).subtype Subtype.val_injective hs
  obtain ⟨χ, hμ, hδ, -⟩ := (hS B D c).2.2.2.1 _ _ (fin_comp ψ fin (MonoidHom.inl _ _))
    (fin_comp ψ fin (MonoidHom.inr _ _))
  refine ⟨χ, (ArtinSoluble.Iwasawa.evalLevel (Oof B c.Ep).subtype ψ U hψ).comp (ArtinSoluble.Iwasawa.proj U).toRingHom,
    hμ ▸ fin_comp ψ fin _, ⟨fun o => ?_, fun g => ?_, fun k => ⟨U, fun z hz => ?_⟩⟩, hne⟩
  · change ArtinSoluble.Iwasawa.evalLevel _ ψ U hψ (ArtinSoluble.Iwasawa.proj U (algebraMap c.O _ o)) = _
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single, map_one, Units.val_one, mul_one]
    rfl
  · change ArtinSoluble.Iwasawa.evalLevel _ ψ U hψ (ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of c.O g)) = _
    rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul, hμ, hδ]
    exact (congrArg Units.val (prod_val ψ g)).trans (Units.val_mul _ _)
  · change ‖ArtinSoluble.Iwasawa.evalLevel _ ψ U hψ (ArtinSoluble.Iwasawa.proj U z)‖ ≤ _
    rw [hz, map_zero, norm_zero]
    positivity

end ArtinGaloisProofs.F9_two
