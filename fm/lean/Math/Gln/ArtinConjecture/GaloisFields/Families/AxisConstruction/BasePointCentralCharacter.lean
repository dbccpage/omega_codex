import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.InducedDeterminant
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.FrobeniusPolynomial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeDegreeSteps
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterResidue
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem evSr_x0 [CanP] {B : Base} (hS : WeightRingProperties) {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) : EvSr 𝓕.χ0 (𝓕.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) := by
  obtain ⟨-, ⟨l, lsurj, hls⟩, hev, -⟩ := hS B D c
  obtain ⟨g, hg, -⟩ := (hev 𝓕.χ0).1
  have e : 𝓕.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) = g := by
    refine RingHom.ext fun z => ?_
    obtain ⟨s, rfl⟩ := lsurj z
    have hs : IsLimS D c s (l s) := (hls s (l s)).2 rfl
    show 𝓕.x0 (algebraMap _ _ (l s)) = g (l s)
    rw [← 𝓕.compat s _ hs]
    exact ArtinGaloisProofs.AnchorFamilyExistence.limit_levelwiseAlgebraMap hS 𝓕.anc.2.2.1 𝓕.hx0.1.2 hg hs
  rw [e]
  exact hg

theorem frob_near {K : Fld} [NumberField K] (U : Subgroup AbsGaloisRat) [U.Normal] (hU : IsOpen (U : Set AbsGaloisRat))
    (hle : U ≤ Gal K) {s : AbsGaloisRat} (hs : s ∈ Gal K) {Q : RamanujanSelberg.Pl K → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ (w : RamanujanSelberg.Pl K) (P : Ideal Zb) (f : AbsGaloisRat), Q w ∧ Lies P w ∧ IsFrob K P f ∧ s⁻¹ * f⁻¹ ∈ U := by
  have hUc : IsClosed (U : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen U hU
  let E : Fld := IntermediateField.fixedField U
  have hE : Gal E = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, hUc⟩
  have hfd : FiniteDimensional ℚ E := (InfiniteGalois.isOpen_iff_finite E).1 (by
    show IsOpen ((Gal E : Subgroup AbsGaloisRat) : Set AbsGaloisRat)
    rw [hE]; exact hU)
  have : NumberField E := { to_finiteDimensional := hfd }
  have hKE : K ≤ E := by
    intro x hx g
    exact (IntermediateField.mem_fixingSubgroup_iff K g.1).1 (hle g.2) x hx
  obtain ⟨Bs, hB⟩ := ArtinGaloisProofs.b1_b91.ev_off hQ
  obtain ⟨P, hP, hoff, -, f, hf, hd⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ K E inferInstance
    ⟨hKE, fun g _ h hh => by change h ∈ Gal E at hh; change g * h * g⁻¹ ∈ Gal E; rw [hE] at hh ⊢; exact Subgroup.Normal.conj_mem inferInstance h hh g⟩ s⁻¹ (inv_mem hs)
    (Bs.filter Nat.Prime) fun q hq => (Finset.mem_filter.1 hq).2
  refine ⟨TotallyRealModularity.pl K P hP, P, f, hB P hP fun q hq hqp => hoff q (Finset.mem_filter.2 ⟨hq, hqp⟩), ⟨hP, rfl⟩, hf, ?_⟩
  have hd' : f⁻¹ * s⁻¹ ∈ U := by
    have h : f⁻¹ * s⁻¹ ∈ Gal E := hd
    rwa [hE] at h
  have := (inferInstance : U.Normal).conj_mem _ hd' s⁻¹
  simpa [mul_assoc] using this

theorem main [CanP] (hup : Up) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (h101 : TwistedFormsAreAnchors) (h8b : CentralCharacterStatement)
    {B : Base} {D : Datum B} (A : F0 D) {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p)
    (hφ : A.IsPi 1 φ0) {𝔊 : Loci D c} (hcan : Canon 𝔊) (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    {ζ : FamilyThroughAnchor.GaloisSubgroupOfK D →* 𝓕.TTˣ} (hζ : 𝓕.IsCen ζ) {s : AbsGaloisRat} (h : FamilyThroughAnchor.GaloisSubgroupOfK D) (hh : h.1 = ArtinSoluble.ofAbsGaloisRat B.p s) :
    𝓕.IsInMaximalIdeal ((ζ h : 𝓕.TT) - (A.ω s : 𝓕.TT) ^ B.b) := by
  obtain ⟨H, C, rfl, h0c, -⟩ := hup.spec B D c 𝔊 hD hcan
  obtain ⟨-, -, -, -, hgood, -, -, hloc, hext, -, hnorm, -, hplim, -⟩ := (hF B D c H C hcan h0c).2 φ0 𝓕
  have : IsLocalRing 𝓕.TT := hloc
  obtain ⟨x, hx, -⟩ := hext (Ql B.p) 𝓕.x0 hgood
  have hπ : x.comp 𝓕.πT = 𝓕.x0.comp 𝓕.π := by
    show x.comp ((algebraMap 𝓕.A 𝓕.TT).comp 𝓕.π) = _
    rw [← RingHom.comp_assoc, hx]
  have hCl : 𝓕.Cl 𝓕.χ0 x := by
    refine ⟨?_, 𝓕.anc.2.2.1, ?_⟩
    · show C.Good (x.comp 𝓕.πT)
      rw [hπ]; exact hgood
    · show EvSr 𝓕.χ0 (x.comp ((algebraMap 𝓕.A 𝓕.TT).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)))
      rw [← RingHom.comp_assoc, hx]
      exact evSr_x0 hS 𝓕
  have hAp : 𝓕.Appr 𝓕.χ0 x fun _ => φ0 :=
    ⟨hCl, by rw [hπ]; exact 𝓕.hx0.1.2, Eventually.of_forall fun _ => 𝓕.anc.1⟩
  have hsK : s ∈ Gal D.K := by
    have h' : ArtinSoluble.toAbsoluteGalois B.p h.1 ∈ Gal D.K := h.2
    rwa [hh, ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat] at h'
  obtain ⟨U, hU⟩ := hζ.1 1
  have hV : (Subtype.val '' (U : Set (FamilyThroughAnchor.GaloisSubgroupOfK D)) : Set (ArtinSoluble.𝔾 B.p)) ∈ 𝓝 (1 : ArtinSoluble.𝔾 B.p) :=
    ((ArtinSoluble.LimitField.ofField B.p D.K).isOpen.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, one_mem _, rfl⟩
  obtain ⟨M, hM⟩ := ArtinSoluble.GaloisSeq.exists_field_subset hV
  have hopen : IsOpen ((Gal D.K ⊓ Gal A.Mt : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
    have := A.finiteDimensional_Mt
    exact (IntermediateField.fixingSubgroup_isOpen D.K).inter (IntermediateField.fixingSubgroup_isOpen A.Mt)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen (one_mem _)
  have hev : ∀ n, ∀ᶠ v : RamanujanSelberg.Pl D.K in cofinite, (B.p : 𝓞 D.K) ∉ v.asIdeal ∧ ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) v := by
    intro n
    have hRn : (D.AuxiliaryPlaceSet₂ n).Finite := by
      unfold Datum.AuxiliaryPlaceSet₂; split_ifs
      · exact Set.finite_empty
      · exact Set.finite_range _
    exact (ArtinGaloisProofs.DescentMatchAlmostAll.off_p B D.K).and (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.union hRn)).compl_mem_cofinite
  have key : ∀ n, ∃ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat), ((B.p : 𝓞 D.K) ∉ w.asIdeal ∧
      ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) ∧ Lies P w ∧ IsFrob D.K P f ∧ s⁻¹ * f⁻¹ ∈ M.U n ⊓ N.toSubgroup := fun n =>
    frob_near (M.U n ⊓ N.toSubgroup) ((M.isOpen n).inter N.isOpen)
      (fun g hg => (hN hg.2).1) hsK (hev n)
  choose w P f hw hP hf hlev using key
  have hoff : Off D w := Eventually.of_forall fun n => (hw n).2
  let r : ArtinSoluble.𝔾 B.p := ArtinSoluble.ofSeq B.p fun n => (f n)⁻¹
  have hr : h.1⁻¹ * r ∈ M.field := by
    rw [hh, show ArtinSoluble.ofAbsGaloisRat B.p s = ArtinSoluble.ofSeq B.p (fun _ => s) from rfl, ← map_inv, ← map_mul,
      ArtinSoluble.GaloisSeq.ofSeq_mem_field]
    exact Eventually.of_forall fun n => (hlev n).1
  obtain ⟨v, hv, hvr⟩ := hM hr
  have hg : (h * v).1 = r := by
    show h.1 * v.1 = r
    rw [hvr, mul_inv_cancel_left]
  have hb := ((h8b B D c C.loci φ0 𝓕).2 ζ hζ).1 w P f (h * v) hoff (fun n => ⟨hP n, hf n⟩) hg
  obtain ⟨a, ha, hlim⟩ := hplim 𝓕.χ0 x _ w hAp hoff
  obtain ⟨-, polarization_condition, -⟩ := h101 B D A 1 φ0 hD hS0 IsOfFinOrder.one hφ
  have hω : ∀ n, A.ω (f n)⁻¹ = A.ω s := fun n => by
    have hm := hN (hlev n).2
    have e := A.ωmul s (mem_gal_base_of_mem_gal₂ hsK) (s⁻¹ * (f n)⁻¹) (mem_gal_base_of_mem_gal₂ hm.1)
    rw [mul_inv_cancel_left, ((A.hMt _).1 hm.2).2.2, mul_one] at e
    exact e
  have hdet : ∀ᶠ n in NatHyperfilter₂, ‖(-1) ^ D.N * (hp B (a n)).coeff D.N - (A.ω s : Ql B.p) ^ B.b‖ < 1 :=
    ha.mono fun n hn => by
      rw [polarization_condition (w n) (P n) (f n) (a n) (hw n).1 (hP n) (hf n) hn, F0.Pol, ArtinGaloisProofs.DescentMatchAlmostAll.coeff_charpolyRev_card,
        ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨B.p, rfl⟩, one_mul, ← hω n]
      exact det_near A (inv_mem (hf n).1)
  have hclose : ∀ᶠ n in NatHyperfilter₂, ‖x (ζ (h * v) : 𝓕.TT) - (-1) ^ D.N * (hp B (a n)).coeff D.N‖ < 1 := by
    have ht := ((hlim D.N).const_mul ((-1 : Ql B.p) ^ D.N))
    rw [Polynomial.coeff_map, ← map_one x, ← map_neg, ← map_pow, ← map_mul, ← hb, map_pow, map_neg, map_one] at ht
    exact ((Metric.tendsto_nhds.1 ht) 1 one_pos).mono fun n hn => by rwa [dist_eq_norm, norm_sub_rev] at hn
  obtain ⟨n, h1, h2⟩ := (hdet.and hclose).exists
  have hgv : ‖x (ζ (h * v) : 𝓕.TT) - (A.ω s : Ql B.p) ^ B.b‖ < 1 := by
    simpa using add_lt_one h2 h1
  have hv1 : ‖x ((ζ v : 𝓕.TT) - 1)‖ < 1 := by
    refine ((hnorm 𝓕.χ0 x _ hCl).2).1 ?_
    have h' : (ζ v : 𝓕.TT) - 1 ∈ IsLocalRing.maximalIdeal 𝓕.TT := by
      refine (Ideal.span_le.2 fun z hz => ?_) (pow_one (Ideal.span {a | 𝓕.IsInMaximalIdeal a}) ▸ hU v hv)
      exact (IsLocalRing.mem_maximalIdeal z).2 hz
    exact (IsLocalRing.mem_maximalIdeal _).1 h'
  refine ((hnorm 𝓕.χ0 x _ hCl).2).2 ?_
  have h4 : ‖-(x (ζ h : 𝓕.TT) * x ((ζ v : 𝓕.TT) - 1))‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hnorm 𝓕.χ0 x _ hCl).1).trans_lt hv1
  have e : x ((ζ h : 𝓕.TT) - (A.ω s : 𝓕.TT) ^ B.b) =
      (x (ζ (h * v) : 𝓕.TT) - (A.ω s : Ql B.p) ^ B.b) + -(x (ζ h : 𝓕.TT) * x ((ζ v : 𝓕.TT) - 1)) := by
    simp only [map_mul, Units.val_mul, map_sub, map_pow, map_intCast, map_one]
    ring
  rw [e]
  exact add_lt_one hgv h4

end ArtinGaloisProofs.CentralCharacterResidue

theorem ArtinGalois.Fam.F10_one.zeta_holds : ArtinGalois.Fam.F10_one.Zeta := by
  unfold ArtinGalois.Fam.F10_one.Zeta
  intro _ hup _ _ hS hF _ h101 h8b B D A c φ0 hseed _ 𝔊 hcan 𝓕 _ ζ hζ s h hh
  exact ArtinGaloisProofs.CentralCharacterResidue.main hup hS hF h101 h8b A hseed.1 hseed.2.1 hseed.2.2.2 hcan 𝓕 hζ h hh
