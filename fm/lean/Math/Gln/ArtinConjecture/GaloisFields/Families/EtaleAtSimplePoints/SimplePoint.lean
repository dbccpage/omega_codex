import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.EtaleAlongSection
import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.GoingDown
import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.NormalBases
import Gln.ArtinConjecture.GaloisFields.Families.RankConstancy.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem core (hC : C.FamilyComplexHypotheses) (hfin : HeckeSupportFiniteOverBase) (het : SeparableResidueExtEtaleLift) (hred : EtaleBaseChangeReduced) (hdesc : EtaleDescentAlongEtale) (huni : EtaleOverNormalUnibranch)
    (hud : UnobstructedDescends) (hF : OccurringPointsClosed) (h62 : SimplePointLifting)
    (b : Bse D c) (L : Type) [Field L] [CharZero L] (y : b.X C →+* L) (hs : C.Simple D.β (b.pt C y))
    (hyp : C.IsUnobstructed₂ D.β (b.pt C y) ∨ ∃ Q ∈ minimalPrimes (b.X C), Q ≤ RingHom.ker y ∧
      Function.Injective ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C)))) :
    ∃ g : b.X C, y g ≠ 0 ∧ Algebra.Etale b.A (Localization.Away g) ∧
      ∀ (L' : Type) [Field L'] (y' : b.X C →+* L'), y' g ≠ 0 →
        C.Simple D.β (b.pt C y') ∧ (C.IsUnobstructed₂ D.β (b.pt C y) → C.IsUnobstructed₂ D.β (b.pt C y')) := by
  classical
  obtain ⟨hNo, hDo, hIC⟩ := base_normal b
  haveI : Module.Finite b.A (b.X C) := hfin B D c H C hC b
  haveI hXr : IsReduced (b.X C) := X_reduced C b
  haveI h𝔮 : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨ι, hι⟩ := res_lift (RingHom.ker y) y (fun _ => RingHom.mem_ker)
  letI := Localization.AtPrime.algebraOfLiesOver ((RingHom.ker y).under b.A) (RingHom.ker y)
  haveI : CharZero (RingHom.ker y).ResidueField :=
    ⟨fun m n h => by have := congrArg ι h; simpa using this⟩
  haveI : CharZero ((RingHom.ker y).under b.A).ResidueField :=
    ⟨fun m n h => by
      have := congrArg (algebraMap ((RingHom.ker y).under b.A).ResidueField (RingHom.ker y).ResidueField) h
      simpa using this⟩
  have htow : ∀ a : b.A, algebraMap ((RingHom.ker y).under b.A).ResidueField (RingHom.ker y).ResidueField
      (algebraMap b.A _ a) = algebraMap (b.X C) (RingHom.ker y).ResidueField (algebraMap b.A (b.X C) a) := by
    intro a; rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  set res := algebraMap (b.X C) (RingHom.ker y).ResidueField with hres
  obtain ⟨A1, _, _, _, ρ1, hgen, hρ1⟩ := het b.A ((RingHom.ker y).under b.A) (RingHom.ker y).ResidueField
  haveI : (RingHom.ker ρ1).IsPrime := RingHom.ker_isPrime ρ1
  obtain ⟨j0, hj0⟩ := res_lift (RingHom.ker ρ1) ρ1 (fun _ => RingHom.mem_ker)
  have hj0s : Function.Surjective j0 := by
    intro z
    obtain ⟨a, a', ha', rfl⟩ := hgen z
    refine ⟨algebraMap A1 _ a / algebraMap A1 _ a', ?_⟩
    rw [map_div₀, ← RingHom.comp_apply j0, ← RingHom.comp_apply j0, hj0]
  let J := RingEquiv.ofBijective j0 ⟨j0.injective, hj0s⟩
  have hJ : ∀ z, J z = j0 z := fun _ => rfl
  set y1 : bT D c →+* (RingHom.ker ρ1).ResidueField := (J.symm : _ →+* _).comp (b.pt C res) with hy1
  have hpty : b.pt C y = ι.comp (b.pt C res) := by rw [← pt_comp, hι]
  have hsimp1 : C.Simple D.β y1 := by
    rw [hy1, simple_comp C hC]
    rw [hpty, simple_comp C hC] at hs
    exact hs
  set s1 : bS D c →+* A1 := (algebraMap b.A A1).comp b.s with hs1
  have hcomp : y1.comp (levelwiseAlgebraMap D c) = (algebraMap A1 (RingHom.ker ρ1).ResidueField).comp s1 := by
    refine RingHom.ext fun s => J.injective ?_
    simp only [RingHom.comp_apply, hy1, hs1]
    rw [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, hJ, ← RingHom.comp_apply j0, hj0,
      ← RingHom.comp_apply ρ1, hρ1, RingHom.comp_apply, htow]
    show res (Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl (levelwiseAlgebraMap D c s))) = _
    rw [mk_incl_levelwiseAlgebraMap_eq]
  obtain ⟨A2, _, _, _, ρ2, hρ2, r, I, hI, θ, e, hr, hθS, hθy, hesum, hab, hc⟩ :=
    h62 B D c H C hC A1 s1 (RingHom.ker ρ1) y1 hcomp hsimp1
  have hb : ∀ (K : Type) [Field K] (yt : bT D c →+* K) (yb : A2 →+* K),
      yt.comp (levelwiseAlgebraMap D c) = yb.comp ((algebraMap A1 A2).comp s1) →
      (e.map fun p => yb p.2 * yt p.1).sum ≠ 0 →
      (C.OccursInDegree D.β yt ↔ PointFactorsThroughQuotient θ yt yb) ∧ (PointFactorsThroughQuotient θ yt yb → C.Simple D.β yt) := by
    obtain ⟨rD, dD, f, g, -, -, -, -, -, -, -, -, -, hlast⟩ := hab
    intro K _ yt yb h1 h2
    have := (hlast 0).2 K yt yb h1 h2
    exact ⟨this.1, fun hf => (this.2 hf).1⟩
  letI : Algebra b.A A2 := ((algebraMap A1 A2).comp (algebraMap b.A A1)).toAlgebra
  haveI : IsScalarTower b.A A1 A2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale b.A A2 := Algebra.Etale.comp b.A A1 A2
  haveI : (RingHom.ker ρ2).IsPrime := RingHom.ker_isPrime ρ2
  obtain ⟨h2, hh2, hdom⟩ := huni b.A A2 (RingHom.ker ρ2)
  have hh2' : IsUnit (ρ2 h2) := isUnit_iff_ne_zero.2 fun h => hh2 (RingHom.mem_ker.2 h)
  have hAB : ∀ a : b.A, algebraMap b.A (Localization.Away h2) a =
      algebraMap A2 (Localization.Away h2) (algebraMap A1 A2 (algebraMap b.A A1 a)) := fun a =>
    IsScalarTower.algebraMap_apply b.A A2 (Localization.Away h2) a
  haveI : IsDomain (Localization.Away h2) := hdom
  set f2 : A2 →+* Localization.Away h2 := algebraMap A2 (Localization.Away h2) with hf2
  set s2 : bS D c →+* A2 := (algebraMap A1 A2).comp s1 with hyp485
  have hs2 : ∀ s, f2 (s2 s) = algebraMap b.A (Localization.Away h2) (b.s s) := fun s => (hAB (b.s s)).symm
  have hbHB : SimplePointSectionHypotheses C θ e s2 := fun K _ yt yb h1 h2 => hb K yt yb h1 h2
  have hU1 : C.IsUnobstructed₂ D.β (b.pt C y) → C.IsUnobstructed₂ D.β y1 := by
    intro hU
    have h0 : C.IsUnobstructed₂ D.β (b.pt C res) := hud B D c H C hC _ _ ι (b.pt C res) (hpty ▸ hU)
    exact unobstructed_comp_fieldHom C (J.symm : (RingHom.ker y).ResidueField →+* (RingHom.ker ρ1).ResidueField) (b.pt C res) D.β hC h0
  have hkey : ∀ a : b.A, ρ2 (algebraMap b.A A2 a) = J.symm (res (algebraMap b.A (b.X C) a)) := by
    intro a
    apply J.injective
    rw [RingEquiv.apply_symm_apply, hJ]
    show j0 (ρ2 (algebraMap A1 A2 (algebraMap b.A A1 a))) = _
    rw [← RingHom.comp_apply ρ2, hρ2, ← RingHom.comp_apply j0, hj0, ← RingHom.comp_apply ρ1, hρ1,
      RingHom.comp_apply, htow]
  set ρ2' : Localization.Away h2 →+* (RingHom.ker ρ1).ResidueField := IsLocalization.Away.lift h2 hh2' with hρ2'def
  have hρ2' : ∀ a, ρ2' (f2 a) = ρ2 a := fun a => IsLocalization.lift_eq _ _
  obtain ⟨Φ, hΦl, hΦr⟩ := phi_exists ρ2' ((J.symm : (RingHom.ker y).ResidueField →+* (RingHom.ker ρ1).ResidueField).comp res) (fun a => by
    rw [IsScalarTower.algebraMap_apply b.A A2 (Localization.Away h2), hρ2', hkey]; rfl)
  have hlift : ∀ t, Ideal.Quotient.lift I ρ2 (fun _ ha => RingHom.mem_ker.mp (hI ha)) (θ t) =
      J.symm (res (Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl t))) := fun t => congrArg (fun f => f t) hθy
  have hΦE : Φ (Eel C b f2 e) = 1 := by
    rw [Eel, map_list_sum, List.map_map, ← map_one (Ideal.Quotient.lift I ρ2 (fun _ ha => RingHom.mem_ker.mp (hI ha))),
      ← hesum, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, map_mul, Ideal.Quotient.lift_mk]
    rw [hlift]
    congr 1
    · exact (hΦl (f2 p.2)).trans (hρ2' p.2)
    · exact hΦr _
  haveI h𝔔 : (RingHom.ker Φ).IsPrime := RingHom.ker_isPrime Φ
  have hEne : Eel C b f2 e ∉ RingHom.ker Φ := by
    rw [RingHom.mem_ker, hΦE]; exact one_ne_zero
  have hyz : ∀ x, y x = 0 ↔ Algebra.TensorProduct.includeRight (R := b.A) (A := Localization.Away h2) x ∈ RingHom.ker Φ := by
    intro x
    have e1 : ι (res x) = y x := congrArg (fun f => f x) hι
    rw [RingHom.mem_ker, hΦr, ← e1, map_eq_zero_iff _ ι.injective]
    exact (map_eq_zero_iff _ (J.symm : (RingHom.ker y).ResidueField →+* (RingHom.ker ρ1).ResidueField).injective).symm
  have hI0 : ∀ x ∈ I, f2 x = 0 := by
    rcases hyp with hU | ⟨Q, hQmin, hQy, hQinj⟩
    · obtain ⟨hIb, -⟩ := hc (hU1 hU)
      intro x hx
      rw [hIb, Ideal.mem_bot] at hx
      rw [hx, map_zero]
    · haveI : Q.IsPrime := Ideal.minimalPrimes_isPrime hQmin
      intro x hx
      refine I0_dom Q (fun a ha => hQinj ?_) Φ (fun r hr => ?_) (Eel C b f2 e) hEne (f2 x) (fun P hP hEP => ?_)
      · show Ideal.Quotient.mk Q (algebraMap b.A (b.X C) a) = Ideal.Quotient.mk Q (algebraMap b.A (b.X C) 0)
        rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact ha
      · exact (hyz r).1 (hQy hr)
      · obtain ⟨K, _, z, hz⟩ := exists_field_point_ker_eq_prime P hP
        obtain ⟨ψ, hψ1, -, -⟩ := pt_fac hC hF hs2 hbHB K z (fun h => hEP ((hz _).1 h))
        have h1 := hψ1 x
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero] at h1
        exact (hz _).1 h1.symm
  obtain ⟨Θb, hΘb⟩ := theta_exists hC hF hI0 hθS hs2 hesum hbHB
  haveI : IsReduced (Localization.Away h2 ⊗[b.A] b.X C) := hred b.A (Localization.Away h2) (b.X C) hXr
  have hEt : Algebra.Etale (Localization.Away h2) (Localization.Away (Eel C b f2 e)) :=
    sect_et hC hF hs2 hbHB hI0 hesum Θb hΘb
  haveI := hNo
  obtain ⟨g1, hg1, hyp411⟩ := hdesc b.A (Localization.Away h2) (b.X C) (RingHom.ker Φ) ⟨_, hEne, hEt⟩
  obtain ⟨g2, hg2, hyp413⟩ := nbhd (Eel C b f2 e) (RingHom.ker Φ) hEne
  haveI := hyp411
  refine ⟨g1 * g2, ?_, away_mul_etale g1 g2, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (fun h => hg1 ((hyz g1).1 h)) (fun h => hg2 ((hyz g2).1 h))
  intro L' _ y' hy'
  have hy2 : y' g2 ≠ 0 := fun h => hy' (by rw [map_mul, h, mul_zero])
  haveI : (RingHom.ker y').IsPrime := RingHom.ker_isPrime y'
  obtain ⟨P, hP, hEP, hPr⟩ := hyp413 (RingHom.ker y') inferInstance (fun h => hy2 (RingHom.mem_ker.1 h))
  obtain ⟨K, _, z, hz⟩ := exists_field_point_ker_eq_prime P hP
  obtain ⟨ψ, -, hψ2, hsim⟩ := pt_fac hC hF hs2 hbHB K z (fun h => hEP ((hz _).1 h))
  set zr : b.X C →+* K := z.comp (Algebra.TensorProduct.includeRight).toRingHom with hzr
  obtain ⟨ι', hι'⟩ := res_lift (RingHom.ker y') y' (fun _ => RingHom.mem_ker)
  obtain ⟨κ, hκ⟩ := res_lift (RingHom.ker y') zr (fun x => by
    rw [← hPr x]
    exact (hz _).symm)
  have hpy' : b.pt C y' = ι'.comp (b.pt C (algebraMap (b.X C) (RingHom.ker y').ResidueField)) := by
    rw [← pt_comp, hι']
  have hpz : b.pt C zr = κ.comp (b.pt C (algebraMap (b.X C) (RingHom.ker y').ResidueField)) := by
    rw [← pt_comp, hκ]
  refine ⟨?_, fun hU => ?_⟩
  · rw [hpy', simple_comp C hC]
    rw [hpz, simple_comp C hC] at hsim
    exact hsim
  · have h1 : C.IsUnobstructed₂ D.β (b.pt C zr) := by
      rw [← hψ2]; exact (hc (hU1 hU)).2 K ψ
    rw [hpz] at h1
    rw [hpy']
    exact unobstructed_comp_fieldHom C ι' _ D.β hC (hud B D c H C hC _ _ κ _ h1)

end ArtinGaloisProofs.f6_63v
