import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.FormalSmoothness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.RestrictionOfScalars
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.TensorBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
set_option autoImplicit false
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.KisinCrystallineQuotient
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

set_option maxHeartbeats 800000 in
theorem crysArt (E : Cf p) (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (hA : ArtinGalois.Loc.IsPadicPlace p k P)
    (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R) (cr : ArtinGalois.Loc.CrysRing E k P h R ρ I) :
    ArtinGalois.Loc.IsCrystallineArtinianQuotients E (R.R ⧸ I) k P (push (Ideal.Quotient.mk I) ρ) := by
  classical
  intro A _ _ _ f hf j hj
  let F : R.R →+* A := f.comp (Ideal.Quotient.mk I)
  have hF : ∀ o : OE E, F (algebraMap _ R.R o) = algebraMap E A (oE E o) := fun o => hf o
  have hIF : ∀ r ∈ I, F r = 0 := fun r hr => by
    change f (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  obtain ⟨C0, d, v, vC, zC, FR, span, nil⟩ := fin_img cr.fd F hF
  have zC0 : ∀ z : ℤ_[p], algebraMap E A (zE E z) ∈ C0 := fun z => by
    rw [← oE_zO_eq_zE, ← hF]; exact FR _
  let zc : ℤ_[p] →+* C0 := ((algebraMap E A).comp (zE E)).codRestrict C0 zC0
  let _ : Algebra ℤ_[p] C0 := zc.toAlgebra
  have smC : ∀ (z : ℤ_[p]) (x : C0), ((z • x : C0) : A) = algebraMap E A (zE E z) * x := fun _ _ => rfl
  have fin : Module.Finite ℤ_[p] C0 := by
    refine ⟨⟨Finset.univ.image fun i => (⟨v i, vC i⟩ : C0), eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨z, hz⟩ := zC x x.2
    have : x = ∑ i, z i • (⟨v i, vC i⟩ : C0) := Subtype.ext (by
      rw [hz]; simp only [AddSubmonoidClass.coe_finsetSum, smC])
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have tf : Module.IsTorsionFree ℤ_[p] C0 := .of_smul_eq_zero fun z x hzx => by
    refine or_iff_not_imp_left.2 fun z0 => Subtype.ext ?_
    have hu : IsUnit (algebraMap E A (zE E z)) := by
      refine (IsUnit.mk0 _ ?_).map _
      intro h0
      apply z0
      have := congrArg (fun y : E => (y : Ql p)) h0
      simp only [coe_zE_eq_algebraMap, ZeroMemClass.coe_zero] at this
      exact (FaithfulSMul.algebraMap_injective ℤ_[p] (Ql p)) (by simpa using this)
    have := congrArg Subtype.val hzx
    rw [smC, ZeroMemClass.coe_zero, hu.mul_right_eq_zero] at this
    exact this
  have free : Module.Free ℤ_[p] C0 := Module.free_of_finite_type_torsion_free'
  have hFF : BreuilKisin.FF p C0 := ⟨fin, free⟩
  let e := Module.finBasis ℤ_[p] C0
  have CL := PerfectRingCohomology.CrystallineLiftingDimension.cl' n p k k P E (fun _ => 1) R ρ h hA cr.fd cr.large cr.univ le_rfl hA.1
  have eIS : BreuilKisin.CrystallineQuotientIdeal R ρ k k P h = I :=
    le_antisymm (PerfectRingCohomology.CrystallineLiftingDimension.quot_le cr.fd cr.univ cr.quot CL.1 fun _ x => x)
      (PerfectRingCohomology.CrystallineLiftingDimension.quot_le cr.fd cr.univ CL.1 cr.quot fun _ x => x)
  let fC : R.R →+* C0 := F.codRestrict C0 FR
  have nilC : ∀ r ∈ IsLocalRing.maximalIdeal R.R, ∃ m, (p : C0) ∣ fC r ^ m := fun r hr => by
    obtain ⟨m, c, hc, e'⟩ := nil r hr
    exact ⟨m, ⟨c, hc⟩, Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, Subring.coe_mul, Subring.coe_natCast]; exact e')⟩
  have kerC : BreuilKisin.CrystallineQuotientIdeal R ρ k k P h ≤ RingHom.ker fC := eIS ▸ fun r hr => Subtype.ext (hIF r hr)
  have : FiniteDimensional ℚ k := hA.1
  obtain ⟨a, h₀, hc⟩ := CL.2 j hj
  obtain ⟨c1, -⟩ := hc C0 fC hFF nilC kerC
  have cr1 := crys_down hFF e (LarsenPink.isOpen_localGaloisSubgroup hj k) _ (BreuilKisin.PointClosedness.hom_psh_rG_of_isHom fC cr.univ.1.hom) c1
  let b := Module.finBasis E A
  obtain ⟨q, s, qs, hq⟩ := quot_form (n := n) C0.subtype (fun z => rfl)
    (fun a => by obtain ⟨k', hk⟩ := span a; exact ⟨k', ⟨_, hk⟩, rfl⟩) e b
  let φ := algebraMap E (Ql p)
  refine ⟨Module.finrank E A, b, fun γ => Matrix.GeneralLinearGroup.map φ
    (Units.map (restrictScalarsMatrixHom₃ b) (push F ρ (DworkFamily.St.res j γ))), ?_, fun g _ i j' a' c' => ?_⟩
  · have hs' : q.map φ * s.map φ = 1 := by
      rw [← Matrix.map_mul, qs, Matrix.map_one _ (map_zero _) (map_one _)]
    suffices key : PadicHodge.Crys (PadicHodge.localGaloisComap j k P) (fun γ => Matrix.GeneralLinearGroup.map φ
        (Units.map (restrictScalarsMatrixHom₃ b) (push F ρ (DworkFamily.St.res j γ)))) from key
    refine (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (S := Set.univ) (τ := fun γ => Matrix.GeneralLinearGroup.map φ
        (Units.map (restrictScalarsMatrixHom₃ b) (push F ρ (DworkFamily.St.res j γ)))) hs' (fun g _ => ?_) ⟨cr1, fun _ _ _ => trivial⟩).1
    have e2 : (PerfectRingCohomology.toQ (fun g => Units.map (restrictScalarsMatrixHom₂ e) (BreuilKisin.psh fC (BreuilKisin.PointClosedness.rG j ρ) g)) g).val =
        ((BreuilKisin.LimitsOfData.rM e (BreuilKisin.psh fC (BreuilKisin.PointClosedness.rG j ρ) g).val).map (zE E)).map φ := by
      rw [Matrix.map_map]
      congr 1
    rw [e2, ← Matrix.map_mul, hq, Matrix.map_mul]
    rfl
  · change φ (restrictScalarsMatrix b (push F ρ (DworkFamily.St.res j g)).val _ _) = _
    rw [restrictScalarsMatrix_apply]
    rfl
end ArtinGaloisProofs.KisinCrystallineQuotient

theorem ArtinGalois.Loc.kisinCrystallineLiftingRings_holds : ArtinGalois.Loc.KisinCrystallineLiftingRings := fun _ _ _ k P h E hA fd L =>
  ⟨ArtinGaloisProofs.KisinCrystallineQuotient.exists_ring E k P h hA fd L, fun R ρ I c =>
    ⟨ArtinGaloisProofs.KisinCrystallineQuotient.formallySmooth_crystallineRing E k P h hA R ρ I c, ArtinGaloisProofs.KisinCrystallineQuotient.crysArt E k P h hA R ρ I c⟩⟩
