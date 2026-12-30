import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.AdmissibleTwist
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] PerfectRingCohomology.CrystallineLiftingDimension.algebraBdRPlus PerfectRingCohomology.CrystallineLiftingDimension.algB

theorem crys_mem (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) (b κ : ℕ) [FiniteDimensional ℚ F]
    [FiniteDimensional ℚ_[p] E] (hκ : 0 < κ) (cris : CrysAt F P (push (toPadicAlgClosure E) r₀))
    (ht : ∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀)) γ (stepWeights b κ))
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (K : PadicHodge.PadicCoeffField p) (fdK : FiniteDimensional ℚ_[p] K)
    (eK : K.fixingSubgroup = PadicHodge.localGaloisComap j F P) {Pm Q : Matrix (Fin p) (Fin p) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))} {c : ℕ}
    (iP : BreuilKisin.Inv K.fixingSubgroup (rT E j r₀ b κ) Pm) (PQ : Pm * Q = PadicHodge.tB p (PadicHodge.OE E) ^ c • 1)
    (z : G → Matrix (Fin p) (Fin p) (OE E)) (hz : ArtinGalois.Sel.IsCrystallineCocycle E r₀ F P z) :
    (fun g : K.fixingSubgroup => (z (PadicHodge.res j g)).map (toE E)) ∈ PerfectRingCohomology.CrystallineLiftingDimension.CR K.fixingSubgroup (rT E j r₀ b κ) Pm := by
  have ad := admissible_twist_of_crystalline_firstOrderLift F E r₀ P b κ hκ cris ht j hj K eK z hz
  have hpsh : BreuilKisin.psh (PerfectRingCohomology.CrystallineLiftingDimension.yD E).toRingHom (BreuilKisin.tw (-((b * κ : ℕ) : ℤ)) (rZ E j r₀ z)) = rT E j r₀ b κ := by
    rw [BreuilKisin.PointClosedness.psh_tw _ (fun z => (PerfectRingCohomology.CrystallineLiftingDimension.yD E).commutes z), psh_yD_rZ_eq_rL]; rfl
  have key := PerfectRingCohomology.CrystallineLiftingDimension.cocycle_mem_crystalline fdK ad (by rw [hpsh]; exact iP) PQ
  rw [hpsh] at key
  convert key using 1
  funext g
  rw [coc_tw_eq_coc, coc_rZ_eq_map]

theorem conj_coboundary_mem_crystalline {E : PadicHodge.PadicCoeffField p} {K : PadicHodge.PadicCoeffField p} {ρ : PadicHodge.Γ p → GL (Fin p) (PadicHodge.OE E)}
    {Pm : Matrix (Fin p) (Fin p) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))} (iP : BreuilKisin.Inv K.fixingSubgroup ρ Pm)
    (x : Matrix (Fin p) (Fin p) E) :
    (fun g : K.fixingSubgroup => (PerfectRingCohomology.CrystallineLiftingDimension.rF ρ g).val * x * (PerfectRingCohomology.CrystallineLiftingDimension.rF ρ g)⁻¹.val - x) ∈
      PerfectRingCohomology.CrystallineLiftingDimension.CR K.fixingSubgroup ρ Pm := by
  rw [PerfectRingCohomology.CrystallineLiftingDimension.CR, PerfectRingCohomology.CrystallineLiftingDimension.mem_trivializableCocycles]
  refine ⟨-(PerfectRingCohomology.CrystallineLiftingDimension.mA E p x * Pm), fun g => ?_⟩
  set R := PerfectRingCohomology.CrystallineLiftingDimension.rF ρ g
  have hx : (PerfectRingCohomology.CrystallineLiftingDimension.gF E g).mapMatrix (PerfectRingCohomology.CrystallineLiftingDimension.mA E p x) = PerfectRingCohomology.CrystallineLiftingDimension.mA E p x := by
    ext a b; exact (PerfectRingCohomology.CrystallineLiftingDimension.gF E g).commutes _
  have hP : PerfectRingCohomology.CrystallineLiftingDimension.mA E p R.val * (PerfectRingCohomology.CrystallineLiftingDimension.gF E g).mapMatrix Pm = Pm := by
    rw [PerfectRingCohomology.CrystallineLiftingDimension.mA_rF]; exact iP g g.2
  have hRR : PerfectRingCohomology.CrystallineLiftingDimension.mA E p (R⁻¹).val * PerfectRingCohomology.CrystallineLiftingDimension.mA E p R.val = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_neg, map_mul, hx, map_sub, map_mul, map_mul, sub_mul]
  calc -(PerfectRingCohomology.CrystallineLiftingDimension.mA E p x * Pm) - PerfectRingCohomology.CrystallineLiftingDimension.mA E p R.val * -(PerfectRingCohomology.CrystallineLiftingDimension.mA E p x * (PerfectRingCohomology.CrystallineLiftingDimension.gF E g).mapMatrix Pm)
      = PerfectRingCohomology.CrystallineLiftingDimension.mA E p R.val * PerfectRingCohomology.CrystallineLiftingDimension.mA E p x * (PerfectRingCohomology.CrystallineLiftingDimension.mA E p (R⁻¹).val * PerfectRingCohomology.CrystallineLiftingDimension.mA E p R.val) *
          (PerfectRingCohomology.CrystallineLiftingDimension.gF E g).mapMatrix Pm - PerfectRingCohomology.CrystallineLiftingDimension.mA E p x * Pm := by
        rw [hRR, Matrix.mul_one]; noncomm_ring
    _ = _ := by
        rw [Matrix.mul_assoc (PerfectRingCohomology.CrystallineLiftingDimension.mA E p R.val * PerfectRingCohomology.CrystallineLiftingDimension.mA E p x), Matrix.mul_assoc (PerfectRingCohomology.CrystallineLiftingDimension.mA E p (R⁻¹).val), hP,
          ← Matrix.mul_assoc]

end ArtinGaloisProofs.CrystallineCocycleBound
