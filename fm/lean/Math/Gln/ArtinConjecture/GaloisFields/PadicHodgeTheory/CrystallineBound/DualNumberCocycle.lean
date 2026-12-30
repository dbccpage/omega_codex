import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.LocalRestriction
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

section dn
variable {F : PadicHodge.PadicCoeffField p} {n : ℕ}
abbrev lM (X : Matrix (Fin n) (Fin n) (PadicHodge.OE F)) : Matrix (Fin n) (Fin n) (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber F) :=
  X.map (PerfectRingCohomology.CrystallineLiftingDimension.integerDualNumberInl F).toRingHom

theorem lM_mul (X Y : Matrix (Fin n) (Fin n) (PadicHodge.OE F)) : lM (X * Y) = lM X * lM Y :=
  Matrix.map_mul
theorem lM_one : lM (1 : Matrix (Fin n) (Fin n) (PadicHodge.OE F)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

def DualNumberDeformationMatrix (Z R : Matrix (Fin n) (Fin n) (PadicHodge.OE F)) : Matrix (Fin n) (Fin n) (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber F) :=
  lM R + PerfectRingCohomology.CrystallineLiftingDimension.eN F • lM (Z * R)

theorem MZ_mul_sub_eq_one {Z R R' : Matrix (Fin n) (Fin n) (PadicHodge.OE F)} (h : R * R' = 1) :
    DualNumberDeformationMatrix Z R * (lM R' - PerfectRingCohomology.CrystallineLiftingDimension.eN F • lM (R' * Z)) = 1 := by
  have e1 : R * (R' * Z) = Z := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have e2 : Z * R * R' = Z := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  simp only [DualNumberDeformationMatrix, add_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, PerfectRingCohomology.CrystallineLiftingDimension.eN_mul_self, zero_smul,
    ← lM_mul, e1, e2, h, lM_one]
  abel

theorem sub_mul_MZ_eq_one {Z R R' : Matrix (Fin n) (Fin n) (PadicHodge.OE F)} (h : R * R' = 1) :
    (lM R' - PerfectRingCohomology.CrystallineLiftingDimension.eN F • lM (R' * Z)) * DualNumberDeformationMatrix Z R = 1 := by
  have h' : R' * R = 1 := mul_eq_one_comm.1 h
  have e1 : R' * (Z * R) = R' * Z * R := (Matrix.mul_assoc _ _ _).symm
  simp only [DualNumberDeformationMatrix, mul_add, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, PerfectRingCohomology.CrystallineLiftingDimension.eN_mul_self, zero_smul,
    ← lM_mul, e1, h', lM_one]
  abel
end dn

def rZ (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E)) :
    PadicHodge.Γ p → GL (Fin p) (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) := fun γ =>
  ⟨DualNumberDeformationMatrix ((z (PadicHodge.res j γ)).map (eO E)) ((r₀ (PadicHodge.res j γ)).val.map (eO E)),
    lM ((r₀ (PadicHodge.res j γ))⁻¹.val.map (eO E)) -
      PerfectRingCohomology.CrystallineLiftingDimension.eN E • lM ((r₀ (PadicHodge.res j γ))⁻¹.val.map (eO E) * (z (PadicHodge.res j γ)).map (eO E)),
    MZ_mul_sub_eq_one (by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]),
    sub_mul_MZ_eq_one (by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)])⟩

theorem psh_yD_rZ_eq_rL (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E)) :
    BreuilKisin.psh (PerfectRingCohomology.CrystallineLiftingDimension.yD E).toRingHom (rZ E j r₀ z) = rL E j r₀ := by
  funext γ
  refine Units.ext (Matrix.ext fun a b => ?_)
  change (PerfectRingCohomology.CrystallineLiftingDimension.yD E) (DualNumberDeformationMatrix ((z (PadicHodge.res j γ)).map (eO E)) ((r₀ (PadicHodge.res j γ)).val.map (eO E)) a b) =
    eO E ((r₀ (PadicHodge.res j γ)).val a b)
  simp only [DualNumberDeformationMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, PerfectRingCohomology.CrystallineLiftingDimension.yD_eN, zero_mul,
    add_zero, lM, Matrix.map_apply]
  exact PerfectRingCohomology.CrystallineLiftingDimension.yD_oD E _

theorem inv_smul_units {F : Type} [Field F] {n : ℕ} (U U' : GL (Fin n) F) (c : F) (hc : c ≠ 0)
    (h : U'.val = c • U.val) : (U'⁻¹).val = c⁻¹ • (U⁻¹).val := by
  have h1 : U'.val * (c⁻¹ • (U⁻¹).val) = 1 := by
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Units.mul_inv]
  calc (U'⁻¹).val = (U'⁻¹).val * (U'.val * (c⁻¹ • (U⁻¹).val)) := by rw [h1, Matrix.mul_one]
    _ = c⁻¹ • (U⁻¹).val := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem sD_alg {F : PadicHodge.PadicCoeffField p} (c : ℤ_[p]) (x : PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber F) :
    PerfectRingCohomology.CrystallineLiftingDimension.sD F (algebraMap ℤ_[p] (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber F) c * x) = algebraMap ℤ_[p] (PadicHodge.OE F) c * PerfectRingCohomology.CrystallineLiftingDimension.sD F x := by
  have e : algebraMap ℤ_[p] (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber F) c = PerfectRingCohomology.CrystallineLiftingDimension.integerDualNumberInl F (algebraMap ℤ_[p] (PadicHodge.OE F) c) :=
    ((PerfectRingCohomology.CrystallineLiftingDimension.integerDualNumberInl F).commutes c).symm
  rw [PerfectRingCohomology.CrystallineLiftingDimension.sD_mul, e, PerfectRingCohomology.CrystallineLiftingDimension.sD_o, PerfectRingCohomology.CrystallineLiftingDimension.yD_oD, zero_mul, add_zero]

theorem coc_tw_eq_coc {F : PadicHodge.PadicCoeffField p} {n : ℕ} (a : ℤ) (ρ : PadicHodge.Γ p → GL (Fin n) (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber F)) (g : PadicHodge.Γ p) :
    PerfectRingCohomology.CrystallineLiftingDimension.firstOrderDeformationCocycle (BreuilKisin.tw a ρ) g = PerfectRingCohomology.CrystallineLiftingDimension.firstOrderDeformationCocycle ρ g := by
  have hc : IsUnit (BreuilKisin.PointClosedness.cz a g) := Units.isUnit _
  set cE : F := PadicHodge.G.toE F (algebraMap ℤ_[p] (PadicHodge.OE F) (BreuilKisin.PointClosedness.cz a g)) with hcE
  have hE : cE ≠ 0 := ((hc.map (algebraMap ℤ_[p] (PadicHodge.OE F))).map (PadicHodge.G.toE F)).ne_zero
  have e1 : ((BreuilKisin.tw a ρ g).val.map fun x => PadicHodge.G.toE F (PerfectRingCohomology.CrystallineLiftingDimension.sD F x)) =
      cE • (ρ g).val.map fun x => PadicHodge.G.toE F (PerfectRingCohomology.CrystallineLiftingDimension.sD F x) := by
    ext i k
    rw [Matrix.map_apply, BreuilKisin.PointClosedness.tw_val_apply, sD_alg, map_mul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have e2 : (PerfectRingCohomology.CrystallineLiftingDimension.rF (BreuilKisin.psh (PerfectRingCohomology.CrystallineLiftingDimension.yD F).toRingHom (BreuilKisin.tw a ρ)) g).val =
      cE • (PerfectRingCohomology.CrystallineLiftingDimension.rF (BreuilKisin.psh (PerfectRingCohomology.CrystallineLiftingDimension.yD F).toRingHom ρ) g).val := by
    rw [BreuilKisin.PointClosedness.psh_tw _ (fun z => (PerfectRingCohomology.CrystallineLiftingDimension.yD F).commutes z)]
    refine Matrix.ext fun i k => ?_
    change PadicHodge.G.toE F ((BreuilKisin.tw a (BreuilKisin.psh (PerfectRingCohomology.CrystallineLiftingDimension.yD F).toRingHom ρ) g).val i k) = cE * PadicHodge.G.toE F ((PerfectRingCohomology.CrystallineLiftingDimension.yD F) ((ρ g).val i k))
    rw [BreuilKisin.PointClosedness.tw_val_apply, map_mul]
    rfl
  unfold PerfectRingCohomology.CrystallineLiftingDimension.firstOrderDeformationCocycle
  rw [e1, inv_smul_units _ _ cE hE e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hE, one_smul]

theorem coc_rZ_eq_map (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E))
    (g : PadicHodge.Γ p) : PerfectRingCohomology.CrystallineLiftingDimension.firstOrderDeformationCocycle (rZ E j r₀ z) g = (z (PadicHodge.res j g)).map (ArtinGalois.BImp.toE E) := by
  set U := PerfectRingCohomology.CrystallineLiftingDimension.rF (BreuilKisin.psh (PerfectRingCohomology.CrystallineLiftingDimension.yD E).toRingHom (rZ E j r₀ z)) g
  have hU : U.val = ((r₀ (PadicHodge.res j g)).val.map (eO E)).map (PadicHodge.G.toE E) := by
    simp only [U, psh_yD_rZ_eq_rL]; rfl
  have hS : ((rZ E j r₀ z g).val.map fun x => PadicHodge.G.toE E (PerfectRingCohomology.CrystallineLiftingDimension.sD E x)) =
      (z (PadicHodge.res j g)).map (ArtinGalois.BImp.toE E) * U.val := by
    rw [hU]
    refine Matrix.ext fun a b => ?_
    change PadicHodge.G.toE E (PerfectRingCohomology.CrystallineLiftingDimension.sD E (DualNumberDeformationMatrix ((z (PadicHodge.res j g)).map (eO E)) ((r₀ (PadicHodge.res j g)).val.map (eO E)) a b)) = _
    have s0 : ∀ x, PerfectRingCohomology.CrystallineLiftingDimension.sD E ((PerfectRingCohomology.CrystallineLiftingDimension.integerDualNumberInl E).toRingHom x) = 0 := fun x => PerfectRingCohomology.CrystallineLiftingDimension.sD_o E x
    have y0 : ∀ x, PerfectRingCohomology.CrystallineLiftingDimension.yD E ((PerfectRingCohomology.CrystallineLiftingDimension.integerDualNumberInl E).toRingHom x) = x := fun x => PerfectRingCohomology.CrystallineLiftingDimension.yD_oD E x
    simp only [DualNumberDeformationMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, PerfectRingCohomology.CrystallineLiftingDimension.sD_mul, PerfectRingCohomology.CrystallineLiftingDimension.sD_e,
      PerfectRingCohomology.CrystallineLiftingDimension.yD_eN, lM, Matrix.map_apply, s0, y0, zero_mul, one_mul, zero_add, Matrix.mul_apply, map_sum,
      map_mul, map_zero]
    rfl
  unfold PerfectRingCohomology.CrystallineLiftingDimension.firstOrderDeformationCocycle
  rw [hS, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end ArtinGaloisProofs.CrystallineCocycleBound
