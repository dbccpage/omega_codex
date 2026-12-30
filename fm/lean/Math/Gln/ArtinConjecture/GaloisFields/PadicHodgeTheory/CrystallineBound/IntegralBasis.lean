import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.CrystallineFirstOrderLift
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

section basis
variable (E : PadicHodge.PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
instance instFinitePadicIntSubtypeQpMemSubalgebraOE : Module.Finite ℤ_[p] (PadicHodge.OE E) := (BreuilKisin.PointClosedness.ffO (E := E) inferInstance).1
instance instFreePadicIntSubtypeQpMemSubalgebraOE : Module.Free ℤ_[p] (PadicHodge.OE E) := (BreuilKisin.PointClosedness.ffO (E := E) inferInstance).2

abbrev eO' : Module.Basis (Fin (Module.finrank ℤ_[p] (PadicHodge.OE E))) ℤ_[p] (PadicHodge.OE E) := Module.finBasis ℤ_[p] (PadicHodge.OE E)

def eD : Module.Basis (Fin (2 * Module.finrank ℤ_[p] (PadicHodge.OE E))) ℤ_[p] (DualNumber (PadicHodge.OE E)) :=
  ((eO' E).smulTower (dB (PadicHodge.OE E))).reindex ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem eD_repr_finProdFinEquiv (y : DualNumber (PadicHodge.OE E)) (a : Fin 2) (k : Fin (Module.finrank ℤ_[p] (PadicHodge.OE E))) :
    (eD E).repr y (finProdFinEquiv (a, k)) = (eO' E).repr ((dB (PadicHodge.OE E)).repr y a) k := by
  rw [eD, Module.Basis.repr_reindex_apply]
  have : ((Equiv.prodComm _ _).trans finProdFinEquiv).symm (finProdFinEquiv (a, k)) = (k, a) := by simp
  rw [this, Module.Basis.smulTower_repr]

set_option synthInstance.maxHeartbeats 200000 in
theorem dualNumberProductBasis_apply (c : Fin 2) (l : Fin (Module.finrank ℤ_[p] (PadicHodge.OE E))) :
    eD E (finProdFinEquiv (c, l)) = eO' E l • dB (PadicHodge.OE E) c := by
  rw [eD, Module.Basis.reindex_apply]
  have : ((Equiv.prodComm _ _).trans finProdFinEquiv).symm (finProdFinEquiv (c, l)) = (l, c) := by simp
  rw [this, Module.Basis.smulTower_apply]
def toDualNumberModel (x : DualNumber (PadicHodge.OE E)) : PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E := x
def ofDualNumberModel (x : PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) : DualNumber (PadicHodge.OE E) := x

def dualNumberIntegralBasis : Module.Basis (Fin (2 * Module.finrank ℤ_[p] (PadicHodge.OE E))) ℤ_[p] (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) := eD E

theorem dualNumberIntegralBasis_repr (y : PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) (a : Fin 2) (k : Fin (Module.finrank ℤ_[p] (PadicHodge.OE E))) :
    (dualNumberIntegralBasis E).repr y (finProdFinEquiv (a, k)) = (eO' E).repr ((dB (PadicHodge.OE E)).repr (ofDualNumberModel E y) a) k := eD_repr_finProdFinEquiv E y a k

set_option synthInstance.maxHeartbeats 200000 in
theorem dualNumberIntegralBasis_apply (c : Fin 2) (l : Fin (Module.finrank ℤ_[p] (PadicHodge.OE E))) :
    dualNumberIntegralBasis E (finProdFinEquiv (c, l)) = toDualNumberModel E (eO' E l • dB (PadicHodge.OE E) c) := dualNumberProductBasis_apply E c l

theorem ofDualNumberModel_mul (u v : PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) (w : DualNumber (PadicHodge.OE E)) :
    ofDualNumberModel E (u * v * toDualNumberModel E w) = ofDualNumberModel E u * ofDualNumberModel E v * w := rfl
theorem ofDualNumberModel_alg (c : ℤ_[p]) :
    ofDualNumberModel E (algebraMap ℤ_[p] (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) c) = TrivSqZeroExt.inl (algebraMap ℤ_[p] (PadicHodge.OE E) c) := rfl
end basis

theorem M_smul {A : Type} [CommRing A] (c : A) (x : DualNumber A) (a b : Fin 2) :
    (!![(TrivSqZeroExt.inl c * x).fst, (TrivSqZeroExt.inl c * x).snd; 0, (TrivSqZeroExt.inl c * x).fst] : Matrix (Fin 2) (Fin 2) A) a b =
      c * (!![x.fst, x.snd; 0, x.fst] : Matrix (Fin 2) (Fin 2) A) a b := by
  fin_cases a <;> fin_cases b <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

def rzE (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E)) (g : PadicHodge.Γ p)
    (i i' : Fin p) : DualNumber (PadicHodge.OE E) := (rZ E j r₀ z g).val i i'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem key_auxiliaryInducedMap_entry (E : Cf p) [FiniteDimensional ℚ_[p] E] (j : Qb →+* Ql p) (r₀ : Rep p (OE E))
    (z : G → Matrix (Fin p) (Fin p) (OE E)) (t : ℤ) (g : PadicHodge.Γ p) (i i' : Fin p) (a c : Fin 2)
    (k l : Fin (Module.finrank ℤ_[p] (PadicHodge.OE E))) :
    BreuilKisin.LimitsOfData.rM (dualNumberIntegralBasis E) (BreuilKisin.tw t (rZ E j r₀ z) g).val
        (finProdFinEquiv (i, finProdFinEquiv (a, k))) (finProdFinEquiv (i', finProdFinEquiv (c, l))) =
      BreuilKisin.LimitsOfData.rM (eO' E) (BreuilKisin.tw t (r1 E j r₀ z) g).val
        (finProdFinEquiv (finProdFinEquiv (i, a), k)) (finProdFinEquiv (finProdFinEquiv (i', c), l)) := by
  rw [restrictScalarsMatrix_apply₆, restrictScalarsMatrix_apply₆, BreuilKisin.PointClosedness.tw_val_apply, BreuilKisin.PointClosedness.tw_val_apply, r1_apply, dualNumberIntegralBasis_repr, dualNumberIntegralBasis_apply, ofDualNumberModel_mul, ofDualNumberModel_alg]
  have hx : ofDualNumberModel E ((rZ E j r₀ z g).val i i') = rzE E j r₀ z g i i' := rfl
  have hf : ∀ q : Fin 2 → Fin 2 → PadicHodge.OE E, (!![TrivSqZeroExt.fst ((rZ E j r₀ z g).val i i'),
      TrivSqZeroExt.snd ((rZ E j r₀ z g).val i i'); 0, TrivSqZeroExt.fst ((rZ E j r₀ z g).val i i')] : Matrix (Fin 2) (Fin 2) (PadicHodge.OE E)) =
      !![TrivSqZeroExt.fst (rzE E j r₀ z g i i'), TrivSqZeroExt.snd (rzE E j r₀ z g i i');
        0, TrivSqZeroExt.fst (rzE E j r₀ z g i i')] := fun _ => rfl
  rw [hx, hf (fun _ _ => 0)]
  set x := rzE E j r₀ z g i i'
  set o := eO' E l
  set cz := algebraMap ℤ_[p] (PadicHodge.OE E) (BreuilKisin.PointClosedness.cz t g)
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.leftMulMatrix_eq_repr_mul,
    leftMulMatrix_dB, M_smul, mul_comm o, mul_comm]

end ArtinGaloisProofs.CrystallineCocycleBound
