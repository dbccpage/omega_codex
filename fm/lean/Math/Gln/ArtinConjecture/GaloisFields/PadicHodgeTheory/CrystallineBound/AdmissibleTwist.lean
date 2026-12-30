import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.IntegralBasis
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

def e4 (n d : ℕ) : Fin ((n * 2) * d) ≃ Fin (n * (2 * d)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)))

theorem finProdAssocEquiv_apply (n d : ℕ) (i : Fin n) (a : Fin 2) (k : Fin d) :
    e4 n d (finProdFinEquiv (finProdFinEquiv (i, a), k)) = finProdFinEquiv (i, finProdFinEquiv (a, k)) := by
  simp [e4]

set_option maxHeartbeats 800000 in
theorem admissible_twist_of_crystalline_firstOrderLift (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) (b κ : ℕ) [FiniteDimensional ℚ F]
    [FiniteDimensional ℚ_[p] E] (hκ : 0 < κ) (cris : CrysAt F P (push (toPadicAlgClosure E) r₀))
    (ht : ∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀)) γ (stepWeights b κ))
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (K : PadicHodge.PadicCoeffField p) (eK : K.fixingSubgroup = PadicHodge.localGaloisComap j F P)
    (z : G → Matrix (Fin p) (Fin p) (OE E)) (hz : ArtinGalois.Sel.IsCrystallineCocycle E r₀ F P z) :
    BreuilKisin.TPowMemSpanInvariants K.fixingSubgroup (BreuilKisin.tw (-((b * κ : ℕ) : ℤ)) (rZ E j r₀ z)) (2 * b * κ) := by
  set a : ℤ := ((b * κ : ℕ) : ℤ)
  have c1 := crys_r1 F E r₀ P j hj K eK z hz
  have tw := (PadicHodge.local_admissibility_laws p).twist (p * 2) K.fixingSubgroup (PadicHodge.toL (r1 E j r₀ z))
    (PadicHodge.toL (BreuilKisin.tw (-a) (r1 E j r₀ z))) (-a) (fun g _ => BreuilKisin.PointClosedness.toL_tw_val _ _ g)
  have c2 := tw.1 c1
  have A0 : BreuilKisin.IsCrystallineWithBasis K.fixingSubgroup (BreuilKisin.tw (-a) (r1 E j r₀ z)) (2 * b * κ) :=
    ((BreuilKisin.int' p) E (p * 2) (2 * b * κ) K.fixingSubgroup _ inferInstance c2.1).2
      ⟨c2, fun γ i hi => hodgeTate_weights_tw_r1_bounds F E r₀ P b κ hκ cris ht j hj K eK z γ i hi⟩
  obtain ⟨ρ₀, hρ₀, hA, -⟩ := BreuilKisin.LimitsOfData.res (eO' E) (BreuilKisin.ops p) (PadicHodge.integers_isCoefficientRing E) (BreuilKisin.tw (-a) (r1 E j r₀ z))
    K.fixingSubgroup (2 * b * κ)
  have A1 := hA A0
  let ρ₀' : PadicHodge.Γ p → GL (Fin (p * (2 * Module.finrank ℤ_[p] (PadicHodge.OE E)))) ℤ_[p] := fun g =>
    Units.map (Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] (e4 p (Module.finrank ℤ_[p] (PadicHodge.OE E)))).toMonoidHom (ρ₀ g)
  have A2 : BreuilKisin.IsCrystallineWithBasis K.fixingSubgroup ρ₀' (2 * b * κ) := admissible_reindex (e4 p (Module.finrank ℤ_[p] (PadicHodge.OE E))) (fun g _ => rfl) A1
  have key : ∀ g, (ρ₀' g).val = BreuilKisin.LimitsOfData.rM (dualNumberIntegralBasis E) (BreuilKisin.tw (-a) (rZ E j r₀ z) g).val := fun g => by
    refine Matrix.ext fun I J => ?_
    obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective I
    obtain ⟨⟨a', k⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨i', v⟩, rfl⟩ := finProdFinEquiv.surjective J
    obtain ⟨⟨c, l⟩, rfl⟩ := finProdFinEquiv.surjective v
    rw [key_auxiliaryInducedMap_entry]
    change (ρ₀ g).val ((e4 p (Module.finrank ℤ_[p] (PadicHodge.OE E))).symm _) ((e4 p (Module.finrank ℤ_[p] (PadicHodge.OE E))).symm _) = _
    rw [← finProdAssocEquiv_apply, ← finProdAssocEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hρ₀]
  have coefD : PadicHodge.Coef p (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) := ((BreuilKisin.fn p) (PerfectRingCohomology.CrystallineLiftingDimension.IntegerDualNumber E) (PerfectRingCohomology.CrystallineLiftingDimension.integerDualNumber_thickening E).ff).1
  obtain ⟨-, -, -, fin⟩ := BreuilKisin.LimitsOfData.res (dualNumberIntegralBasis E) (BreuilKisin.ops p) coefD (BreuilKisin.tw (-a) (rZ E j r₀ z)) K.fixingSubgroup
    (2 * b * κ)
  obtain ⟨P₀, Q₀, iP₀, PQ₀⟩ := A2
  exact fin _ P₀ (Q₀ * (BreuilKisin.LimitsOfData.uM (dualNumberIntegralBasis E) p).map (BreuilKisin.aB ℤ_[p])) (fun g hg => by rw [← key g]; exact iP₀ g hg)
    ((Matrix.mul_assoc P₀ Q₀ _).symm.trans (by rw [PQ₀, Matrix.smul_mul, Matrix.one_mul]))

end ArtinGaloisProofs.CrystallineCocycleBound
