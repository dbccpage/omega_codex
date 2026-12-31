import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.Main02
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.TensorCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.SuccessiveLevels
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryOperators.SamePlaceCommute
import Gln.ArtinConjecture.GaloisFields.Families.Matching.ChainMaps
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open DworkFamily.St (Ql)
open scoped Classical
set_option maxHeartbeats 1600000
namespace ArtinSoluble.L.Lat
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}

theorem fibre (h1 : OpsIn2) (h2 : GalStabIn) (h4 : OpenFin) (hSp : C.Spec2 W0) (hδ : χ.δ = 1) (hEv : EvS χ 0 f0)
    (hle : ∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) {I : ℕ → Ideal f0.range}
    (hI : ∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) :
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
    ∀ m : ℕ, ∃ c0 : ℕ, ∀ c', c0 ≤ c' → ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R),
    IsQuotientAsCoefficientAlgebra f0 I m φR → ∃ ψT ψU, IsHeckeOpsQuotientModule W0 f0 R φR c' πU ψT ψU ∧ Matches (BaseChangedMatrixComplex (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR) (LevelCochainComplex₃ D (LevelSubgroup D 0 c') (MbR W0 f0 R φR c'))
      {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} Empty (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim) (PlaceOutsideLevel D 0 × Fin D.N)
      (fun t => BaseChangedMatrixComplexHom (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR (rangeHeckeOperator C f0 t) (isChainMap_rangeHeckeOperator C f0 t)) (fun t => cochainMapOfHom D (ψT t.1 t.2)) := by
  obtain ⟨πU, hπ, htop⟩ := ArtinGaloisProofs.MatchesRestrictScalars.top h1 h2 h4 W0 C hSp
  refine ⟨πU, hπ, fun m => ?_⟩
  have ho := ArtinGaloisProofs.LevelZeroFibreOpenness.openI_comap_rangeRestrict hδ hEv hle I hI m
  obtain ⟨K, hK⟩ := htop 0 _ ho
  obtain ⟨hid, -⟩ := h4 B D c 0 _ ho
  obtain ⟨-, -, h7, -⟩ := h1
  obtain ⟨c7, hc7⟩ := h7 B D c W0 0 _ hid
  refine ⟨K + c7, fun c' hc R _ _ φR hQ => ?_⟩
  obtain ⟨hO, hsur, hker⟩ := hQ
  let φ : ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 →+* R := φR.comp f0.rangeRestrict
  have hk : RingHom.ker φ = (I m).comap f0.rangeRestrict := by
    ext x; exact hker _
  have hs : Function.Surjective φ := hsur.comp f0.rangeRestrict_surjective
  let e : (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 ⧸ (I m).comap f0.rangeRestrict) ≃+* R :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  let σ : (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 ⧸ (I m).comap f0.rangeRestrict) ≃ₐ[c.O] R :=
    AlgEquiv.ofRingEquiv (f := e) (fun o => hO o)
  obtain ⟨ψT, ψU, hops, hM⟩ := ArtinGaloisProofs.LevelZeroFibreOpenness.at0_R (σ := σ) (φ := φ) C (fun _ => rfl) (hc7 c' (by omega))
    (hK c' (by omega))
  exact ⟨ψT, ψU, hops, hM⟩

variable {W : LowestWeightDataChoice D (lamOf χ)} {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {εA : FiniteAdelicGL₁₁ D → f0.rangeˣ} {cc c' : ℕ} {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} (hD : IsNebentypusData f0 χ W ε εA cc U Uw)
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (hπ : ∀ w, IsUnif (D := D) (πU w))
  {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)

variable (W εA πU) in
def MatchAt (k : ℕ) : Prop := ∃ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR k πU ψT ψU ∧ Matches (BaseChangedMatrixComplex (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR) (LevelCochainComplex₃ D (LevelSubgroup D 0 k) (twistedLatticeRep W εA R φR k))
      {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} Empty (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim) (PlaceOutsideLevel D 0 × Fin D.N)
      (fun t => BaseChangedMatrixComplexHom (rangeDifferential C f0) (rangeDifferential_mul_rangeDifferential C f0) φR (rangeHeckeOperator C f0 t) (isChainMap_rangeHeckeOperator C f0 t)) (fun t => cochainMapOfHom D (ψT t.1 t.2))

include hD hπ
theorem ops (hc : cc ≤ c') : ∃ ψT ψU, IsHeckeOpsTwistedLattice W εA R φR c' πU ψT ψU := by
  obtain ⟨-, -, -, -, hA, s, -, hs⟩ := hD
  have hle : LevelSubgroup D 0 c' ≤ LevelSubgroup D 0 cc := ArtinGaloisProofs.SamePlaceUOperatorsCommute.levelSubgroup_anti₂ hc
  · refine ⟨fun w i => (ArtinGaloisProofs.SamePlaceUOperatorsCommute.exists_top (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u => Units.map φR.toMonoidHom (εA u)) 0 c'
        w.2 ?_ (i.val + 1)).choose,
      fun w => (ArtinGaloisProofs.SamePlaceUOperatorsCommute.exists_isUpOperator₂ (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u => Units.map φR.toMonoidHom (εA u)) 0 c'
        (fun p x => (lowestWeightEigenvalue (lamOf χ) p x)⁻¹) w.1 (πU w) (hπ w) ?_).choose,
      fun w i => ?_, fun w => ?_⟩
    · intro u hu hN
      exact congrArg _ (ArtinGaloisProofs.SamePlaceUOperatorsCommute.eps_eq χ hA hs (hle hu) (LevelSubgroup D 0 cc).one_mem
        (ArtinGaloisProofs.SamePlaceUOperatorsCommute.algebraicWeight_eq_apply_one_of_not_mem χ w.2 hN) (ArtinGaloisProofs.SamePlaceUOperatorsCommute.nebentypusInvUnit_triv w.2 hN))
    · intro t ht u hu hu'
      exact congrArg _ (ArtinGaloisProofs.SamePlaceUOperatorsCommute.eps_eq χ hA hs (hle hu') (hle hu)
        (ArtinGaloisProofs.SamePlaceUOperatorsCommute.algebraicWeight_conj_diagonal χ (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w)) ht u)
        (ArtinGaloisProofs.SamePlaceUOperatorsCommute.nebentypusInvUnit_conj (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w)) ht u))
    · exact Exists.choose_spec _
    · exact Exists.choose_spec _

theorem lower [Finite R] (pos : 1 ≤ cc) (hc : cc ≤ c') (h : MatchAt C W εA πU φR c') : MatchAt C W εA πU φR cc := by
  have : IsNoetherianRing c.O := LocalLiftingRing.noethO c.fin
  have : Module.Finite c.O (WeylModuleLattice (CoeffIntegerSubring c) W) := Module.Finite.iff_fg.2 (ArtinGaloisProofs.WeightCohomologyFinite.weightLattice_fg (CoeffIntegerSubring c) W)
  have : Finite (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R) := Module.finite_of_finite R
  have fin (k i) : Finite ((LevelCochainComplex₃ D (LevelSubgroup D 0 k) (twistedLatticeRep W εA R φR k)).homology i) := ArtinGaloisProofs.WeightCohomologyFinite.finite_level D 0 k i _ (twistedLatticeRep W εA R φR k)
  have cm (k ψT ψU) (h : IsHeckeOpsTwistedLattice W εA R φR k πU ψT ψU) (w w') : ψU w ≫ ψU w' = ψU w' ≫ ψU w :=
    ArtinGaloisProofs.SamePlaceUOperatorsCommute.upOperator_comm (WeylModuleLattice (CoeffIntegerSubring c) W) R _ 0 k πU hπ (fun p x => (lowestWeightEigenvalue (lamOf χ) p x)⁻¹) ψU h.2 w w'
  induction c', hc using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    obtain ⟨ψT', ψU', ok', hM⟩ := h
    obtain ⟨ψT, ψU, ok⟩ := ops hD hπ φR hk
    obtain ⟨H, -, -, -, hval, s, -, hs⟩ := hD
    obtain ⟨ι, ρ, l, l', e1, e2, hT, hU⟩ :=
      ArtinGaloisProofs.LevelInclusionWeight.lev_step (χ := χ) hk (pos.trans hk) H hval ⟨s, fun u hu => by rw [hval u]; exact hs u hu⟩ πU hπ ok ok'
    exact ih ⟨ψT, ψU, ok, ArtinGaloisProofs.MatchingChainMaps.matches_fold _ _ _ _ _ ι ρ l l' e1 e2 (fun w => (hU w).1) (fun w => (hU w).2)
      (fun t => (hT t.1 t.2).2) (fun j j' => ArtinGaloisProofs.MatchingChainMaps.cochainMap_comm₂ _ _ (cm _ _ _ ok j j'))
      (fun j j' => ArtinGaloisProofs.MatchingChainMaps.cochainMap_comm₂ _ _ (cm _ _ _ ok' j j')) (fin k) (fin (k + 1)) hM⟩
end ArtinSoluble.L.Lat
