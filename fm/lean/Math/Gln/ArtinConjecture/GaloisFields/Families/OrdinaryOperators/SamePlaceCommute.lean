import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryOperators.LocalExpansion
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SamePlaceUOperatorsCommute
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

lemma levelSubgroup_anti₂ {n a b : ℕ} (h : a ≤ b) : LevelSubgroup D n b ≤ LevelSubgroup D n a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n _).trans ih

lemma algebraicWeight_zpow_ne_zero (χ : Arith D) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {u : FiniteAdelicGL₁₁ D} {s : ℤ}
    (h : (ε u : Ql B.p) * algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0)) : algebraicNebentypusPart χ u ^ s ≠ 0 := fun h0 => by
  rw [h0, mul_zero] at h
  have hu : IsUnit (f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0)) := (nebentypusInvUnit D c u).isUnit.map f0
  exact hu.ne_zero h.symm

lemma eps_eq (χ : Arith D) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {εA : FiniteAdelicGL₁₁ D → f0.rangeˣ} {cc : ℕ}
    {s : ℤ} (hA : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p))
    (hs : ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))
    {u v : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) (hv : v ∈ LevelSubgroup D 0 cc) (h1 : algebraicNebentypusPart χ u = algebraicNebentypusPart χ v)
    (h2 : nebentypusInvUnit D c u = nebentypusInvUnit D c v) : εA u = εA v := by
  apply Units.ext; apply Subtype.ext
  rw [hA, hA]
  apply mul_right_cancel₀ (algebraicWeight_zpow_ne_zero χ (hs v hv))
  rw [hs v hv, ← h2, ← hs u hu, h1]

lemma algebraicWeight_conj_diagonal (χ : Arith D) {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : π ≠ 0) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) (u : FiniteAdelicGL₁₁ D) :
    algebraicNebentypusPart χ (t * u * t⁻¹) = algebraicNebentypusPart χ u := by
  unfold algebraicNebentypusPart
  simp only [ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht u]

lemma nebentypusInvUnit_conj {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : π ≠ 0) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) (u : FiniteAdelicGL₁₁ D) :
    nebentypusInvUnit D c (t * u * t⁻¹) = nebentypusInvUnit D c u := by
  unfold nebentypusInvUnit normDetCharacter logLowerBlockDet
  simp only [ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht u]

lemma algebraicWeight_eq_apply_one_of_not_mem (χ : Arith D) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) {u : FiniteAdelicGL₁₁ D}
    (hu : u ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) : algebraicNebentypusPart χ u = algebraicNebentypusPart χ 1 := by
  unfold algebraicNebentypusPart
  refine finprod_congr fun i => finprod_congr fun hi => ?_
  have hne : i.1.1 ≠ w := fun h => ArtinGaloisProofs.DoubleCosetSumOperator.notP hw (h ▸ hi)
  rw [ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.1 hu _ hne, map_one]

lemma nebentypusInvUnit_triv {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) {u : FiniteAdelicGL₁₁ D}
    (hu : u ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) : nebentypusInvUnit D c u = nebentypusInvUnit D c 1 := by
  have e1 : normDetCharacter D u = normDetCharacter D 1 := ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq (n := 0) hw hu
  have e2 : logLowerBlockDet D 0 u = logLowerBlockDet D 0 1 := ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace (n := 0) hw hu
  unfold nebentypusInvUnit
  simp only [e1, e2]

end ArtinGaloisProofs.SamePlaceUOperatorsCommute

set_option maxHeartbeats 800000 in
open ArtinGalois.Fam in
theorem ArtinGalois.Fam.uCommW_holds : ArtinGalois.Fam.UCommW := by
  unfold ArtinGalois.Fam.UCommW
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ _ _ _ I _ _ _ W ε εA cc U Uw hD _ πU hπ m R _ _ φR _ c' hc
  obtain ⟨-, -, -, -, hA, s, -, hs⟩ := hD
  have hle : LevelSubgroup D 0 c' ≤ LevelSubgroup D 0 cc := ArtinGaloisProofs.SamePlaceUOperatorsCommute.levelSubgroup_anti₂ hc
  refine ⟨?_, ?_, ?_⟩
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
  · intro ψT ψU h w w'
    exact ArtinGaloisProofs.SamePlaceUOperatorsCommute.upOperator_comm (WeylModuleLattice (CoeffIntegerSubring c) W) R _ 0 c' πU hπ (fun p x => (lowestWeightEigenvalue (lamOf χ) p x)⁻¹) ψU h.2 w w'
  · intro ψT ψU h w w'
    exact ArtinGaloisProofs.SamePlaceUOperatorsCommute.upOperator_comm (DescendedBasicLattice c W0) R _ 0 c' πU hπ (fun p x => (lowestWeightEigenvalue (basic D) p x)⁻¹) ψU h.2 w w'
