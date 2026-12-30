import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.ScalarMatrices
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def principalIdele₆ (z : kˣ) : (RamanujanSelberg.Ad k)ˣ := Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z

theorem eqv_rel (g : GlobalChoices k) {a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}}
    (h : Relation.EqvGen (fun s s' : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} =>
      ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1) a b) :
    ∃ z : kˣ, b.1.1 = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * a.1.1 := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨1, by rw [show principalIdele₆ (1 : kˣ) = 1 from map_one _, adelicScalar_one₂, one_mul]⟩
  | symm x y _ ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z⁻¹, ?_⟩
    rw [hz, ← mul_assoc, adelicScalar_mul_eq, show principalIdele₆ z⁻¹ * principalIdele₆ z = 1 by unfold principalIdele₆; rw [← map_mul, inv_mul_cancel, map_one], adelicScalar_one₂, one_mul]
  | trans x y w _ _ ih1 ih2 =>
    obtain ⟨z, hz⟩ := ih1
    obtain ⟨z', hz'⟩ := ih2
    refine ⟨z' * z, ?_⟩
    rw [hz', hz, ← mul_assoc, adelicScalar_mul_eq, show principalIdele₆ (z' * z) = principalIdele₆ z' * principalIdele₆ z from map_mul _ _ _]

theorem out_rel (g : GlobalChoices k) (x : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) :
    ∃ z : kˣ, ((Quot.mk _ x : g.RationalSymmetricSpaceModCenter N).out).1.1 = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * x.1.1 :=
  eqv_rel g (Relation.EqvGen.symm _ _ (Quot.eqvGen_exact (Quot.out_eq (Quot.mk _ x : g.RationalSymmetricSpaceModCenter N))))

theorem rationalMatrix_eq_of_out_eq (g : GlobalChoices k) (s : g.RationalSymmetricSpaceModCenter N) {X : Matrix (Fin N) (Fin N) k} (hX : IsUnit X) (h : s.out.1.1 = gQ X) :
    representativeRationalMatrix g s = X := by
  have hR := (MonoidHom.mem_range.mp s.out.1.2).choose_spec
  refine Matrix.ext fun i j => NumberField.AdeleRing.algebraMap_injective (𝓞 k) k ?_
  have e := congrArg (fun x : RamanujanSelberg.G k N => (x : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) (hR.trans h)
  rw [GeneralLinearGroup.map_apply, val_adelicOfRational hX, map_apply] at e
  exact e

theorem conj_rationalScalar (g : GlobalChoices k) (z : kˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal (n := N) N (principalIdele₆ z)) = RamanujanSelberg.blockScalarDiagonal (n := N) N (principalIdele₆ (Units.map (IsCMField.complexConj k).toRingEquiv.toRingHom.toMonoidHom z)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [GlobalChoices.bar]
  rw [GeneralLinearGroup.map_apply, adelicScalar_coe_eq_smul_one, adelicScalar_coe_eq_smul_one]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]; exact g.hc.2 _
  · simp [one_apply_ne hij]

theorem mul_complexConj_eq_one_of_inS_dia_mul (g : GlobalChoices k) {z : kˣ} {X : RamanujanSelberg.G k N} (hN : 0 < N) (hX : g.InAdelicSymmetricSpace X) (h : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * X)) :
    (z : k) * IsCMField.complexConj k z = 1 := by
  unfold GlobalChoices.InAdelicSymmetricSpace at hX h
  rw [show g.bar (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * X) = g.bar (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z)) * g.bar X from map_mul _ _ _, conj_rationalScalar,
    show RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * X * (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ (Units.map (IsCMField.complexConj k).toRingEquiv.toRingHom.toMonoidHom z)) * g.bar X)
      = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ (Units.map (IsCMField.complexConj k).toRingEquiv.toRingHom.toMonoidHom z)) * (X * g.bar X) by
      rw [mul_assoc, ← mul_assoc X, ← adelicScalar_comm_rank, mul_assoc, mul_assoc], hX, mul_one, adelicScalar_mul_eq] at h
  have e := congrArg (fun x : RamanujanSelberg.G k N => (x : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) ⟨0, hN⟩ ⟨0, hN⟩) h
  rw [adelicScalar_coe_eq_smul_one] at e
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Units.val_one] at e
  apply NumberField.AdeleRing.algebraMap_injective (𝓞 k) k
  rw [map_mul, map_one]
  exact e

end ArtinGaloisProofs.RankOrbits
