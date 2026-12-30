import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.Parametrisation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem Psi_inj (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) {p p' : GL (Fin r) k × RankSectionQuotient k N r}
    (h : Psi g hN p = Psi g hN p') : p = p' := by
  obtain ⟨z, hz⟩ := eqv_rel g (Quot.eqvGen_exact h)
  have hu := isUnit_Mq hN p.1 p.2
  have hu' := isUnit_Mq hN p'.1 p'.2
  have hzu : IsUnit ((z : k) • RankOrbitPointOnQuotient p.1 p.2) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_smul]; exact (z.isUnit.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hu))
  have e : RankOrbitPointOnQuotient p'.1 p'.2 = (z : k) • RankOrbitPointOnQuotient p.1 p.2 := eq_of_gQ_eq_of_isUnit hu' hzu (by rw [gQ_smul_eq_dia_mul hu]; exact hz)
  rw [Mq_eq_Mm_out, Mq_eq_Mm_out] at e
  have hy := p.2.out.2
  have hy' := p'.2.out.2
  obtain ⟨-, ha, hst, hyy⟩ := act_inj (cmComplexConjugation k) hN hy' hy (inv_mul_of_isRankSectionMatrix hy') (inv_mul_of_isRankSectionMatrix hy)
    ((Matrix.isUnit_iff_isUnit_det _).mp p'.1.isUnit) e
  refine Prod.ext (Units.ext ha.symm) ?_
  rw [← Quot.out_eq p.2, ← Quot.out_eq p'.2]
  exact (Quot.sound ⟨_, hst, hyy⟩).symm

theorem Psi_surj (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) (s : g.RationalSymmetricSpaceModCenter N) (hs : s ∈ RkSet g N r) :
    ∃ p, Psi g hN p = s := by
  obtain ⟨u, v, z, a, hu, hvu, hz, ha, h⟩ := hs
  obtain ⟨y, w, a', hy, hwy, ha', hM⟩ := act_surj (cmComplexConjugation k) hN hu hvu hz (rationalMatrix_mem_symmetricSpace_complexConj g s) h
  have hw : w = y⁻¹ := (inv_eq_left_inv hwy).symm
  set A : GL (Fin r) k := ((Matrix.isUnit_iff_isUnit_det a').mpr ha').unit with hA
  have hAv : A.val = a' := rfl
  refine ⟨(A, Quot.mk _ ⟨y, hy⟩), ?_⟩
  rw [← Quot.out_eq s]
  apply Quot.sound
  have hz0 : z ≠ 0 := ne_zero_of_norm hz
  refine ⟨Units.mk0 z hz0, ?_⟩
  have hMm : RankOrbitPointOnQuotient A (Quot.mk _ ⟨y, hy⟩ : RankSectionQuotient k N r) = RankOrbitPoint A y := rfl
  have hu' := isUnit_Mm hN A hy
  show s.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ (Units.mk0 z hz0)) * gQ (RankOrbitPointOnQuotient A (Quot.mk _ ⟨y, hy⟩ : RankSectionQuotient k N r))
  rw [out_eq_adelicOfRational_rationalMatrix, hMm]
  show gQ (representativeRationalMatrix g s) = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (Units.mk0 z hz0)) * gQ (RankOrbitPoint A y)
  rw [← gQ_smul_eq_dia_mul hu', Units.val_mk0]
  congr 1
  rw [hM, hw]
  rfl

def eqv (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) : GL (Fin r) k × RankSectionQuotient k N r ≃ RkSet g N r :=
  Equiv.ofBijective (fun p => ⟨Psi g hN p, Psi_mem g hN p⟩)
    ⟨fun p p' h => Psi_inj g hN (congrArg Subtype.val h), fun s => by
      obtain ⟨p, hp⟩ := Psi_surj g hN s.1 s.2
      exact ⟨p, Subtype.ext hp⟩⟩

theorem rkA (g : GlobalChoices k) {r : ℕ} (hN : 2 * r < N) (Φ : RamanujanSelberg.G k N → ℂ) (hcc : ∀ x, g.c (g.c x) = x)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s) (u : RamanujanSelberg.G k N) :
    ∑' s : RkSet g N r, Φ (g.act s.1.out.1.1 u) =
      ∑' p : GL (Fin r) k × RankSectionQuotient k N r, Φ (g.act (gQ (sCirc (cmComplexConjugation k) N r p.1.val)) (gQ p.2.out.1 * u)) := by
  rw [← (eqv g hN).tsum_eq (fun s : RkSet g N r => Φ (g.act s.1.out.1.1 u))]
  congr 1
  funext p
  obtain ⟨z, hz, -, hout⟩ := rationalMatrix_parametrisation_eq_smul g hN p
  have hsC : IsUnit (sCirc (cmComplexConjugation k) N r p.1.val) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse (rankRepresentative_mem_symmetricSpace (cmComplexConjugation k) hN ((Matrix.isUnit_iff_isUnit_det _).mp p.1.isUnit)))
  show Φ (g.act (Psi g hN p).out.1.1 u) = _
  rw [hout, act_scalar_mul_eq_scalar_mul_act, hZ _ z (act_mem_symmetricSpace_of_mem g hcc (adelicOfRational_mem_symmetricSpace g (inS_Mq hN p.1 p.2)) u) hz, Mq_eq_Mm_out]
  unfold RankOrbitPoint
  rw [act_split g hsC (inv_mul_of_isRankSectionMatrix p.2.out.2) u]

end ArtinGaloisProofs.RankOrbits
