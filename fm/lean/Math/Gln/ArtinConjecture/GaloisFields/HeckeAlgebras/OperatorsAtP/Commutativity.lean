import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.GlobalFactorization
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation ArtinGaloisProofs.LevelSubgroupCompactOpen
open NumberField IsDedekindDomain
section fin
variable {B : Base} {D : Datum B}

lemma pPart_mul (x y : FiniteAdelicGL₁₁ D) : pPart D (x * y) = pPart D x * pPart D y := by
  funext w'; simp [pPart, map_mul]

lemma sc_comm {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (DworkFamily.St.Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] (r r' : DworkFamily.St.Ql B.p) (g g' : PadicGeneralLinearProduct D) (hg : g * g' = g' * g)
    (v : TensorProduct O A Lt) :
    scAct D Lt A r g (scAct D Lt A r' g' v) = scAct D Lt A r' g' (scAct D Lt A r g v) := by
  by_cases h1 : ∀ x ∈ Lt, (r • WeylModulePadicRepresentation W g) x ∈ Lt
  · by_cases h2 : ∀ x ∈ Lt, (r' • WeylModulePadicRepresentation W g') x ∈ Lt
    · rw [scAct_eq Lt A r g h1, scAct_eq Lt A r' g' h2]
      refine baseChange_comm_of_comp_eq _ _ _ ?_ v
      apply LinearMap.ext; intro x; apply Subtype.ext
      show (r • WeylModulePadicRepresentation W g) ((r' • WeylModulePadicRepresentation W g') x.1) = (r' • WeylModulePadicRepresentation W g') ((r • WeylModulePadicRepresentation W g) x.1)
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        map_smul, coefficientRep_mul_apply, coefficientRep_mul_apply, hg, smul_comm]
    · have e : scAct D Lt A r' g' = 0 := dif_neg h2
      rw [e]; simp
  · have e : scAct D Lt A r g = 0 := dif_neg h1
    rw [e]; simp

lemma zMa_comm (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) {w : RamanujanSelberg.Pl D.K}
    {π π' : w.adicCompletion D.K} {t t' : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (zd w π)) t)
    (ht' : IsLocAt D w (Matrix.diagonal (zd w π')) t') (hc : t * t' = t' * t) (v : LatticeCoefficientModule D c W0 n 𝔞) :
    normalizedActionOnCoefficients D c W0 n 𝔞 w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π' v) = normalizedActionOnCoefficients D c W0 n 𝔞 w π' (normalizedActionOnCoefficients D c W0 n 𝔞 w π v) := by
  by_cases hp : (B.p : 𝓞 D.K) ∈ w.asIdeal
  · have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
      isZ_unique (Classical.epsilon_spec ⟨_, isZ_pPart hp ht⟩) (isZ_pPart hp ht)
    have hz' : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π') = pPart D t' :=
      isZ_unique (Classical.epsilon_spec ⟨_, isZ_pPart hp ht'⟩) (isZ_pPart hp ht')
    have e1 : normalizedActionOnCoefficients D c W0 n 𝔞 w π = scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹
        (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π)) := dif_pos hp
    have e2 : normalizedActionOnCoefficients D c W0 n 𝔞 w π' = scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π')⁻¹
        (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π')) := dif_pos hp
    rw [e1, e2, hz, hz']
    exact sc_comm _ _ _ _ _ _ (by rw [← pPart_mul, hc, pPart_mul]) v
  · have e1 : normalizedActionOnCoefficients D c W0 n 𝔞 w π = 0 := dif_neg hp
    have e2 : normalizedActionOnCoefficients D c W0 n 𝔞 w π' = 0 := dif_neg hp
    rw [e1, e2]

lemma d_mem {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {π π' : w.adicCompletion D.K} (hu : IsUnif π)
    (hu' : IsUnif π') {t t' : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (zd w π)) t)
    (ht' : IsLocAt D w (Matrix.diagonal (zd w π')) t') : t⁻¹ * t' ∈ LevelSubgroup D n cc := by
  have hπ0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hu
  refine mem_levelSubgroup_of hw (LevelSubgroup D n cc).one_mem
    (fun w' h => by rw [map_mul, map_inv, ht.2 w' h, ht'.2 w' h, map_one, inv_one, mul_one]) ?_
  have hval : (atW D w (t⁻¹ * t')).val = Matrix.diagonal fun j => (zd w π j)⁻¹ * zd w π' j := by
    rw [map_mul, map_inv, Units.val_mul, ArtinGaloisProofs.DoubleCosetSumOperator.inv_val_diag _ _ ht.1 (zd_ne hπ0), ht'.1,
      Matrix.diagonal_mul_diagonal]
  have he : ∀ j, Valued.v ((zd w π j)⁻¹ * zd w π' j) = 1 := by
    intro j; unfold IsUnif at hu hu'; unfold zd; split_ifs <;> simp [hu, hu']
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  refine ⟨ArtinGaloisProofs.DoubleCosetSumOperator.mem_integralPoints_of_diagonal_unit _ _ hval he, fun i j hij => ?_⟩
  have hb : blk D w (D.N - 1) i j := hij
  have hne : i ≠ j := by
    rw [blk_iff] at hb
    split_ifs at hb
    · exact fun e => hb.2 (e ▸ hb.1)
    · exact fun e => hb.1 (e.trans hb.2)
  rw [hval, Matrix.diagonal_apply_ne _ hne]; simp

end fin
end ArtinGaloisProofs.LevelConjugateDecomposition

namespace ArtinGalois.Fam
open ArtinGaloisProofs.LevelConjugateDecomposition ArtinGaloisProofs.UOperatorCommutation

theorem upOperatorsCommuteForUniformisers_holds : ArtinGalois.Fam.UpOperatorsCommuteForUniformisers := by
  unfold ArtinGalois.Fam.UpOperatorsCommuteForUniformisers
  intro B D c W0 n 𝔞 cc ψ ψ' w π π' hop hw hψ hψ'
  obtain ⟨hu, hψf⟩ := hψ
  obtain ⟨hu', hψ'f⟩ := hψ'
  have hπ0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hu
  have hπ0' := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hu'
  obtain ⟨t, ht⟩ := exists_loc w (CentralDiagonalElement w π hπ0)
  obtain ⟨t', ht'⟩ := exists_loc w (CentralDiagonalElement w π' hπ0')
  change IsLocAt D w (Matrix.diagonal (zd w π)) t at ht
  change IsLocAt D w (Matrix.diagonal (zd w π')) t' at ht'
  have hd : t⁻¹ * t' ∈ LevelSubgroup D n cc := d_mem hw hu hu' ht ht'
  have htd : t * (t⁻¹ * t') = t' := mul_inv_cancel_left t t'
  have hcomm : t * t' = t' * t := by
    have h1 := loc_mul ht ht'
    have h2 := loc_mul ht' ht
    rw [Matrix.diagonal_mul_diagonal] at h1 h2
    have e : (fun i => zd w π i * zd w π' i) = (fun i => zd w π' i * zd w π i) := funext fun i => mul_comm _ _
    rw [e] at h1
    exact locAt_unique h1 h2
  have hdt : t * (t⁻¹ * t')⁻¹ * t⁻¹ = (t⁻¹ * t')⁻¹ := by
    have h3 : t'⁻¹ * t = t * t'⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
    rw [mul_inv_rev, inv_inv]
    calc t * (t'⁻¹ * t) * t⁻¹ = t * t'⁻¹ := by group
      _ = t'⁻¹ * t := h3.symm
  have hA := comm_z c W0 n 𝔞 cc hop.2.2 w π hπ0 t ht
  have hA' : Comm D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) (t * (t⁻¹ * t')) (normalizedActionOnCoefficients D c W0 n 𝔞 w π') := by
    rw [htd]; exact comm_z c W0 n 𝔞 cc hop.2.2 w π' hπ0' t' ht'
  obtain ⟨Rs, hR, hP⟩ := exists_good (LevelSubgroup D n cc) (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).2.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).2.2 t
    (exists_level_factorization hop.2.1 hw hu ht)
  refine op_comm hd hA hA' ?_ ?_ hR hP ψ ψ' (hψf t ht) (by rw [htd]; exact hψ'f t' ht')
  · intro v
    have hmem : t * (((⟨_, hd⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) * t⁻¹ ∈ LevelSubgroup D n cc := by
      show t * (t⁻¹ * t')⁻¹ * t⁻¹ ∈ LevelSubgroup D n cc
      rw [hdt]; exact (LevelSubgroup D n cc).inv_mem hd
    rw [hA _ hmem]
    congr 2
    apply Subtype.ext
    exact hdt
  · intro v
    exact zMa_comm c W0 n 𝔞 ht ht' hcomm v

end ArtinGalois.Fam
