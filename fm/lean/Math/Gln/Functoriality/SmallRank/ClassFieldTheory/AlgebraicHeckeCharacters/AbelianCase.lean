import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.FromIdeleCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.AlgebraicHeckeCharacter
open AutomorphicRepresentationsGL (Hecke)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
open EllipticTateModule (GoodAt normOfPlaceUnder IsEllipticCurveOver)
variable {k : Fld} [NumberField k] {W : WeierstrassCurve Qb} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}

theorem pure_wt (hB : EllipticTateModule.T.GoodReductionBasics) [IsCMField k] (σ : Qb →+* ℂ) (h : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k W Φ μ) (hO : IsEllipticCurveOver k W)
    (τ : k →+* ℂ) : wt σ Φ τ + wt σ Φ (AutomorphicRepresentationsGL.conjugation₂ τ) = 1 := by
  obtain ⟨P, b, hP, -, gd⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.exists_goodAt_prime (l := 2) hB hO
  obtain ⟨-, -, m, s⟩ := good_vals σ h hP gd
  have b2 : (b : ℝ) ^ 2 ≤ 4 * (normOfPlaceUnder k P : ℝ) := by exact_mod_cast ((hB k W hO).2 P b hP gd).2.2.1
  have n := EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.norm_sq_eq_of_discriminant_nonpos (a := b) (q := normOfPlaceUnder k P) (by rw [s]; simp) (by rw [m]; simp) b2
  exact EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.add_conj_eq_one_of_norm_sq_eq (alg_A σ h) hP n τ

theorem normalised_roots_mul_and_add {q : ℕ} (hq : 0 < q) {A B : ℂ} {a : ℤ} (m : A * B = q) (s : A + B = a) :
    ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * A) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * B) = 1 ∧
    ((√(q : ℝ) : ℝ) : ℂ) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * A + (((√(q : ℝ))⁻¹ : ℝ) : ℂ) * B) = a := by
  have s0 : (√(q : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  have s1 : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s0
  have s2 : ((√(q : ℝ) : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  push_cast
  constructor
  · rw [mul_mul_mul_comm, m, ← s2]
    field_simp
  · rw [← mul_add, ← s]
    field_simp

end ModularityOverCMFields.AlgebraicHeckeCharacter

namespace ModularityOverCMFields.M

theorem muAb (hI : EllipticTateModule.UnitaryHeckeCharacterCM.T.InducedSumInfinitesimalChar) : ModularityOverCMFields.M.MuAb := by
  intro k _ _ W Φ μ hO h
  let σ : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom
  have pr := AlgebraicHeckeCharacter.pure_wt EllipticTateModule.L.goodReductionBasics₂ σ h hO
  have al := AlgebraicHeckeCharacter.alg_A σ h
  have al' := AlgebraicHeckeCharacter.alg_B σ h
  have bin : ∀ τ, AlgebraicHeckeCharacter.wt σ Φ τ = 0 ∨ AlgebraicHeckeCharacter.wt σ Φ τ = 1 := fun τ => by
    unfold AlgebraicHeckeCharacter.wt; split_ifs <;> simp
  have pr' : ∀ τ, (1 - AlgebraicHeckeCharacter.wt σ Φ τ) + (1 - AlgebraicHeckeCharacter.wt σ Φ (AutomorphicRepresentationsGL.conjugation₂ τ)) = 1 := fun τ => by linarith [pr τ]
  have uχ : (EllipticTateModule.UnitaryHeckeCharacterCM.hf (AlgebraicHeckeCharacter.etaA σ h)).cusp.Unitary := AutomorphicRepresentationsGL.Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al pr)
  have uχ' : (EllipticTateModule.UnitaryHeckeCharacterCM.hf (AlgebraicHeckeCharacter.heckeCharacterOfAlgebraicMulAbsInv σ h)).cusp.Unitary := AutomorphicRepresentationsGL.Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al' pr')
  refine ⟨{AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf (AlgebraicHeckeCharacter.etaA σ h)).cusp one_pos, AutomorphicTensorProduct.cf (EllipticTateModule.UnitaryHeckeCharacterCM.hf (AlgebraicHeckeCharacter.heckeCharacterOfAlgebraicMulAbsInv σ h)).cusp one_pos},
    fun π m => ?_, fun c m => ?_, by simp [AutomorphicTensorProduct.rank]; rfl, hI.2 k _ _ _ al al' bin pr, fun P hP a hg => ?_⟩
  · rcases Multiset.mem_cons.1 m with rfl | m
    · exact uχ
    · rw [Multiset.mem_singleton.1 m]; exact uχ'
  · rcases Multiset.mem_cons.1 m with rfl | m
    · rfl
    · rw [Multiset.mem_singleton.1 m]
  · obtain ⟨u, u', m, s⟩ := AlgebraicHeckeCharacter.good_vals σ h hP hg
    have v := AlgebraicHeckeCharacter.normalised_roots_mul_and_add (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP) m s
    refine ⟨fun π m => ?_, _, _, ?_, v.1, v.2⟩
    · rcases Multiset.mem_cons.1 m with rfl | m
      · exact EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.sph_hf (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u)
      · rw [Multiset.mem_singleton.1 m]; exact EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.sph_hf (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u')
    · have s1 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u)
      have s2 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unr u')
      rw [EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.hf_unif, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP] at s1 s2
      simp only [AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
      rw [s1, s2]
      rfl

end ModularityOverCMFields.M
