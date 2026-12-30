import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.TwistHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GlobalIdentification.DeterminantCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.GammaComparison
set_option autoImplicit false
open NumberField Filter Complex
noncomputable section
namespace ArtinGaloisProofs.LocalStrongMultiplicityOne₂
open ArtinGalois.Aut ArtinGalois.Pair
open LocalCorrespondence (lf)

section
variable {F : Type} [Field F] [NumberField F]

theorem residueCard_complex_ne_zero₂ (u : RamanujanSelberg.Pl F) : ((RamanujanSelberg.q u : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (ArtinGaloisProofs.WeakTransferDataEquality.q_pos u).ne'

theorem tw_param (f g : RamanujanSelberg.Form F) (t : ℝ) (h : ArtinGalois.AutomorphicAnalyticInputs.Tw f g t) :
    ∀ᶠ u in cofinite, ∀ a b, RamanujanSelberg.Sat u f.φ a → RamanujanSelberg.Sat u g.φ b →
      b = a.map (fun x => ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * x) := by
  have h' : ∀ᶠ u in cofinite, ∀ m, 0 < m →
      cuspFormDatum g u m = cuspFormDatum f u m * ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-(t * I * m)) := h
  filter_upwards [h'] with u hu a b ha hb
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hb) ?_ fun m hm => ?_
  · intro h0
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h0
    rcases mul_eq_zero.1 hy0 with h1 | h1
    · exact (Complex.cpow_ne_zero_iff.2 (Or.inl (residueCard_complex_ne_zero₂ u))) h1
    · exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha (h1 ▸ hy)
  · have e := hu m hm
    simp only [cuspFormDatum, ArtinGaloisProofs.e_tw.sat_eq g.cusp.ne hb, ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne ha] at e
    rw [e, ArtinGaloisProofs.e_tw.ps_mul]
    have hs : ps {((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((t : ℂ) * I))} m = (((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((t : ℂ) * I))) ^ m := by
      simp [ps]
    rw [hs, ← Complex.cpow_nat_mul]
    ring_nf

end

theorem iso_tw {x : LocalCorrespondence.LF} {n : ℕ} {A B C D : LocalCorrespondence.WD x n} (c : x.W → ℂ) (h1 : A.Iso B) (X : GL (Fin n) ℂ)
    (hN : D.N * X.val = X.val * B.N) (hρ : ∀ w, D.ρ w * X.val = c w • (X.val * B.ρ w)) (h2 : D.Iso C) :
    ∃ Y : GL (Fin n) ℂ, C.N * Y.val = Y.val * A.N ∧ ∀ w, C.ρ w * Y.val = c w • (Y.val * A.ρ w) := by
  obtain ⟨X1, a1, b1⟩ := h1
  obtain ⟨X2, a2, b2⟩ := h2
  refine ⟨X2 * X * X1, ?_, fun w => ?_⟩
  · simp only [Units.val_mul]
    calc C.N * (X2.val * X.val * X1.val) = (C.N * X2.val) * X.val * X1.val := by simp only [mul_assoc]
      _ = X2.val * (D.N * X.val) * X1.val := by rw [a2]; simp only [mul_assoc]
      _ = X2.val * X.val * (B.N * X1.val) := by rw [hN]; simp only [mul_assoc]
      _ = _ := by rw [a1]; simp only [mul_assoc]
  · simp only [Units.val_mul]
    calc C.ρ w * (X2.val * X.val * X1.val) = (C.ρ w * X2.val) * X.val * X1.val := by simp only [mul_assoc]
      _ = X2.val * (D.ρ w * X.val) * X1.val := by rw [b2]; simp only [mul_assoc]
      _ = X2.val * (c w • (X.val * B.ρ w)) * X1.val := by rw [hρ]
      _ = c w • (X2.val * X.val * (B.ρ w * X1.val)) := by
          rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by rw [b1]; simp only [mul_assoc]

theorem isSum_of {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (s : ℂ) (Y : GL (Fin n) ℂ)
    (hN : U.N * Y.val = Y.val * V.N) (hρ : ∀ w, U.ρ w * Y.val = LocalCorrespondence.LF.nrm s w • (Y.val * V.ρ w)) :
    LocalCorrespondence.WD.IsSum (fun _ : Fin 1 => V) (fun _ => s) U := by
  refine ⟨by simp, fun _ => Y.val, ?_, fun _ => ⟨hN, hρ⟩⟩
  have hr : LinearMap.range (Y.val.mulVecLin) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ⟨Matrix.mulVec (Y⁻¹ : GL (Fin n) ℂ).val v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Y.mul_inv, Matrix.one_mulVec]
  rw [iSup_const, hr]

end ArtinGaloisProofs.LocalStrongMultiplicityOne₂
