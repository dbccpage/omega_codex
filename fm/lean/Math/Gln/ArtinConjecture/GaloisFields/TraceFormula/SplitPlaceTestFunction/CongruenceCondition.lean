import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.Homomorphism
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.SplitSupportComparison
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem v_absNorm_lt (w : RamanujanSelberg.Pl k) : Valued.v ((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k) < 1 := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k) =
      (((Ideal.absNorm w.asIdeal : ℕ) : k) : w.adicCompletion k) := by
    rw [← map_natCast (algebraMap k (w.adicCompletion k))]; rfl
  have h2 : (((Ideal.absNorm w.asIdeal : ℕ) : k)) = algebraMap (𝓞 k) k ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) :=
    (map_natCast _ _).symm
  rw [h1, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', h2]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 (Ideal.absNorm_mem _)

theorem v_le_iff {w : RamanujanSelberg.Pl k} (x y : w.adicCompletion k) : Valued.v x ≤ Valued.v y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_le_coe]
  exact ((WithZeroMulInt.toNNReal_strictMono (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w)).le_iff_le).symm

theorem v_le_one_iff {w : RamanujanSelberg.Pl k} (x : w.adicCompletion k) : Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  have := v_le_iff x 1
  rwa [map_one, norm_one] at this

theorem norm_absNorm_le (w : RamanujanSelberg.Pl k) :
    ‖((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  have h := v_absNorm_lt w
  have h2 : ‖((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k)‖ < 1 := by
    rw [FinitePlace.norm_def]
    exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w)).2 h
  exact (SymplecticTransfer.norm_lt_one_iff _).1 h2

theorem norm_natCast_pow_le_of_absNorm_eq (w : RamanujanSelberg.Pl k) {q : ℕ} (hq : Ideal.absNorm w.asIdeal = q) (a : ℕ) :
    ‖((q ^ a : ℕ) : w.adicCompletion k)‖ ≤ (q : ℝ) ^ (-(a : ℤ)) := by
  subst hq
  rw [Nat.cast_pow, norm_pow, zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_absNorm_le w) a

theorem det_norm_le {w : RamanujanSelberg.Pl k} {r : ℕ} (A : Matrix (Fin r) (Fin r) (w.adicCompletion k))
    (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  let A' : Matrix (Fin r) (Fin r) (w.adicCompletionIntegers k) := fun i j =>
    ⟨A i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ((v_le_one_iff _).2 (h i j))⟩
  have e : A = A'.map (w.adicCompletionIntegers k).subtype := by
    ext i j; rfl
  have hd := RingHom.map_det (w.adicCompletionIntegers k).subtype A'
  rw [RingHom.mapMatrix_apply] at hd
  rw [e, ← hd]
  exact (v_le_one_iff _).1 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (A'.det).2)

def PlaceCongruenceCondition {w : RamanujanSelberg.Pl k} {N : ℕ} (M : Matrix (Fin N) (Fin N) (w.adicCompletion k)) (q a : ℕ) : Prop :=
  (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1 ∧ ∀ i j, ‖(M - 1) i j‖ ≤ (q : ℝ) ^ (-(a : ℤ))

theorem congruent_one_of_placeCongruenceCondition {w : RamanujanSelberg.Pl k} {N : ℕ} {M : Matrix (Fin N) (Fin N) (w.adicCompletion k)} {a : ℕ}
    (h : PlaceCongruenceCondition M (Ideal.absNorm w.asIdeal) a) : ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := LocalCorrespondence.lf w) M a := h

theorem placeCongruenceCondition_of_valued_sub_one_le (w : RamanujanSelberg.Pl k) {q : ℕ} (hq : Ideal.absNorm w.asIdeal = q) {N a : ℕ} (U : GL (Fin N) (w.adicCompletion k))
    (hU : U ∈ RamanujanSelberg.KO w N) (hb : ∀ i j, Valued.v ((U.val - 1) i j) ≤ Valued.v (((q ^ a : ℕ)) : w.adicCompletion k)) :
    PlaceCongruenceCondition U.val q a := by
  have hint : ∀ V : GL (Fin N) (w.adicCompletion k), V ∈ RamanujanSelberg.KO w N → ∀ i j, ‖V.val i j‖ ≤ 1 := by
    rintro V ⟨V', rfl⟩ i j
    exact (v_le_one_iff _).1 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (V'.val i j).2)
  refine ⟨hint U hU, ?_, fun i j => ((v_le_iff _ _).1 (hb i j)).trans (norm_natCast_pow_le_of_absNorm_eq w hq a)⟩
  have h1 := det_norm_le _ (hint U hU)
  have h2 := det_norm_le _ (hint _ (inv_mem hU))
  have h3 : ‖U.val.det‖ * ‖(U⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg U.val.det, norm_nonneg (U⁻¹).val.det]
end ArtinGaloisProofs.SplitSupportComparison
