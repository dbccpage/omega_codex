import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HighestWeightCharacter.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CharacterCongruence.FermatLittleTheorem
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CharacterCongruence.UnitNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharCongruenceEmbeddings
open NumberField IsDedekindDomain
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinAllFieldsProofs.ResidualEigenfunction
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section gl
variable {R : Type} [CommRing R] {N : ℕ}

theorem inv_upper' (G : GL (Fin N) R) (hG : G.val.BlockTriangular id) :
    (G⁻¹ : GL (Fin N) R).val.BlockTriangular id := by
  let _ : Invertible G.val := Units.invertible G
  have : (G⁻¹ : GL (Fin N) R).val = G.val⁻¹ := by
    rw [Matrix.inv_eq_left_inv]
    exact congrArg Units.val (inv_mul_cancel G)
  rw [this]
  exact Matrix.blockTriangular_inv_of_blockTriangular hG

theorem inv_diag_entry' (G : GL (Fin N) R) (hG : G.val.BlockTriangular id) (i : Fin N) :
    (G⁻¹ : GL (Fin N) R).val i i * G.val i i = 1 := by
  have h1 : ((G⁻¹ : GL (Fin N) R).val * G.val) i i = 1 := by
    rw [show (G⁻¹ : GL (Fin N) R).val * G.val = 1 from congrArg Units.val (inv_mul_cancel G), Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · exact h1
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · rw [inv_upper' G hG h, zero_mul]
    · rw [hG h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
end gl

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem notMem_frame_places (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (w : Pl k) : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB :=
  Finset.notMem_empty w

theorem diag_v {w : Pl k} {N : ℕ} (σ : Emb p w) (b : GL (Fin N) (Fv k w)) (hK : b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N))
    (hU : b.val.BlockTriangular id) (i : Fin N) : Valued.v (b.val i i) = 1 := by
  have h := ArtinGaloisProofs.CoefficientPlaceEmbedding.int_integralGLSubgroup (ext σ) (fun x => valuation_le_one_iff_norm_completionEmbedding w σ.1 σ.2 x) b hK i i
  rw [Matrix.GeneralLinearGroup.map_apply, ← map_inv, Matrix.GeneralLinearGroup.map_apply] at h
  have h1 : Valued.v (b.val i i) ≤ 1 := (valuation_le_one_iff_norm_completionEmbedding w σ.1 σ.2 _).2 h.1
  have h2 : Valued.v ((b⁻¹ : GL (Fin N) (Fv k w)).val i i) ≤ 1 := (valuation_le_one_iff_norm_completionEmbedding w σ.1 σ.2 _).2 h.2
  have e : Valued.v ((b⁻¹ : GL (Fin N) (Fv k w)).val i i) * Valued.v (b.val i i) = 1 := by
    rw [← map_mul, inv_diag_entry' b hU i, map_one]
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((b⁻¹ : GL (Fin N) (Fv k w)).val i i) * Valued.v (b.val i i) := e.symm
    _ ≤ 1 * Valued.v (b.val i i) := by gcongr
    _ = Valued.v (b.val i i) := one_mul _

theorem glAt_ext (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {w : Pl k} (σ : Emb p w)
    (i : Fin (2 * n + 1)) :
    IntegralHighestWeightModel.glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) σ.1 g i i =
      ext σ (((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl (notMem_frame_places unr so w) (prW w g.1)).val i i) := by
  rcases σ with ⟨σ, rfl⟩
  rw [IntegralHighestWeightModel.glAt, dif_pos (notMem_frame_places unr so _)]
  rfl

theorem c1 (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ)
    [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k))
    (H : ThetaMeasures.CharacterCongruences.HighestWeightCharacterHypotheses k n p ι κ l W₀ P) : ThetaMeasures.CharacterCongruences.C1 k n unr so p ι l P := by
  intro g hUp hInt
  have hP := H.half
  change IsNearOne₂ (IntegralHighestWeightModel.chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P g)
  have e : IntegralHighestWeightModel.chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P g = ∏ w ∈ P, ∏ σ : Emb p w,
      ∏ i, IntegralHighestWeightModel.glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) σ.1 g i i ^ l.a (ι.toRingHom.comp σ.1) i :=
    prod_padicEmbedding (n := n) ι hP (fun σ => ∏ i, IntegralHighestWeightModel.glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) σ g i i ^ l.a (ι.toRingHom.comp σ) i)
  rw [e]
  refine IsNearOne₂.prod _ _ fun w hw => ?_
  have hpw : (p : 𝓞 k) ∈ w.asIdeal := (hP.mem w hw).1
  obtain ⟨-, hq, hz⟩ := H.over_p w hpw
  rcases isEmpty_or_nonempty (Emb p w) with he | hne
  · rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact IsNearOne₂.one
  obtain ⟨σ₀⟩ := hne
  set b := (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl (notMem_frame_places unr so w) (prW w g.1) with hbdef
  have hK : b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) :=
    ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_spl w (notMem_frame_places unr so w) _).1 (hInt w hpw)
  have hU : b.val.BlockTriangular id := hUp w hw (notMem_frame_places unr so w)
  have hv : ∀ i, Valued.v (b.val i i) = 1 := diag_v σ₀ b hK hU
  simp_rw [glAt_ext unr so g _ _]
  set Y : Emb p w → Fin (2 * n + 1) → AutomorphyLiftingStatement.Ql p := fun σ i => ext σ (b.val i i) ^ (-((n : ℤ) - (i : ℕ))) with hY
  have hY0 : ∀ σ i, Y σ i ≠ 0 := fun σ i => zpow_ne_zero _ (fun h0 => by
    have := ext_norm_one σ (hv i); rw [h0, norm_zero] at this; exact zero_ne_one this)
  have hX : ∀ (σ : Emb p w) (i : Fin (2 * n + 1)),
      IsNearOne₂ (ext σ (b.val i i) ^ l.a (ι.toRingHom.comp σ.1) i * (Y σ i)⁻¹) := by
    intro σ i
    have hy0 : ext σ (b.val i i) ≠ 0 := fun h0 => by
      have := ext_norm_one σ (hv i); rw [h0, norm_zero] at this; exact zero_ne_one this
    obtain ⟨t, ht⟩ := H.wt_cong (ι.toRingHom.comp σ.1) i
    have hc : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_pow, Nat.cast_one]
    have e2 : ext σ (b.val i i) ^ l.a (ι.toRingHom.comp σ.1) i * (Y σ i)⁻¹ =
        (ext σ (b.val i i) ^ (p ^ 2 - 1)) ^ t := by
      rw [hY]
      simp only
      rw [← zpow_neg, neg_neg, ← zpow_add₀ hy0, ht, ← hc, zpow_mul, zpow_natCast]
    rw [e2]
    exact (pow_near hq σ (hv i)).zpow t
  have e3 : (∏ σ : Emb p w, ∏ i, ext σ (b.val i i) ^ l.a (ι.toRingHom.comp σ.1) i) =
      (∏ σ : Emb p w, ∏ i, (ext σ (b.val i i) ^ l.a (ι.toRingHom.comp σ.1) i * (Y σ i)⁻¹)) *
        ∏ i, EmbeddingProductAbove p w (b.val i i) ^ (-((n : ℤ) - (i : ℕ))) := by
    have e4 : ∏ i, EmbeddingProductAbove p w (b.val i i) ^ (-((n : ℤ) - (i : ℕ))) = ∏ σ : Emb p w, ∏ i, Y σ i := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [EmbeddingProductAbove, Finset.prod_zpow]
    rw [e4, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inv_mul_cancel_right₀ (hY0 σ i)]
  rw [e3]
  refine IsNearOne₂.mul (IsNearOne₂.prod _ _ fun σ _ => IsNearOne₂.prod _ _ fun i _ => hX σ i) (IsNearOne₂.prod _ _ fun i _ => ?_)
  exact (nr_Nw_of_valued_eq_one hz (hv i)).zpow _

end ArtinAllFieldsProofs.CharCongruenceEmbeddings
