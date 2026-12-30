import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.TracePolynomialApproximation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc

def ConjugatePlacePairing {sp : Prop} (c d : PlaceSide sp → ℕ+ → ℂ) : ℂ := ∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * d (ConjugateSide sk.1) sk.2

theorem conjugateSide_conjugateSide {sp : Prop} (s : PlaceSide sp) : ConjugateSide (ConjugateSide s) = s := by
  unfold ConjugateSide
  by_cases h : sp
  · simp only [dif_pos h]; exact Subtype.ext (by simp)
  · simp only [dif_neg h]

theorem Qp_comm {sp : Prop} (c d : PlaceSide sp → ℕ+ → ℂ) : ConjugatePlacePairing d c = ConjugatePlacePairing c d := by
  let e : PlaceSide sp × ℕ+ ≃ PlaceSide sp × ℕ+ :=
    ⟨fun sk => (ConjugateSide sk.1, sk.2), fun sk => (ConjugateSide sk.1, sk.2), fun sk => by simp [conjugateSide_conjugateSide],
      fun sk => by simp [conjugateSide_conjugateSide]⟩
  unfold ConjugatePlacePairing
  rw [← e.tsum_eq]
  refine tsum_congr fun sk => ?_
  show d (ConjugateSide sk.1) sk.2 * c (ConjugateSide (ConjugateSide sk.1)) sk.2 = c sk.1 sk.2 * d (ConjugateSide sk.1) sk.2
  rw [conjugateSide_conjugateSide, mul_comm]

theorem summable_mul_conjugateSide {sp : Prop} (c d : PlaceSide sp → ℕ+ → ℂ) (hc : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖)
    (hd : Summable fun sk : PlaceSide sp × ℕ+ => ‖d sk.1 sk.2‖) :
    Summable fun sk : PlaceSide sp × ℕ+ => c sk.1 sk.2 * d (ConjugateSide sk.1) sk.2 := by
  refine Summable.of_norm_bounded (hc.mul_right (∑' sk : PlaceSide sp × ℕ+, ‖d sk.1 sk.2‖)) fun sk => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hd.le_tsum (ConjugateSide sk.1, sk.2) fun _ _ => norm_nonneg _) (norm_nonneg _)

theorem localFactorOnLocalGroup_sub {n : ℕ} {sp : Prop} (ζ : ℂ) (hζ : ‖ζ‖ = 1) (c d : PlaceSide sp → ℕ+ → ℂ)
    (hc : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖) (hd : Summable fun sk : PlaceSide sp × ℕ+ => ‖d sk.1 sk.2‖)
    (g : grp n sp) :
    LocalFactorOnLocalGroup n sp ζ (fun s k => c s k - d s k) g = LocalFactorOnLocalGroup n sp ζ c g * (LocalFactorOnLocalGroup n sp ζ d g)⁻¹ * exp (ConjugatePlacePairing c d - ConjugatePlacePairing d d) := by
  have hX : ∀ e : PlaceSide sp → ℕ+ → ℂ, Summable (fun sk : PlaceSide sp × ℕ+ => ‖e sk.1 sk.2‖) →
      Summable fun sk : PlaceSide sp × ℕ+ => e sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g := fun e he =>
    Summable.of_norm_bounded (g := fun sk : PlaceSide sp × ℕ+ => ‖e sk.1 sk.2‖ * (2 * n + 2)) (he.mul_right _)
      fun sk => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ArtinGaloisProofs.LocalTraceVariables.norm_PLX_le n sp ζ hζ _ _ g) (norm_nonneg _)
  have e1 : ∑' sk : PlaceSide sp × ℕ+, (c sk.1 sk.2 - d sk.1 sk.2) * LocalSideVariable n sp ζ sk.1 sk.2 g =
      ∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g -
        ∑' sk : PlaceSide sp × ℕ+, d sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g := by
    rw [← Summable.tsum_sub (hX c hc) (hX d hd)]; exact tsum_congr fun sk => by ring
  have e2 : ∑' sk : PlaceSide sp × ℕ+, (c sk.1 sk.2 - d sk.1 sk.2) * (c (ConjugateSide sk.1) sk.2 - d (ConjugateSide sk.1) sk.2) =
      ConjugatePlacePairing c c - ConjugatePlacePairing c d - ConjugatePlacePairing d c + ConjugatePlacePairing d d := by
    unfold ConjugatePlacePairing
    rw [← Summable.tsum_sub (summable_mul_conjugateSide c c hc hc) (summable_mul_conjugateSide c d hc hd),
      ← Summable.tsum_sub ((summable_mul_conjugateSide c c hc hc).sub (summable_mul_conjugateSide c d hc hd)) (summable_mul_conjugateSide d c hd hc),
      ← Summable.tsum_add (((summable_mul_conjugateSide c c hc hc).sub (summable_mul_conjugateSide c d hc hd)).sub (summable_mul_conjugateSide d c hd hc))
        (summable_mul_conjugateSide d d hd hd)]
    exact tsum_congr fun sk => by ring
  unfold LocalFactorOnLocalGroup
  rw [e1, e2, Qp_comm c d]
  rw [← exp_neg, ← exp_add, ← exp_add]
  congr 1
  unfold ConjugatePlacePairing; ring

theorem exp_conjugatePlacePairing_split {n : ℕ} {sp : Prop} (hsp : sp) (r r' : PlaceSide sp → Multiset ℂ) (y0 y1 x0 x1 : Fin n → ℂ)
    (h0 : ∀ k : ℕ, 1 ≤ k → ((r sF).map (· ^ k)).sum = ∑ i, y0 i ^ k)
    (h1 : ∀ k : ℕ, 1 ≤ k → ((r ⟨true, fun _ => hsp⟩).map (· ^ k)).sum = ∑ i, y1 i ^ k)
    (g0 : ∀ k : ℕ, 1 ≤ k → ((r' sF).map (· ^ k)).sum = ∑ i, x0 i ^ k)
    (g1 : ∀ k : ℕ, 1 ≤ k → ((r' ⟨true, fun _ => hsp⟩).map (· ^ k)).sum = ∑ i, x1 i ^ k)
    (hw1 : ∀ i j, ‖y0 i * x1 j‖ < 1) (hw2 : ∀ i j, ‖y1 i * x0 j‖ < 1) :
    exp (ConjugatePlacePairing (cR r) (cR r')) = (∏ i, ∏ j, (1 - y0 i * x1 j))⁻¹ * (∏ i, ∏ j, (1 - y1 i * x0 j))⁻¹ := by
  set sT : PlaceSide sp := ⟨true, fun _ => hsp⟩ with hsT
  have hpb1 : ConjugateSide (sF : PlaceSide sp) = sT := by unfold ConjugateSide; rw [dif_pos hsp]; rfl
  have hpb2 : ConjugateSide sT = (sF : PlaceSide sp) := by unfold ConjugateSide; rw [dif_pos hsp]; rfl
  have hmul : ∀ (k : ℕ+) (u v : Fin n → ℂ), (∑ i, u i ^ (k : ℕ)) / (Real.sqrt (k : ℕ) : ℂ) *
      ((∑ i, v i ^ (k : ℕ)) / (Real.sqrt (k : ℕ) : ℂ)) = (∑ i, ∑ j, (u i * v j) ^ (k : ℕ)) / (k : ℕ) := by
    intro k u v
    rw [div_mul_div_comm, sqrt_mul_sqrt_k, Finset.sum_mul_sum]
    simp only [mul_pow]
  have S : ConjugatePlacePairing (cR r) (cR r') = ∑ i, ∑ j, NegLogOneSub (y0 i * x1 j) + ∑ i, ∑ j, NegLogOneSub (y1 i * x0 j) := by
    unfold ConjugatePlacePairing
    rw [tsum_sides' _ (fun s => if s = sF then ∑ i, ∑ j, NegLogOneSub (y0 i * x1 j) else ∑ i, ∑ j, NegLogOneSub (y1 i * x0 j))
      fun s => ?_]
    · rw [sum_sides_true hsp]
      simp [sF]
    · by_cases hs : s = sF
      · subst hs
        rw [if_pos rfl]
        have e : ∀ k : ℕ+, cR r sF k * cR r' (ConjugateSide sF) k = (∑ i, ∑ j, (y0 i * x1 j) ^ (k : ℕ)) / (k : ℕ) := by
          intro k
          rw [hpb1]; unfold cR
          rw [h0 k k.pos, g1 k k.pos, hmul]
        simp only [e]
        exact hasSum_double (fun i j => y0 i * x1 j) hw1
      · rw [if_neg hs]
        obtain ⟨b, hb⟩ := s
        cases b
        · exact absurd (Subtype.ext rfl) hs
        have e : ∀ k : ℕ+, cR r ⟨true, hb⟩ k * cR r' (ConjugateSide ⟨true, hb⟩) k =
            (∑ i, ∑ j, (y1 i * x0 j) ^ (k : ℕ)) / (k : ℕ) := by
          intro k
          rw [show (⟨true, hb⟩ : PlaceSide sp) = sT from rfl, hpb2]; unfold cR
          rw [h1 k k.pos, g0 k k.pos, hmul]
        simp only [e]
        exact hasSum_double (fun i j => y1 i * x0 j) hw2
  rw [S, exp_add, exp_double _ hw1, exp_double _ hw2]

theorem exp_conjugatePlacePairing_inert {n : ℕ} {sp : Prop} (hsp : ¬ sp) (r r' : PlaceSide sp → Multiset ℂ) (y x : Fin n → ℂ)
    (h0 : ∀ k : ℕ, 1 ≤ k → ((r sF).map (· ^ k)).sum = ∑ i, y i ^ k)
    (g0 : ∀ k : ℕ, 1 ≤ k → ((r' sF).map (· ^ k)).sum = ∑ i, x i ^ k)
    (hw : ∀ i j, ‖y i * x j‖ < 1) :
    exp (ConjugatePlacePairing (cR r) (cR r')) = (∏ i, ∏ j, (1 - y i * x j))⁻¹ := by
  have hsF : ∀ s : PlaceSide sp, s = sF := by
    rintro ⟨b, hb⟩
    cases b
    · rfl
    · exact absurd (hb rfl) hsp
  have hpb : ConjugateSide (sF : PlaceSide sp) = sF := by unfold ConjugateSide; rw [dif_neg hsp]
  have hmul : ∀ (k : ℕ+) (u v : Fin n → ℂ), (∑ i, u i ^ (k : ℕ)) / (Real.sqrt (k : ℕ) : ℂ) *
      ((∑ i, v i ^ (k : ℕ)) / (Real.sqrt (k : ℕ) : ℂ)) = (∑ i, ∑ j, (u i * v j) ^ (k : ℕ)) / (k : ℕ) := by
    intro k u v
    rw [div_mul_div_comm, sqrt_mul_sqrt_k, Finset.sum_mul_sum]
    simp only [mul_pow]
  have S : ConjugatePlacePairing (cR r) (cR r') = ∑ i, ∑ j, NegLogOneSub (y i * x j) := by
    unfold ConjugatePlacePairing
    rw [tsum_sides' _ (fun _ => ∑ i, ∑ j, NegLogOneSub (y i * x j)) fun s => ?_]
    · rw [sum_sides_false hsp]
    · rw [hsF s]
      have e : ∀ k : ℕ+, cR r sF k * cR r' (ConjugateSide sF) k = (∑ i, ∑ j, (y i * x j) ^ (k : ℕ)) / (k : ℕ) := by
        intro k
        rw [hpb]; unfold cR
        rw [h0 k k.pos, g0 k k.pos, hmul]
      simp only [e]
      exact hasSum_double (fun i j => y i * x j) hw
  rw [S, exp_double _ hw]

end ArtinGaloisProofs.a12_l7n_triv7
