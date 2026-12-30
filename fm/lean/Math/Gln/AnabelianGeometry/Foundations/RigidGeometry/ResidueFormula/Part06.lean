import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.NormBounds
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section T
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem residue_log_mul_eq_residue_mul_logDeriv (hN3 : N3) (hL1 : L1) (hL3 : L3) (hR1 : R1) (x η₀ η₁ la : S.K) (hx : x ∈ S.C.A) (ux : U1 x)
    (h01 : η₀ = η₁ + S.C.de la) (h0A : ∀ y ∈ S.C.A, S.C.re (y * η₀) = 0) :
    S.C.re (lo l x * η₁) = S.C.re (la * LaurentLogarithmicDerivative S.C x) := by
  have hQl := bundledCover_splitting_padic_condition hL3 S
  have hlx : lo l x ∈ S.C.A := ((hN3 l S.K S.C.toCe hQl).1 x ux).2.2.1 hx
  have h1 : η₁ = η₀ - S.C.de la := by rw [h01]; ring
  have hde := laurent_deriv_mul S.C hL1 (lo l x) la
  have hre0 : S.C.re (S.C.de (lo l x * la)) = 0 := ((hL1 r ℂ_[l] S.K S.C.toLr).2.1 (lo l x * la) 1).2.2.2
  rw [hde, laurentResidue_add S.C] at hre0
  have hdl : S.C.de (lo l x) = LaurentLogarithmicDerivative S.C x := by
    have hR := (hR1 l r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C hQl).1 x ux
    have hu : IsUnit x := isUnit_of_oneUnit₂ S.C x ux
    unfold LaurentLogarithmicDerivative
    rw [← hR, mul_comm x, mul_assoc, Ring.mul_inverse_cancel x hu, mul_one]
  rw [h1, mul_sub, laurent_re_sub, h0A _ hlx, zero_sub, ← hdl]
  linear_combination -hre0


theorem prime_pow_nsmul_sum_eq_neg_residue_log_mul (hN3 : N3) (hL3 : L3) (hR1 : R1) (z : S.Z) (n N : ℕ) (y : Fin (r + 1) × Fin N → ℂ_[l])
    (x y' η₁ : S.K) (hη : η₁ ∈ S.C.B) (hy : ∀ q, ‖y q‖ < 1)
    (hDt : IsLevelDatum S.C z n (∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y q)) x y') :
    (l ^ n) • ∑ q : Fin (r + 1) × Fin N, S.C.pi η₁ q.1 (y q) = -S.C.re (lo l x * η₁) := by
  have hQl := bundledCover_splitting_padic_condition hL3 S
  obtain ⟨hx, hy', hu, ux, uy, -, he⟩ := hDt
  obtain ⟨hRB, hRpt⟩ := (hR1 l r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C hQl).2 η₁ hη
  have hpu : ∀ q ∈ (Finset.univ : Finset (Fin (r + 1) × Fin N)), U1 (S.C.pt q.1 (y q)) :=
    fun q _ => lt_of_le_of_lt (norm_pt_sub_one_le S.C.toLr q.1 (y q)) (hy q)
  have hs : ∑ q : Fin (r + 1) × Fin N, S.C.pi η₁ q.1 (y q) =
      -S.C.re (lo l (∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y q)) * η₁) := by
    rw [padicLog_prod_of_principalUnit S.C hN3 hQl _ _ hpu, Finset.sum_mul, laurentResidue_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hRpt q.1 (y q) (hy q), neg_neg]
  have hl : lo l ((∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y q)) ^ l ^ n) = lo l x + lo l y' := by
    rw [he]; exact ((hN3 l S.K S.C.toCe hQl).1 x ux).2.2.2.2 y' uy
  rw [padicLog_pow_of_principalUnit S.C hN3 hQl _ hu] at hl
  have hly : lo l y' ∈ S.C.B := ((hN3 l S.K S.C.toCe hQl).1 y' uy).2.2.2.1 hy'
  rw [hs, smul_neg, ← laurentResidue_nsmul, ← smul_mul_assoc, hl, add_mul, laurentResidue_add, hRB _ hly, add_zero]


theorem norm_polarCoeff_log_sub_residue_le (hN1 : N1) (hN3 : N3) (hW1 : W1) (hL1 : L1) (hL3 : L3) (hR1 : R1) (hO2 : O2)
    (T : Tm E S S') (W : DoubleSeries S S') (α w : W.K) (ω : S.Z → S.K) (J : CoverHom E S) (J' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z)
    (hAl : T.ComparesIdealsNearOne W α w) (hOm : CoverSeriesMapCondition S ω) (hIs : T.ComputesComposite J J') (γ : PolarIndex r') :
    ∃ M : ℝ, ∀ z, S.at z 0 = 0 → ∀ n : ℕ,
      ‖po (S'.C.co (S'.V.L (S'.at (J' (J z)) 0))) γ - S.C.re (W.la w γ * ω z)‖ ≤ M * ((l : ℝ) ^ n)⁻¹ := by
  obtain ⟨δ', hδ', hch⟩ := levelComponent_comp_add_sum_mem_filtration hL1 hL3 T J J' hIs
  have hQl' := bundledCover_splitting_padic_condition hL3 S'
  have hLo : S'.C.toCe.Lo l S'.V.L := S'.V.md.2.2.1
  obtain ⟨M, hM⟩ := exists_norm_classLog_le S'.C.toCe hN1 hN3 hQl' S'.V.L hLo δ' hδ'
  obtain ⟨η, hη⟩ : ∃ η : Fin 2 → PolarIndex r' → S.K, ∀ i γ, η i γ = -po (W.C.co (W.C.h (T.g W i.castSucc))) γ *
      S.C.de (T.p i.castSucc).1 * Ring.inverse (2 * (T.p i.castSucc).2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h01, h1B, h0A, h4⟩ := hO2 l f r r' k ρ R Ω κ P b a ε E S S' T W α w η hAl hη γ
  refine ⟨M + ‖W.la w γ‖, fun z hz n => ?_⟩
  obtain ⟨N, y, x, y', hy, hsum, hDt⟩ := exists_points_levelDatum_prod hN1 hW1 S z hz n
  obtain ⟨hepG, hgG⟩ := hch z n N y hy hsum
  have hG1 := ringClassFiltration_mono S'.C.toCe hδ'.le hgG
  set g := S'.at (J' (J z)) n + ∑ q : Fin (r + 1) × Fin N, T.ep q.1 (y q) with hg
  have hSg : ∑ q : Fin (r + 1) × Fin N, T.ep q.1 (y q) ∈ S'.C.toCe.G 1 := sum_mem fun q _ => hepG q
  have hat0 : S'.at (J' (J z)) 0 = (l ^ n) • S'.at (J' (J z)) n := by
    have := prime_pow_smul_level_add S'.C (J' (J z)) 0 n; rw [zero_add] at this; exact this.symm
  have hatn : S'.at (J' (J z)) n = g + -∑ q : Fin (r + 1) × Fin N, T.ep q.1 (y q) := by rw [hg]; abel
  have hLv : S'.V.L (S'.at (J' (J z)) 0) =
      (l ^ n) • (S'.V.L g - ∑ q : Fin (r + 1) × Fin N, S'.V.L (T.ep q.1 (y q))) := by
    rw [hat0, classLog_nsmul S'.C.toCe hN1 hN3 hQl' _ hLo (S'.at (J' (J z)) n) ((J' (J z)).1 n).2, hatn,
      classLog_add S'.C.toCe hN1 hN3 hQl' _ hLo _ _ hG1 (neg_mem hSg), classLog_neg S'.C.toCe hN1 hN3 hQl' _ hLo _ hSg,
      classLog_sum S'.C.toCe hN1 hN3 hQl' _ hLo _ _ fun q _ => hepG q, sub_eq_add_neg]
  have hpo : po (S'.C.co (S'.V.L (S'.at (J' (J z)) 0))) γ = (l ^ n) • (po (S'.C.co (S'.V.L g)) γ -
      ∑ q : Fin (r + 1) × Fin N, po (S'.C.co (S'.V.L (T.ep q.1 (y q)))) γ) := by
    rw [hLv]; simp only [po, map_nsmul, map_sub, map_sum, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply]
  have hpi : ∑ q : Fin (r + 1) × Fin N, po (S'.C.co (S'.V.L (T.ep q.1 (y q)))) γ =
      ∑ q : Fin (r + 1) × Fin N, S.C.pi (η 1 γ) q.1 (y q) := Finset.sum_congr rfl fun q _ => h4 q.1 (y q) (hy q)
  have hs := prime_pow_nsmul_sum_eq_neg_residue_log_mul hN3 hL3 hR1 z n N y x y' (η 1 γ) h1B hy hDt
  have hibp := residue_log_mul_eq_residue_mul_logDeriv hN3 hL1 hL3 hR1 x (η 0 γ) (η 1 γ) (W.la w γ) hDt.1 hDt.2.2.2.1 h01 h0A
  have hom : ‖LaurentLogarithmicDerivative S.C x - ω z‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
    obtain ⟨hx, hy', hu, ux, uy, hcl, he⟩ := hDt
    exact hOm z hz n _ x hx y' hy' hu ux uy hcl he
  rw [hpo, smul_sub, hpi, hs, hibp, sub_neg_eq_add, add_sub_assoc, ← laurent_re_sub, ← mul_sub]
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖(l ^ n) • po (S'.C.co (S'.V.L g)) γ‖ ≤ ((l : ℝ) ^ n)⁻¹ * M :=
    (norm_prime_pow_nsmul_le S.C n _).trans (by gcongr; exact (norm_polarCoeff_le S'.C _ γ).trans (hM g hgG))
  have b2 := norm_residue_mul_le S.C (W.la w γ) _ _ hom
  calc _ ≤ ((l : ℝ) ^ n)⁻¹ * M + ‖W.la w γ‖ * ((l : ℝ) ^ n)⁻¹ := add_le_add b1 b2
    _ = (M + ‖W.la w γ‖) * ((l : ℝ) ^ n)⁻¹ := by ring

end T
end PadicSections.G.LocalCurveModels
