import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.ShortRemainder
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.IntegralChains
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.EmptyRankOne
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4ind5
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

variable {K : Type} [Field K] [NumberField K]

theorem short_empty (X : Setup K 1) (z : X.Z) (hz : z.1 ∈ X.cone) : ¬ X.Short 1 z := by
  intro hs
  obtain ⟨v, hv, hl, hn⟩ := hs
  set t := v 0 with ht_def
  have hvt : v = fun _ => t := by funext i; rw [Subsingleton.elim i 0]
  have ht : t ≠ 0 := by intro h0; apply hv; rw [hvt, h0]; rfl
  rw [hvt] at hl hn
  have hA := ArtinGaloisProofs.CuspCutOff.inv_abs_norm_le_adet z.2.out t ht hl
  have hy : ∀ σ : X.Φ, 0 < z.1 σ 0 0 := by
    intro σ
    have h0 := (hz σ).diag_pos (i := 0)
    rw [ArtinGaloisProofs.CuspCutOff.hermitianMatrix_fin_one] at h0
    simpa using h0
  have hvlen : X.columnLength z.1 (fun _ => t) = ∑ σ : X.Φ, ‖σ.1 t‖ ^ 2 / z.1 σ 0 0 := by
    unfold Setup.columnLength
    apply Finset.sum_congr rfl
    intro σ _
    rw [ArtinGaloisProofs.CuspCutOff.hermitianMatrix_fin_one]
    exact ArtinGaloisProofs.CuspCutOff.re_dotProduct_inv_mulVec_eq_norm_sq_div _ (hy σ) _
  have hdete : X.detProduct₂ z.1 = ∏ σ : X.Φ, z.1 σ 0 0 := by
    unfold Setup.detProduct₂
    apply Finset.prod_congr rfl
    intro σ _
    rw [ArtinGaloisProofs.CuspCutOff.hermitianMatrix_fin_one, Matrix.det_fin_one]
    simp
  have : Nonempty X.Φ := by
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    by_cases h : σ ∈ X.Φ
    · exact ⟨⟨σ, h⟩⟩
    · exact ⟨⟨_, not_not.1 (fun h' => h ((X.typ σ).2 h'))⟩⟩
  have hN : (∏ σ : X.Φ, ‖σ.1 t‖ ^ 2) = |(Algebra.norm ℚ t : ℝ)| := by
    rw [Finset.prod_pow, Finset.prod_coe_sort X.Φ (fun σ => ‖σ t‖), ArtinGaloisProofs.CuspCutOff.prod_Phi_sq X.Φ X.typ t,
      ArtinGaloisProofs.CuspCutOff.abs_norm_eq_prod]
  have hpos : 0 < |(Algebra.norm ℚ t : ℝ)| := by
    rw [abs_pos]; exact_mod_cast (Algebra.norm_ne_zero_iff).2 ht
  have hP : 1 ≤ (∏ σ : X.Φ, ‖σ.1 t‖ ^ 2) * Setup.adet z.2.out := by
    rw [hN]
    calc (1 : ℝ) = |(Algebra.norm ℚ t : ℝ)| * |(Algebra.norm ℚ t : ℝ)|⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ |(Algebra.norm ℚ t : ℝ)| * Setup.adet z.2.out := by gcongr
  have hA0 : 0 ≤ Setup.adet z.2.out := le_trans (by positivity) hA
  have key := ArtinGaloisProofs.CuspCutOff.arithmeticGeometricMean_key_card_le (fun σ : X.Φ => ‖σ.1 t‖ ^ 2) (fun σ => z.1 σ 0 0) (fun _ => by positivity) hy _ hA0 hP
  have hc : (1 : ℝ) ≤ Fintype.card X.Φ := by exact_mod_cast Fintype.card_pos
  unfold Setup.scaleFreeLength Setup.m at hn
  rw [hvlen, hdete] at hn
  simp only [Nat.cast_one, one_mul] at hn
  linarith

variable {N : ℕ} (X : Setup K N)

theorem not_spans_labels_of_short_of_small_four (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) (hS : X.Std) {c : ℝ} (hc : c < 1 / (2 * N)) {L : X.Z → GL (Fin N) K}
    (hL : IsLabelling₂ X L) {d : ℕ} (σ : Fin d → X.Z) (hσ : ArtinGaloisProofs.IntegralChainIndependence.Good X σ) (hsm : ArtinGalois.FactorFourRemainder.Small4 X σ)
    (hsh : ∀ i, X.Short c (σ i)) : ¬ ArtinSoluble.L.Op.Spans (List.ofFn fun i => L (σ i)) := by
  intro hsp
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [List.ofFn_zero] at hsp
    exact ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos hsp
  · let i₀ : Fin d := ⟨0, hd⟩
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have h1 : N = 1 := by have := X.pos; omega
      subst h1
      exact short_empty X (σ i₀) (hσ.1 i₀) (ArtinGaloisProofs.CuspCutOff.short_mono X (by norm_num at hc; linarith) (hsh i₀))
    · have hc4 : 4 * c < 1 := by
        have h3 : (2 : ℝ) ≤ N := by exact_mod_cast h2
        have h4 : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hv : ∀ j : Fin d, Setup.InLat (σ i₀).2.out (col (L (σ j)) ⟨0, X.pos⟩) ∧
          X.scaleFreeLength (σ i₀) (col (L (σ j)) ⟨0, X.pos⟩) < 1 := by
        intro j
        obtain ⟨_, hin, hmin⟩ := hL.2 (σ j) (hσ.1 j)
        obtain ⟨u, hu0, huin, hulen⟩ := hsh j
        have h5 := lt_of_le_of_lt (hmin u hu0 huin) hulen
        have h6 := hsm i₀ j (col (L (σ j)) ⟨0, X.pos⟩)
        refine ⟨?_, by linarith⟩
        rw [hσ.2 i₀ j]; exact hin
      obtain ⟨x, hx0, hx⟩ := hH K N X (σ i₀) d (fun j => col (L (σ j)) ⟨0, X.pos⟩) hS (hσ.1 i₀)
        (fun j => (hv j).1) (fun j => (hv j).2)
      refine hx0 (hsp x fun γ hγ i hi => ?_)
      obtain rfl : i = ⟨0, X.pos⟩ := Fin.ext hi
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hγ
      exact hx j

end ArtinGaloisProofs.z4ind5
