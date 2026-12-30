import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.LabellingChange
import Gln.ArtinConjecture.GaloisFields.Topology.RightTranslation.ConjugateLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble ArtinGaloisProofs.IntegralChainIndependence

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem vector_length_natCast_smul (X : Setup K N) (x : X.H) (m : ℕ) (v : Fin N → K) :
    X.columnLength x ((m : K) • v) = (m : ℝ) ^ 2 * X.columnLength x v := by
  unfold Setup.columnLength
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (fun i => σ.1 (((m : K) • v) i)) = ((m : ℝ) : ℂ) • fun i => σ.1 (v i) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
  rw [h1, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem scaleFreeLength_nsmul (X : Setup K N) (z : X.Z) (m : ℕ) (v : Fin N → K) :
    X.scaleFreeLength z ((m : K) • v) = (m : ℝ) ^ 2 * X.scaleFreeLength z v := by
  unfold Setup.scaleFreeLength
  rw [vector_length_natCast_smul]
  ring

variable {X : Setup K N}

theorem no_span_mix (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) (hS : X.Std) (b : FiniteAdelicGeneralLinear₂ K N)
    (hT : ∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N)
    {m : ℕ} (hm : 0 < m) (hcmp : ∀ (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin N → K), Setup.InLat (a * b) v → Setup.InLat a ((m : K) • v))
    {c : ℝ} (hc : 2 * ((m : ℝ) ^ 2 * c) < Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)))
    {L L' : X.Z → GL (Fin N) K} (hL : IsTwistedShortestVectorLabelling X b L) (hL' : IsLabelling₂ X L') {d : ℕ} (t : Fin d → X.Z) (hg : Good X t)
    (hsm : ArtinGalois.SmallTriangulationOrientation.Small X t) (hb : IsTwistedBoundarySimplex X b c (Finset.univ.image t)) (l : List (GL (Fin N) K))
    (hl : ∀ γ ∈ l, ∃ i, γ = L (t i) ∨ γ = L' (t i)) : ¬ ArtinSoluble.L.Op.Spans l := by
  intro hsp
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : l = [] := List.eq_nil_iff_forall_not_mem.2 fun γ hγ => by
      obtain ⟨i, -⟩ := hl γ hγ
      exact i.elim0
    subst h0
    exact ArtinGaloisProofs.StokesLabels.not_spans_nil X.pos hsp
  · let i₀ : Fin d := ⟨0, hd⟩
    have hκ := kap_pos X b
    set κ := Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) with hκdef
    obtain ⟨a, ha, v, hv0, hlat, hy⟩ := hb
    have hcl : ∀ j, (t j).2 = QuotientGroup.mk a := fun j =>
      ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hvj : ∀ j, X.scaleFreeLength (t j) v * κ < c := by
      intro j
      have hmem : t j ∈ Finset.univ.image t := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hyj := hy (t j).1 (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hmem)))
      rw [← hcl j] at hyj
      rw [← twistedNormalizedLength_eq X b _ (hg.1 j)]
      exact hyj
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
    have hvT : ∀ j, Setup.InLat ((t j).2.out * b) v := by
      intro j
      rw [hcl j, hu, show a * (u : FiniteAdelicGeneralLinear₂ K N) * b = a * b * (b⁻¹ * u * b) by group]
      exact ArtinGaloisProofs.LabelTranslationSplit.inLattice_mul_maximalCompact (hT u u.2) hlat
    have hvS : ∀ j, Setup.InLat (t j).2.out ((m : K) • v) := by
      intro j
      rw [hcl j, hu]
      exact ArtinGaloisProofs.LabelTranslationSplit.inLattice_mul_maximalCompact (hS u u.2) (hcmp a v hlat)
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hmv0 : (m : K) • v ≠ 0 := smul_ne_zero hm0 hv0
    have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    let w : Fin (d + d) → Fin N → K :=
      Fin.append (fun j => (m : K) • col (L (t j)) ⟨0, X.pos⟩) (fun j => col (L' (t j)) ⟨0, X.pos⟩)
    have hw : ∀ k, Setup.InLat (t i₀).2.out (w k) ∧ X.scaleFreeLength (t i₀) (w k) < 1 := by
      intro k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [w, Fin.append_left]
        obtain ⟨-, hin, hmin⟩ := hL.2 (t j) (hg.1 j)
        have h1 := hmin v hv0 (hvT j)
        rw [twistedNormalizedLength_eq X b _ (hg.1 j), twistedNormalizedLength_eq X b _ (hg.1 j)] at h1
        have h5 : X.scaleFreeLength (t j) (col (L (t j)) ⟨0, X.pos⟩) * κ < c := lt_of_le_of_lt h1 (hvj j)
        have h6 : 2 * ((m : ℝ) ^ 2 * X.scaleFreeLength (t j) (col (L (t j)) ⟨0, X.pos⟩)) < 1 := by
          have h7 : (2 * ((m : ℝ) ^ 2 * X.scaleFreeLength (t j) (col (L (t j)) ⟨0, X.pos⟩))) * κ < 1 * κ := by
            have := mul_le_mul_of_nonneg_left h5.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm2)
            nlinarith
          exact lt_of_mul_lt_mul_right h7 hκ.le
        have h3 := hsm i₀ j ((m : K) • col (L (t j)) ⟨0, X.pos⟩)
        rw [scaleFreeLength_nsmul, scaleFreeLength_nsmul] at h3
        refine ⟨?_, ?_⟩
        · rw [hg.2 i₀ j]
          exact hcmp _ _ hin
        · rw [scaleFreeLength_nsmul]
          linarith
      · simp only [w, Fin.append_right]
        obtain ⟨-, hin, hmin⟩ := hL'.2 (t j) (hg.1 j)
        have h1 := hmin _ hmv0 (hvS j)
        rw [scaleFreeLength_nsmul] at h1
        have h6 : 2 * X.scaleFreeLength (t j) (col (L' (t j)) ⟨0, X.pos⟩) < 1 := by
          have h7 : (2 * X.scaleFreeLength (t j) (col (L' (t j)) ⟨0, X.pos⟩)) * κ < 1 * κ := by
            have h8 := mul_le_mul_of_nonneg_left (hvj j).le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm2)
            have h9 := mul_le_mul_of_nonneg_right h1 hκ.le
            nlinarith
          exact lt_of_mul_lt_mul_right h7 hκ.le
        have h3 := hsm i₀ j (col (L' (t j)) ⟨0, X.pos⟩)
        refine ⟨?_, lt_of_le_of_lt h3 h6⟩
        rw [hg.2 i₀ j]
        exact hin
    obtain ⟨x, hx0, hx⟩ := hH K N X (t i₀) (d + d) w hS (hg.1 i₀) (fun k => (hw k).1) (fun k => (hw k).2)
    refine hx0 (hsp x fun γ hγ i hi => ?_)
    obtain rfl : i = ⟨0, X.pos⟩ := Fin.ext hi
    obtain ⟨j, rfl | rfl⟩ := hl γ hγ
    · have h := hx (Fin.castAdd d j)
      simp only [w, Fin.append_left, dotProduct_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hm0
    · have h := hx (Fin.natAdd d j)
      simp only [w, Fin.append_right] at h
      exact h

end ArtinGaloisProofs.TwistedSlabComparison
