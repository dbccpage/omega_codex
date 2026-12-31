import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.WhittakerSpan
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetSpan

theorem sum_reindex {r : ℕ} (r' : Fin r → ℕ) (F : (Σ i : Fin r, Fin (r' i)) → ℂ) :
    ∑ k : Fin (∑ i, r' i), F (finSigmaFinEquiv.symm k) = ∑ i, ∑ j, F ⟨i, j⟩ := by
  rw [Equiv.sum_comp finSigmaFinEquiv.symm F, Fintype.sum_sigma]

theorem lt_of_sum_abs {r : ℕ} (c : Fin r → ℝ) (c0 : ℝ) (s : ℂ) (hs : |c0| + ∑ i, |c i| < s.re) :
    c0 < s.re ∧ ∀ i, c i < s.re := by
  have hsum : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun j _ => abs_nonneg (c j)
  refine ⟨by linarith [le_abs_self c0], fun i => ?_⟩
  have := Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
  linarith [le_abs_self (c i), abs_nonneg c0]

theorem godementJacquetInJPSSSpan_of_span_of_local (hS : ZSpan) (hL : LocId) : GodementJacquetInJPSSSpan := by
  unfold GodementJacquetInJPSSSpan AllL
  intro L x n σ τ B μ Φ hn hgen hμ hB hinv hΦ h2 D Ψ hΨ
  obtain ⟨a, b, φ, hφ, rfl⟩ := hΨ
  obtain ⟨r, φ', W, hW, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := hS x n σ τ B μ D a b φ h2 hgen hμ hinv hφ
  have hloc := fun i => hL x n σ μ D (W i) (φ' i) h2 hgen hμ (hW i).2 (hW i).1
  choose r' V hV hF1 hF2 using hloc
  choose d1 hd1 using hF1
  choose d2 hd2 using hF2
  refine ⟨∑ i, r' i, fun k => V (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2, fun k => hV _ _,
    ⟨|c1| + ∑ i, |d1 i|, fun s hs => ?_⟩, ⟨|c2| + ∑ i, |d2 i|, fun s hs => ?_⟩⟩
  · obtain ⟨h0, hi⟩ := lt_of_sum_abs d1 c1 s hs
    show godementJacquetZeta₂ μ φ (fun g => B (σ.π g a) b) s = _
    rw [hc1 s h0]
    beta_reduce
    rw [sum_reindex r' (fun p => RankinSelbergIntegralLowerRank D 0 (V p.1 p.2) (fun _ : x.G 1 => 1) s)]
    exact Finset.sum_congr rfl fun i _ => hd1 i s (hi i)
  · obtain ⟨h0, hi⟩ := lt_of_sum_abs d2 c2 s hs
    show godementJacquetZeta₂ μ (godementJacquetFourier D φ) (fun g => B (σ.π g⁻¹ a) b) s = _
    rw [hc2 s h0]
    beta_reduce
    rw [sum_reindex r' (fun p => RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (V p.1 p.2))) (fun _ : x.G 1 => 1) s)]
    exact Finset.sum_congr rfl fun i _ => hd2 i s (hi i)

end ArtinGaloisProofs.GodementJacquetSpan

theorem ArtinGalois.Z.godementJacquetInJPSSOfLocalIdentity_holds : ArtinGalois.Z.GodementJacquetInJPSSOfLocalIdentity := by
  unfold ArtinGalois.Z.GodementJacquetInJPSSOfLocalIdentity
  exact ArtinGaloisProofs.GodementJacquetSpan.godementJacquetInJPSSSpan_of_span_of_local
