import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem vnorm_fsmul {n : ℕ} {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) (w : Fin n → MvPowerSeries (Fin S.g) Cp)
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) :
    vectorGaussNorm r (f • w) = polyradiusGaussNorm (fun _ : Fin S.g => r) f * vectorGaussNorm r w := by
  unfold vectorGaussNorm
  rw [Real.mul_iSup_of_nonneg (polyradiusGaussNorm_const_nonneg r f)]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (fun _ => hr) hf (hw i)]

theorem act_mem_tateAlgebra_and_gaussNorm_eq {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (σ : G) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) :
    Y.act σ f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f) = polyradiusGaussNorm (fun _ : Fin S.g => r) f :=
  (star_thm (S := S) (L := L) (Y := Y) (seriesActionHom Y) (fun _ _ => rfl)).2.2.2.2.2.1 r hr σ f hf

theorem leafFunctionData_act_sub₂ (σ : G) (f h : MvPowerSeries (Fin S.g) Cp) :
    Y.act σ (f - h) = Y.act σ f - Y.act σ h :=
  map_sub (seriesActionHom Y σ) f h

theorem exists_section_vectorGaussNorm_pos (N : leafBundle S L Y) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hN : N.B.e r ≠ 0) : ∃ u ∈ idempotentBundleSections (N.B.e r) r, 0 < vectorGaussNorm r u := by
  obtain ⟨i, k, hik⟩ : ∃ i k, N.B.e r i k ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hN (Matrix.ext fun i k => by rw [h i k]; rfl)
  refine ⟨fun i => N.B.e r i k, ⟨fun i => N.B.e_mem r hr i k, ?_⟩, ?_⟩
  · funext i
    have h := congrFun (congrFun (N.B.e_idem r hr) i) k
    rw [Matrix.mul_apply] at h
    simpa [Matrix.mulVec, dotProduct] using h
  · exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_pos (fun _ => (radii_pos' hr).1) (N.B.e_mem r hr i k) hik).trans_le
      (gauss_le_vnorm r (fun i => N.B.e r i k) i)

theorem eventually_gaussNorm_act_sub_le (N : leafBundle S L Y) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hN : N.B.e r ≠ 0) {f : MvPowerSeries (Fin S.g) Cp} (hf : f ∈ tateAlgebraEqualRadius Cp S.g r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : N.H in 𝓝 1, polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act (σ : G) f - f) ≤ ε := by
  have hr0 := (radii_pos' hr).1
  obtain ⟨u, hu, hupos⟩ := exists_section_vectorGaussNorm_pos N hr hN
  have hF : 0 ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f := polyradiusGaussNorm_const_nonneg r f
  have hfu : f • u ∈ idempotentBundleSections (N.B.e r) r :=
    ⟨fun i => (tateAlgebraEqualRadius Cp S.g r).mul_mem hf (hu.1 i), by rw [Matrix.mulVec_smul, hu.2]⟩
  have hF1 : 0 < polyradiusGaussNorm (fun _ : Fin S.g => r) f + 1 := by linarith
  have h1 := N.B.ρ_cont r hr (f • u) hfu (ε * vectorGaussNorm r u) (mul_pos hε hupos)
  have h2 := N.B.ρ_cont r hr u hu
    (min (vectorGaussNorm r u / 2) (ε * vectorGaussNorm r u / (polyradiusGaussNorm (fun _ : Fin S.g => r) f + 1)))
    (lt_min (half_pos hupos) (div_pos (mul_pos hε hupos) hF1))
  filter_upwards [h1, h2] with σ hσ1 hσ2
  have hρu := (N.B.ρ_mem r hr σ u hu).1
  have hact := (act_mem_tateAlgebra_and_gaussNorm_eq (Y := Y) hr (σ : G) hf).1
  have ha : Y.act σ f - f ∈ tateAlgebraEqualRadius Cp S.g r := (tateAlgebraEqualRadius Cp S.g r).sub_mem hact hf
  have hdiff : ∀ i, (N.B.ρ σ u - u) i ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun i => (tateAlgebraEqualRadius Cp S.g r).sub_mem (hρu i) (hu.1 i)
  have hUle : vectorGaussNorm r u ≤ vectorGaussNorm r (N.B.ρ σ u) := by
    have h := vnorm_add_le (w := u - N.B.ρ σ u) hr0 hρu (fun i => (tateAlgebraEqualRadius Cp S.g r).sub_mem (hu.1 i) (hρu i))
    have e : N.B.ρ σ u + (u - N.B.ρ σ u) = u := by abel
    rw [e] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · rw [vnorm_sub_comm] at h
      have h3 := hσ2.trans (min_le_left _ _)
      linarith [half_lt_self hupos]
  have hid : (Y.act σ f - f) • N.B.ρ σ u = (N.B.ρ σ (f • u) - f • u) - f • (N.B.ρ σ u - u) := by
    rw [N.B.ρ_semi r hr σ f hf u hu]
    simp only [sub_smul, smul_sub]
    abel
  have hkey : polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f - f) * vectorGaussNorm r (N.B.ρ σ u) ≤
      ε * vectorGaussNorm r u := by
    rw [← vnorm_fsmul hr0 ha _ hρu, hid]
    refine (vnorm_sub_le hr0 ?_ ?_).trans (max_le hσ1 ?_)
    · intro i
      exact (tateAlgebraEqualRadius Cp S.g r).sub_mem ((N.B.ρ_mem r hr σ _ hfu).1 i) (hfu.1 i)
    · intro i
      exact (tateAlgebraEqualRadius Cp S.g r).mul_mem hf (hdiff i)
    · refine (vnorm_fsmul_le hr0 hf hdiff).trans ?_
      have h4 := hσ2.trans (min_le_right _ _)
      calc polyradiusGaussNorm (fun _ : Fin S.g => r) f * vectorGaussNorm r (N.B.ρ σ u - u)
          ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f *
              (ε * vectorGaussNorm r u / (polyradiusGaussNorm (fun _ : Fin S.g => r) f + 1)) :=
            mul_le_mul_of_nonneg_left h4 hF
        _ ≤ ε * vectorGaussNorm r u := by
            rw [mul_div_assoc', div_le_iff₀ hF1]
            nlinarith [mul_pos hε hupos]
  have hA := polyradiusGaussNorm_const_nonneg r (Y.act σ f - f)
  refine le_of_not_gt fun hlt => ?_
  have : ε * vectorGaussNorm r u <
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f - f) * vectorGaussNorm r (N.B.ρ σ u) :=
    calc ε * vectorGaussNorm r u < polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ f - f) * vectorGaussNorm r u :=
          mul_lt_mul_of_pos_right hlt hupos
      _ ≤ _ := mul_le_mul_of_nonneg_left hUle hA
  linarith

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
