import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.AveragedTestFunctions
set_option autoImplicit false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem isUnit_det_conj {n : ℕ} {g x : Matrix (Fin n) (Fin n) Q.x.K} (hg : IsUnit g.det) (hx : IsUnit x.det) :
    IsUnit (g⁻¹ * x * g).det := by
  rw [det_mul, det_mul, det_nonsing_inv]
  exact ((hg.ringInverse).mul hx).mul hg

theorem test_translate {n : ℕ} (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ)
    (g h : Matrix (Fin n) (Fin n) Q.x.K) (hg : IsUnit g.det) (hh : IsUnit h.det) :
    Q.Test ω (fun s => Φ (g⁻¹ * s * h)) := by
  obtain ⟨⟨V, hV, hinv⟩, ⟨C, hC, hCu, hsupp⟩, hz⟩ := hΦ
  refine ⟨⟨{x | g⁻¹ * x * g ∈ V} ∩ {x | h⁻¹ * x * h ∈ V}, ?_, ?_⟩, ⟨(fun x => g * x * h⁻¹) '' C, ?_, ?_, ?_⟩, ?_⟩
  · have c1 : Continuous fun x : Matrix (Fin n) (Fin n) Q.x.K => g⁻¹ * x * g :=
      (continuous_const.mul continuous_id).mul continuous_const
    have c2 : Continuous fun x : Matrix (Fin n) (Fin n) Q.x.K => h⁻¹ * x * h :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine inter_mem (c1.continuousAt.preimage_mem_nhds ?_) (c2.continuousAt.preimage_mem_nhds ?_)
    · rw [Matrix.mul_one, nonsing_inv_mul g hg]; exact hV
    · rw [Matrix.mul_one, nonsing_inv_mul h hh]; exact hV
  · intro s g₁ g₂ h1 h2 u1 u2
    have e : g⁻¹ * (g₁⁻¹ * s * g₂) * h = (g⁻¹ * g₁ * g)⁻¹ * (g⁻¹ * s * h) * (h⁻¹ * g₂ * h) := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv g hg]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g (g⁻¹) _, mul_nonsing_inv g hg, Matrix.one_mul, ← Matrix.mul_assoc h (h⁻¹) _,
        mul_nonsing_inv h hh, Matrix.one_mul]
    show Φ _ = Φ _
    rw [e]
    exact hinv _ _ _ h1.1 h2.2 (isUnit_det_conj Q hg u1) (isUnit_det_conj Q hh u2)
  · exact hC.image ((continuous_const.mul continuous_id).mul continuous_const)
  · rintro _ ⟨x, hx, rfl⟩
    rw [det_mul, det_mul, det_nonsing_inv]
    exact (hg.mul (hCu x hx)).mul hh.ringInverse
  · intro s hs
    obtain ⟨hu, z, hzC⟩ := hsupp _ hs
    refine ⟨?_, z, ⟨_, hzC, ?_⟩⟩
    · have e : s = g * (g⁻¹ * s * h) * h⁻¹ := by
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv h hh, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv g hg, Matrix.one_mul]
      rw [e, det_mul, det_mul, det_nonsing_inv]
      exact (hg.mul hu).mul hh.ringInverse
    · show g * ((z : Q.x.K) • (g⁻¹ * s * h)) * h⁻¹ = (z : Q.x.K) • s
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv h hh, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv g hg, Matrix.one_mul]
  · intro z s
    show Φ (g⁻¹ * ((z : Q.x.K) • s) * h) = _ * Φ (g⁻¹ * s * h)
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact hz z _

theorem joint_int {n : ℕ} {α β : Type} [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (V : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hV : V ∈ 𝓝 1)
    (hinv : ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det → Φ (g₁⁻¹ * s * g₂) = Φ s)
    (M : α → Matrix (Fin n) (Fin n) Q.x.K) (χ : α → ℂ) (g h : β → Matrix (Fin n) (Fin n) Q.x.K)
    (hg : Continuous g) (hh : Continuous h) (hgu : ∀ b, IsUnit (g b).det) (hhu : ∀ b, IsUnit (h b).det)
    (w : β → ℂ) (hw : Integrable w ν) (hwc : HasCompactSupport w)
    (hF : ∀ b, Integrable (fun p => Φ ((g b)⁻¹ * M p * h b) * χ p) μ)
    (hmeas : AEStronglyMeasurable (fun q : α × β => w q.2 * (Φ ((g q.2)⁻¹ * M q.1 * h q.2) * χ q.1)) (μ.prod ν)) :
    Integrable (fun q : α × β => w q.2 * (Φ ((g q.2)⁻¹ * M q.1 * h q.2) * χ q.1)) (μ.prod ν) := by
  let O : β → Set β := fun b₀ => {b | (g b₀)⁻¹ * g b ∈ interior V ∧ (h b₀)⁻¹ * h b ∈ interior V}
  have hOo : ∀ b₀, IsOpen (O b₀) := fun b₀ =>
    (isOpen_interior.preimage (continuous_const.mul hg)).inter (isOpen_interior.preimage (continuous_const.mul hh))
  have hOm : ∀ b₀, b₀ ∈ O b₀ := fun b₀ => by
    have h1 : (1 : Matrix (Fin n) (Fin n) Q.x.K) ∈ interior V := mem_interior_iff_mem_nhds.2 hV
    exact ⟨by rw [nonsing_inv_mul _ (hgu b₀)]; exact h1, by rw [nonsing_inv_mul _ (hhu b₀)]; exact h1⟩
  have hO : ∀ b₀, ∀ b ∈ O b₀, ∀ p, Φ ((g b)⁻¹ * M p * h b) = Φ ((g b₀)⁻¹ * M p * h b₀) := by
    intro b₀ b hb p
    have k1 := interior_subset hb.1
    have k2 := interior_subset hb.2
    have u1 : IsUnit ((g b₀)⁻¹ * g b).det := by
      rw [det_mul, det_nonsing_inv]; exact (hgu b₀).ringInverse.mul (hgu b)
    have u2 : IsUnit ((h b₀)⁻¹ * h b).det := by
      rw [det_mul, det_nonsing_inv]; exact (hhu b₀).ringInverse.mul (hhu b)
    rw [← hinv ((g b₀)⁻¹ * M p * h b₀) _ _ k1 k2 u1 u2]
    congr 1
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (hgu b₀)]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ (hgu b₀), ← Matrix.mul_assoc (h b₀) (h b₀)⁻¹, mul_nonsing_inv _ (hhu b₀),
      Matrix.one_mul]
  obtain ⟨t, -, ht⟩ := hwc.isCompact.elim_nhds_subcover O fun b _ => (hOo b).mem_nhds (hOm b)
  let B : α × β → ℝ := fun q => ∑ c ∈ t, ‖(O c).indicator w q.2‖ * ‖Φ ((g c)⁻¹ * M q.1 * h c) * χ q.1‖
  have hB : Integrable B (μ.prod ν) := by
    refine integrable_finsetSum _ fun c _ => ?_
    have := Integrable.mul_prod (μ := μ) (ν := ν) (hF c).norm ((hw.indicator (hOo c).measurableSet).norm)
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [mul_comm]
  refine hB.mono' hmeas (Filter.Eventually.of_forall fun q => ?_)
  by_cases hq : w q.2 = 0
  · rw [hq, zero_mul, norm_zero]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hT : q.2 ∈ tsupport w := subset_tsupport _ hq
    obtain ⟨c, hct, hc⟩ : ∃ c ∈ t, q.2 ∈ O c := by simpa using ht hT
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => ‖(O c).indicator w q.2‖ * ‖Φ ((g c)⁻¹ * M q.1 * h c) * χ q.1‖)
      (fun c _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hct)
    rw [Set.indicator_of_mem hc, norm_mul, hO c q.2 hc q.1]

theorem joint_int2 {n : ℕ} {α β : Type} [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (V : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hV : V ∈ 𝓝 1)
    (hinv : ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det → Φ (g₁⁻¹ * s * g₂) = Φ s)
    (M : α → Matrix (Fin n) (Fin n) Q.x.K) (χ : α → ℂ) (g h : β → Matrix (Fin n) (Fin n) Q.x.K)
    (hg : Continuous g) (hh : Continuous h) (hgu : ∀ b, IsUnit (g b).det) (hhu : ∀ b, IsUnit (h b).det)
    (w : β → ℂ) (hw : Integrable w ν) (hwc : HasCompactSupport w)
    (hF : ∀ b, Integrable (fun p => Φ ((g b)⁻¹ * M p * h b) * χ p) μ) :
    Integrable (fun q : α × β => w q.2 * (Φ ((g q.2)⁻¹ * M q.1 * h q.2) * χ q.1)) (μ.prod ν) := by
  let O : β → Set β := fun b₀ => {b | (g b₀)⁻¹ * g b ∈ interior V ∧ (h b₀)⁻¹ * h b ∈ interior V}
  have hOo : ∀ b₀, IsOpen (O b₀) := fun b₀ =>
    (isOpen_interior.preimage (continuous_const.mul hg)).inter (isOpen_interior.preimage (continuous_const.mul hh))
  have hOm : ∀ b₀, b₀ ∈ O b₀ := fun b₀ => by
    have h1 : (1 : Matrix (Fin n) (Fin n) Q.x.K) ∈ interior V := mem_interior_iff_mem_nhds.2 hV
    exact ⟨by rw [nonsing_inv_mul _ (hgu b₀)]; exact h1, by rw [nonsing_inv_mul _ (hhu b₀)]; exact h1⟩
  have hO : ∀ b₀, ∀ b ∈ O b₀, ∀ p, Φ ((g b)⁻¹ * M p * h b) = Φ ((g b₀)⁻¹ * M p * h b₀) := by
    intro b₀ b hb p
    have k1 := interior_subset hb.1
    have k2 := interior_subset hb.2
    have u1 : IsUnit ((g b₀)⁻¹ * g b).det := by
      rw [det_mul, det_nonsing_inv]; exact (hgu b₀).ringInverse.mul (hgu b)
    have u2 : IsUnit ((h b₀)⁻¹ * h b).det := by
      rw [det_mul, det_nonsing_inv]; exact (hhu b₀).ringInverse.mul (hhu b)
    rw [← hinv ((g b₀)⁻¹ * M p * h b₀) _ _ k1 k2 u1 u2]
    congr 1
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (hgu b₀)]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ (hgu b₀), ← Matrix.mul_assoc (h b₀) (h b₀)⁻¹, mul_nonsing_inv _ (hhu b₀),
      Matrix.one_mul]
  obtain ⟨t, -, ht⟩ := hwc.isCompact.elim_nhds_subcover O fun b _ => (hOo b).mem_nhds (hOm b)
  let e := t.equivFin
  let c : Fin t.card → β := fun i => (e.symm i).1
  let S : Fin t.card → Set β := fun i => O (c i) \ ⋃ l ∈ {l : Fin t.card | l < i}, O (c l)
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (hOo _).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun l _ => (hOo _).measurableSet)
  have key : ∀ q : α × β, w q.2 * (Φ ((g q.2)⁻¹ * M q.1 * h q.2) * χ q.1) =
      ∑ i, (S i).indicator w q.2 * (Φ ((g (c i))⁻¹ * M q.1 * h (c i)) * χ q.1) := by
    intro q
    by_cases hq : w q.2 = 0
    · rw [hq, zero_mul]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases hi : q.2 ∈ S i
      · rw [Set.indicator_of_mem hi, hq, zero_mul]
      · rw [Set.indicator_of_notMem hi, zero_mul]
    · have hT : q.2 ∈ tsupport w := subset_tsupport _ hq
      have hne : (Finset.univ.filter fun i : Fin t.card => q.2 ∈ O (c i)).Nonempty := by
        obtain ⟨b, hbt, hb⟩ : ∃ b ∈ t, q.2 ∈ O b := by simpa using ht hT
        exact ⟨e ⟨b, hbt⟩, by simp [c, hb]⟩
      let i0 := (Finset.univ.filter fun i : Fin t.card => q.2 ∈ O (c i)).min' hne
      have hi0 : q.2 ∈ O (c i0) := by
        have := Finset.min'_mem _ hne
        simpa using this
      have hmin : ∀ l, q.2 ∈ O (c l) → i0 ≤ l := fun l hl => Finset.min'_le _ _ (by simp [hl])
      have hS0 : q.2 ∈ S i0 := ⟨hi0, by
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
        intro l hl hlO
        exact absurd (hmin l hlO) (not_le.2 hl)⟩
      rw [Finset.sum_eq_single i0]
      · rw [Set.indicator_of_mem hS0, hO (c i0) q.2 hi0 q.1]
      · intro i _ hi
        have : q.2 ∉ S i := by
          rintro ⟨hiO, hno⟩
          rcases lt_or_gt_of_ne hi with h' | h'
          · exact absurd (hmin i hiO) (not_le.2 h')
          · exact hno (Set.mem_biUnion (x := i0) h' hi0)
        rw [Set.indicator_of_notMem this, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  have hI : Integrable (fun q : α × β => ∑ i, (S i).indicator w q.2 * (Φ ((g (c i))⁻¹ * M q.1 * h (c i)) * χ q.1))
      (μ.prod ν) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have := Integrable.mul_prod (μ := μ) (ν := ν) (hF (c i)) (hw.indicator (hSm i))
    exact this.congr (Filter.Eventually.of_forall fun q => mul_comm _ _)
  exact hI.congr (Filter.Eventually.of_forall fun q => (key q).symm)

end ArtinGaloisProofs.SplitOrbitStepPositive
