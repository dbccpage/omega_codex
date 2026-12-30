import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ProjectorMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.RadiusProjectors

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem isSectionProjector_map_sum {n : ℕ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (h : isSectionProjector e r π) {ι : Type*} (s : Finset ι) (v : ι → Fin n → MvPowerSeries (Fin g) C')
    (hv : ∀ i ∈ s, v i ∈ idempotentBundleSections e r) :
    (∑ i ∈ s, v i) ∈ idempotentBundleSections e r ∧ π (∑ i ∈ s, v i) = ∑ i ∈ s, π (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨sec_zero_mem e r, ?_⟩
    have h0 := h.2.1 0 (sec_zero_mem e r) 0 (sec_zero_mem e r)
    rw [add_zero] at h0
    have := congrArg (· - π 0) h0
    simp only [sub_self, add_sub_cancel_right] at this
    exact this.symm
  | insert a s ha ih =>
    have hs := ih (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    have hva := hv a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨sec_add_mem hva hs.1, by rw [h.2.1 _ hva _ hs.1, hs.2]⟩

variable (B : polydiscConnectionBundle p C' g act d)

def projectorsAtRadius (x la' : C') (t : ℝ) (R : Finset C') (r : ℝ)
    (π : C' → (Fin B.n → MvPowerSeries (Fin g) C') → (Fin B.n → MvPowerSeries (Fin g) C')) :
    Prop :=
  (∀ b ∈ R, isSectionProjector (B.e r) r (π b)) ∧
  (∀ b ∈ R, ∀ w ∈ idempotentBundleSections (B.e r) r, π b w ∈ sectionsOfGrowthLe B (x + la' * b) t r) ∧
  (∀ b ∈ R, ∀ w ∈ sectionsOfGrowthLe B (x + la' * b) t r, π b w = w) ∧
  (∀ w ∈ idempotentBundleSections (B.e r) r, ∑ b ∈ R, π b w = w) ∧
  (∀ b ∈ R, ∀ b' ∈ R, b ≠ b' → ∀ w ∈ idempotentBundleSections (B.e r) r, π b (π b' w) = 0)

theorem projs_agree (hp : 0 < p) (x la' : C') (t : ℝ) (R : Finset C') {r r' : ℝ}
    (hr : r ∈ admissibleNormRadii C' p) (hr' : r' ∈ admissibleNormRadii C' p) (hle : r' ≤ r)
    {π π' : C' → (Fin B.n → MvPowerSeries (Fin g) C') → (Fin B.n → MvPowerSeries (Fin g) C')}
    (h : projectorsAtRadius B x la' t R r π) (h' : projectorsAtRadius B x la' t R r' π')
    (b : C') (hb : b ∈ R) (w : Fin B.n → MvPowerSeries (Fin g) C') (hw : w ∈ idempotentBundleSections (B.e r) r) :
    π' b w = π b w := by
  classical
  have hr'0 : 0 < r' := pos_of_mem_admissibleNormRadii hp hr'
  have hgr : ∀ c ∈ R, π c w ∈ sectionsOfGrowthLe B (x + la' * c) t r' := fun c hc =>
    growth_restr B hr hr' hr'0 hle _ (h.2.1 c hc w hw)
  have hsum := h.2.2.2.1 w hw
  have hsplit := isSectionProjector_map_sum (h'.1 b hb) R (fun c => π c w) (fun c hc => (hgr c hc).1)
  conv_lhs => rw [← hsum]
  rw [hsplit.2, Finset.sum_eq_single b]
  · exact h'.2.2.1 b hb _ (hgr b hb)
  · intro c hc hcb
    have hfix := h'.2.2.1 c hc _ (hgr c hc)
    rw [← hfix]
    exact h'.2.2.2.2 b hb c hc (Ne.symm hcb) _ (hgr c hc).1
  · intro hbR
    exact absurd hb hbR

theorem stepM_core (hp : 0 < p) (x la' : C') (t : ℝ) (R : Finset C')
    (hproj : ∀ r ∈ admissibleNormRadii C' p, ∃ π, projectorsAtRadius B x la' t R r π) :
    ∃ E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'),
      (∀ r ∈ admissibleNormRadii C' p, ∀ b ∈ R,
        (∀ i j, E b r i j ∈ tateAlgebraEqualRadius C' g r) ∧ E b r * E b r = E b r ∧
        B.e r * E b r = E b r ∧ E b r * B.e r = E b r ∧
        (∀ b' ∈ R, b' ≠ b → E b r * E b' r = 0) ∧
        (∀ w, (w ∈ idempotentBundleSections (B.e r) r ∧ (E b r).mulVec w = w) ↔
          w ∈ sectionsOfGrowthLe B (x + la' * b) t r)) ∧
      (∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ b ∈ R,
        E b r * E b r' = E b r' ∧ E b r' * E b r = E b r) ∧
      (∀ r ∈ admissibleNormRadii C' p, ∑ b ∈ R, E b r = B.e r) := by
  classical
  choose π hπ using hproj
  let E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C') := fun b r =>
    if hr : r ∈ admissibleNormRadii C' p then matrixOfProjector (B.e r) (π r hr b) else 0
  have hE : ∀ b r (hr : r ∈ admissibleNormRadii C' p), E b r = matrixOfProjector (B.e r) (π r hr b) :=
    fun b r hr => dif_pos hr
  have spec : ∀ r (hr : r ∈ admissibleNormRadii C' p) b, b ∈ R → _ := fun r hr b hb =>
    matrixOfProjectorSpec_thm C' g B.n r (pos_of_mem_admissibleNormRadii hp hr) (B.e r) (B.e_mem r hr) (B.e_idem r hr)
      (π r hr b) ((hπ r hr).1 b hb)
  have orth := fun r (hr : r ∈ admissibleNormRadii C' p) =>
    matrixOfProjectorOrthogonalSum_thm C' g B.n r (pos_of_mem_admissibleNormRadii hp hr) (B.e r) (B.e_mem r hr)
      (B.e_idem r hr) R (π r hr) (hπ r hr).1
  refine ⟨E, fun r hr b hb => ?_, fun r hr r' hr' hle b hb => ?_, fun r hr => ?_⟩
  · obtain ⟨s1, s2, s3, s4, s5⟩ := spec r hr b hb
    rw [hE b r hr]
    refine ⟨s1, s3, s4, s5, fun b' hb' hbb' => ?_, fun w => ⟨fun ⟨hw, hfix⟩ => ?_, fun hw => ?_⟩⟩
    · rw [hE b' r hr]
      exact (orth r hr).1 b hb b' hb' ((hπ r hr).2.2.2.2 b hb b' hb' (Ne.symm hbb'))
    · rw [s2 w hw] at hfix
      rw [← hfix]
      exact (hπ r hr).2.1 b hb w hw
    · have hsec : w ∈ idempotentBundleSections (B.e r) r := hw.1
      exact ⟨hsec, by rw [s2 w hsec]; exact (hπ r hr).2.2.1 b hb w hw⟩
  · rw [hE b r hr, hE b r' hr']
    have hr'0 : 0 < r' := pos_of_mem_admissibleNormRadii hp hr'
    exact matrixOfProjectorRestriction_thm C' g B.n r r' hr'0 hle (B.e r) (B.e r') (B.e_mem r hr)
      (B.e_idem r hr) (B.e_mem r' hr') (B.e_idem r' hr') (B.idempotent_compat r hr r' hr' hle).1
      (B.idempotent_compat r hr r' hr' hle).2 (π r hr b) (π r' hr' b) ((hπ r hr).1 b hb)
      ((hπ r' hr').1 b hb)
      (fun w hw => projs_agree B hp x la' t R hr hr' hle (hπ r hr) (hπ r' hr') b hb w hw)
  · rw [Finset.sum_congr rfl fun b _ => hE b r hr]
    exact (orth r hr).2 (hπ r hr).2.2.2.1

theorem exists_compatible_idempotent_projectors [CompleteSpace C'] [IsAlgClosed C'] (hp : 0 < p) (x la' : C') (hla : la' ≠ 0)
    (P₀ : Polynomial C') (ε' : C') (hε : ‖ε'‖ < 1) (hε0 : ε' ≠ 0) (hP : P₀.Monic)
    (hPc : ∀ i, ‖P₀.coeff i‖ ≤ 1)
    (R : Finset C') (hR : AbsoluteGrothendieck.isRootClusterRepresentatives P₀ (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) R)
    (hd : ∀ r ∈ admissibleNormRadii C' p, derivationBoundAtRadius d r)
    (ht : ∀ r ∈ admissibleNormRadii C' p, 1 / r ≤ ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree)
    (hNo : ∀ r ∈ admissibleNormRadii C' p, ∃ No : Set (Fin B.n → MvPowerSeries (Fin g) C'),
      No ⊆ idempotentBundleSections (B.e r) r ∧ (∃ K : ℝ, ∀ w ∈ No, vectorGaussNorm r w ≤ K) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r w ≤ δ → w ∈ No) ∧
      (∀ w ∈ No, normalizedShiftedConnection B x la' w ∈ No) ∧
      (∀ w ∈ No, ∃ w' ∈ No, polynomialOperatorApplyVector P₀ (normalizedShiftedConnection B x la') w =
        (MvPowerSeries.C ε' : MvPowerSeries (Fin g) C') • w')) :
    ∃ E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'),
      (∀ r ∈ admissibleNormRadii C' p, ∀ b ∈ R,
        (∀ i j, E b r i j ∈ tateAlgebraEqualRadius C' g r) ∧ E b r * E b r = E b r ∧
        B.e r * E b r = E b r ∧ E b r * B.e r = E b r ∧
        (∀ b' ∈ R, b' ≠ b → E b r * E b' r = 0) ∧
        (∀ w, (w ∈ idempotentBundleSections (B.e r) r ∧ (E b r).mulVec w = w) ↔
          w ∈ sectionsOfGrowthLe B (x + la' * b) (‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) r)) ∧
      (∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ b ∈ R,
        E b r * E b r' = E b r' ∧ E b r' * E b r = E b r) ∧
      (∀ r ∈ admissibleNormRadii C' p, ∑ b ∈ R, E b r = B.e r) := by
  refine stepM_core B hp x la' _ R fun r hr => ?_
  obtain ⟨No, hNo1, hb, ho, hU, hP0⟩ := hNo r hr
  exact step_projs B (pos_of_mem_admissibleNormRadii hp hr) hr (hd r hr) x la' hla P₀ ε' hε hε0 hP hPc No hNo1
    hb ho hU hP0 R hR (ht r hr)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
