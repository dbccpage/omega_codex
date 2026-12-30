import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Defs

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def splittingConclusions {g : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {act : H → MvPowerSeries (Fin g) Cp → MvPowerSeries (Fin g) Cp}
    {d : Derivation Cp (MvPowerSeries (Fin g) Cp) (MvPowerSeries (Fin g) Cp)}
    (B : polydiscConnectionBundle p Cp g act d) (X : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) Cp)) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → (p : ℝ) < ‖x - y‖) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X,
      (∀ i j, E x r i j ∈ tateAlgebraEqualRadius Cp g r) ∧ E x r * E x r = E x r ∧
      B.e r * E x r = E x r ∧ E x r * B.e r = E x r ∧
      (∀ y ∈ X, y ≠ x → E x r * E y r = 0) ∧
      (∀ w, (w ∈ idempotentBundleSections (B.e r) r ∧ (E x r).mulVec w = w) ↔ w ∈ slowGrowthSections B x r) ∧
      (∀ ε : ℝ, 0 < ε → ∃ P : Polynomial Cp, ∀ w ∈ idempotentBundleSections (B.e r) r,
        vectorGaussNorm r ((E x r).mulVec w - polynomialOperatorApplyVector P B.na w) ≤ ε * vectorGaussNorm r w)) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ X,
      E x r * E x r' = E x r' ∧ E x r' * E x r = E x r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ X, E x r = B.e r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ y : Cp, (∀ x ∈ X, (p : ℝ) < ‖y - x‖) →
      ∀ w ∈ slowGrowthSections B y r, w = 0)

theorem splitFor_body {g : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {act : H → MvPowerSeries (Fin g) Cp → MvPowerSeries (Fin g) Cp}
    {d : Derivation Cp (MvPowerSeries (Fin g) Cp) (MvPowerSeries (Fin g) Cp)}
    {B : polydiscConnectionBundle p Cp g act d} (h : splitsByClasses B) : ∃ X E, splittingConclusions B X E := by
  obtain ⟨X, h1, E, h2⟩ := h
  exact ⟨X, E, h1, h2⟩

theorem col_fixed {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (hM : M * M = M)
    (l : Fin n) : M.mulVec (fun i => M i l) = fun i => M i l := by
  funext i
  have h := congrFun (congrFun hM i) l
  rw [Matrix.mul_apply] at h
  simpa [Matrix.mulVec, dotProduct] using h

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem col_mem_idempotentBundleSections (n : ℕ) (l : Fin N.B.n) :
    (fun i => N.B.e (Y.rho n) i l) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
  ⟨fun i => N.B.e_mem _ (Y.rho_mem n) i l, col_fixed _ (N.B.e_idem _ (Y.rho_mem n)) l⟩

theorem col_pieces (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (l : Fin N.B.n) :
    (fun i => N.B.e (Y.rho (leastLevelForRadius Y j r)) i l) =
        ∑ x ∈ XP, projectedPiece N j eqv EP (Y.rk (leastLevelForRadius Y j r - j)) x
          (fun i => N.B.e (Y.rho (leastLevelForRadius Y j r)) i l) ∧
      ∀ x ∈ XP, projectedPiece N j eqv EP (Y.rk (leastLevelForRadius Y j r - j)) x
          (fun i => N.B.e (Y.rho (leastLevelForRadius Y j r)) i l) ∈
        idempotentBundleSections (N.B.e (Y.rk (leastLevelForRadius Y j r - j))) (Y.rk (leastLevelForRadius Y j r - j)) ∧
      sectionGrowthLe N (Y.rk (leastLevelForRadius Y j r - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (projectedPiece N j eqv EP (Y.rk (leastLevelForRadius Y j r - j)) x
          (fun i => N.B.e (Y.rho (leastLevelForRadius Y j r)) i l)) := by
  have hs := leastLevelForRadius_spec Y j hr.2.1
  have hr' := Y.rk_mem (leastLevelForRadius Y j r - j)
  exact section_eq_sum_directImageSection_pieces N P eqv hW hsec hna _ hs.1 hs.2.1 XP EP
    (fun x hx => (hB.2.1 _ hr' x hx).1) (fun x hx => (hB.2.1 _ hr' x hx).2.1)
    (fun x hx => (hB.2.1 _ hr' x hx).2.2.1) (fun x hx w hw => ((hB.2.1 _ hr' x hx).2.2.2.2.2.1 w).1 hw)
    (hB.2.2.2.1 _ hr') (col_mem_idempotentBundleSections N _ l)

theorem levelClassProjector_tate (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) (μ : ℝ) (c : Cp) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    ∀ i l, levelClassProjector N j eqv XP EP μ c r i l ∈ tateAlgebraEqualRadius Cp S.g r := by
  classical
  have hs := leastLevelForRadius_spec Y j hr.2.1
  have hr0 : 0 < r := radii_pos' hr |>.1
  have hM : ∀ i l, classSumMatrix N j eqv XP EP μ (leastLevelForRadius Y j r) c i l ∈ tateAlgebraEqualRadius Cp S.g r := by
    intro i l
    have hp := col_pieces N P eqv hW hsec hna hB hr l
    unfold classSumMatrix classSumVector
    rw [Finset.sum_apply]
    refine Subring.sum_mem _ fun x hx => ?_
    exact mem_tateAlgebraEqualRadius_of_radius_le hr0 hs.2.2.1 ((hp.2 x (Finset.mem_filter.1 hx).1).1.1 i)
  intro i l
  unfold levelClassProjector
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => (tateAlgebraEqualRadius Cp S.g r).mul_mem (hM i k) (N.B.e_mem r hr k l)

open Classical in
theorem levelClassProjector_sum (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) {μ : ℝ} (hμ : 0 ≤ μ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    ∑ c ∈ latticeDiscClassReps S μ hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
      levelClassProjector N j eqv XP EP μ c r = N.B.e r := by
  have hs := leastLevelForRadius_spec Y j hr.2.1
  set n := leastLevelForRadius Y j r with hn
  have hMarkedBlockSum : ∑ c ∈ latticeDiscClassReps S μ hμ (XP.image fun x => (p : Cp) ^ j * Y.cs * x),
      classSumMatrix N j eqv XP EP μ n c = N.B.e (Y.rho n) := by
    refine Matrix.ext fun i l => ?_
    have hp := col_pieces N P eqv hW hsec hna hB hr l
    rw [Matrix.sum_apply]
    unfold classSumMatrix classSumVector
    simp only [Finset.sum_apply]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hcol : N.B.e (Y.rho n) i l = ∑ x ∈ XP, projectedPiece N j eqv EP (Y.rk (n - j)) x
        (fun i => N.B.e (Y.rho n) i l) i := by
      have h := congrFun hp.1 i
      rw [Finset.sum_apply] at h
      exact h
    rw [hcol]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨c, hc, hq, huniq⟩ := latticeDiscClassReps_cover S hμ _ _ (Finset.mem_image_of_mem _ hx)
    rw [Finset.sum_eq_single_of_mem c hc (fun c' hc' hne => if_neg fun h => hne (huniq c' hc' h)),
      if_pos hq]
  unfold levelClassProjector
  rw [← Finset.sum_mul, ← hn, hMarkedBlockSum]
  exact (N.B.idempotent_compat _ (Y.rho_mem n) r hr hs.2.2.2).1

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
