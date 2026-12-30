import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PieceAdditivity

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem E_eR' {g : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    {act : H → MvPowerSeries (Fin g) Cp → MvPowerSeries (Fin g) Cp}
    {d : Derivation Cp (MvPowerSeries (Fin g) Cp) (MvPowerSeries (Fin g) Cp)}
    {B : polydiscConnectionBundle p Cp g act d} {X : Finset Cp}
    {E : Cp → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) Cp)} (hB : splittingConclusions B X E)
    {r R : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hR : R ∈ admissibleNormRadii Cp p) {x : Cp} (hx : x ∈ X) :
    E x r * B.e R = E x R := by
  rcases le_total r R with hrR | hRr
  · exact splittingIdempotent_mul_e_of_le hB hr hR hrR hx
  · rw [← hB.2.2.2.1 R hR, Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => ?_]
    · exact (hB.2.2.1 r hr R hR hRr x hx).1
    · rw [← (hB.2.2.1 r hr R hR hRr y hy).1, ← mul_assoc, (hB.2.1 r hr x hx).2.2.2.2.1 y hy hyx, zero_mul]

theorem e_rho_pair (N : leafBundle S L Y) (a b : ℕ) :
    N.B.e (Y.rho a) * N.B.e (Y.rho b) = N.B.e (Y.rho b) := by
  rcases le_total (Y.rho a) (Y.rho b) with h | h
  · exact (N.B.idempotent_compat _ (Y.rho_mem b) _ (Y.rho_mem a) h).2
  · exact (N.B.idempotent_compat _ (Y.rho_mem a) _ (Y.rho_mem b) h).1

theorem sec_rho_mono (N : leafBundle S L Y) {a b : ℕ} (hab : Y.rho a ≤ Y.rho b)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e (Y.rho b)) (Y.rho b)) :
    w ∈ idempotentBundleSections (N.B.e (Y.rho a)) (Y.rho a) := by
  refine ⟨fun i => mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' (Y.rho_mem a)).1 hab (hw.1 i), ?_⟩
  conv_lhs => rw [← hw.2]
  rw [Matrix.mulVec_mulVec, e_rho_pair N a b, hw.2]

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem classSumVector_radius {XP : Finset Cp}
    {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) (μ : ℝ) {R1 R2 : ℝ} (h1 : R1 ∈ admissibleNormRadii Cp p)
    (h2 : R2 ∈ admissibleNormRadii Cp p) (c : Cp) {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : componentsInCoordinates Y j eqv v ∈ idempotentBundleSections (P.e R2) R2) :
    classSumVector N j eqv XP EP μ R1 c v = classSumVector N j eqv XP EP μ R2 c v := by
  classical
  unfold classSumVector
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold projectedPiece
  have hx' := (Finset.mem_filter.1 hx).1
  have h : (EP x R1).mulVec (componentsInCoordinates Y j eqv v) = (EP x R2).mulVec (componentsInCoordinates Y j eqv v) := by
    conv_lhs => rw [← hv.2]
    rw [Matrix.mulVec_mulVec, E_eR' hB h1 h2 hx']
  rw [h]

def classSumsLinear (XP : Finset Cp)
    (EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)) (μ : ℝ) : Prop :=
  ∀ m : ℕ, L.n0 + j ≤ m → Y.rho L.n0 ≤ Y.rk (m - j) → ∀ f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho m),
    ∀ v ∈ idempotentBundleSections (N.B.e (Y.rho m)) (Y.rho m), ∀ c : Cp,
      classSumVector N j eqv XP EP μ (Y.rk (m - j)) c (f • v) =
        f • classSumVector N j eqv XP EP μ (Y.rk (m - j)) c v

theorem classProjector_eq_classSum_aux (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) {μ : ℝ} (hL : classSumsLinear N P eqv XP EP μ)
    (n n' m : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    (hjm : L.n0 + j ≤ m) (hrm : Y.rho L.n0 ≤ Y.rk (m - j))
    (hmn : Y.rho m ≤ Y.rho n) (hmn' : Y.rho m ≤ Y.rho n')
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) (c : Cp) :
    (classSumMatrix N j eqv XP EP μ n' c).mulVec w = classSumVector N j eqv XP EP μ (Y.rk (n - j)) c w := by
  have hRm := Y.rk_mem (m - j)
  have hwm := sec_rho_mono N hmn hw
  have hcol : ∀ l, (fun i => N.B.e (Y.rho n') i l) ∈ idempotentBundleSections (N.B.e (Y.rho m)) (Y.rho m) :=
    fun l => sec_rho_mono N hmn' (col_mem_idempotentBundleSections N n' l)
  have hexp : (classSumMatrix N j eqv XP EP μ n' c).mulVec w =
      ∑ l, w l • classSumVector N j eqv XP EP μ (Y.rk (n' - j)) c (fun i => N.B.e (Y.rho n') i l) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, classSumMatrix]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hwe : (N.B.e (Y.rho n')).mulVec w = w := by
    conv_lhs => rw [← hw.2]
    rw [Matrix.mulVec_mulVec, e_rho_pair N n' n, hw.2]
  rw [hexp]
  have hstep : ∀ l, w l • classSumVector N j eqv XP EP μ (Y.rk (n' - j)) c (fun i => N.B.e (Y.rho n') i l) =
      classSumVector N j eqv XP EP μ (Y.rk (m - j)) c (w l • fun i => N.B.e (Y.rho n') i l) := by
    intro l
    rw [classSumVector_radius N P eqv hB μ (Y.rk_mem _) hRm c
      (componentsInCoordinates_sec N P eqv hW hsec m hjm hrm (hcol l)), hL m hjm hrm (w l) (hwm.1 l) _ (hcol l) c]
  rw [Finset.sum_congr rfl fun l _ => hstep l]
  rw [← classSumVector_sum N j eqv XP EP hW m hjm hrm Finset.univ
    (fun l => w l • fun i => N.B.e (Y.rho n') i l) (fun l _ i =>
      (tateAlgebraEqualRadius Cp S.g (Y.rho m)).mul_mem (hwm.1 l) ((hcol l).1 i)) μ _ c]
  rw [← eq_sum_cols _ hwe]
  exact classSumVector_radius N P eqv hB μ hRm (Y.rk_mem _) c
    (componentsInCoordinates_sec N P eqv hW hsec n hjn hr0 hw)

theorem classProjector_mulVec_eq_classSum (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) {μ : ℝ} (hL : classSumsLinear N P eqv XP EP μ)
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    (hrn : r ≤ Y.rho n) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) (c : Cp) :
    (levelClassProjector N j eqv XP EP μ c r).mulVec w = classSumVector N j eqv XP EP μ (Y.rk (n - j)) c w := by
  have hs := leastLevelForRadius_spec Y j hr.2.1
  have hew : (N.B.e r).mulVec w = w := by
    conv_lhs => rw [← hw.2]
    rw [Matrix.mulVec_mulVec, (N.B.idempotent_compat _ (Y.rho_mem n) r hr hrn).2, hw.2]
  unfold levelClassProjector
  rw [← Matrix.mulVec_mulVec, hew]
  rcases le_total (Y.rho n) (Y.rho (leastLevelForRadius Y j r)) with h | h
  · exact classProjector_eq_classSum_aux N P eqv hW hsec hB hL n _ n hjn hr0 hjn hr0 le_rfl h hw c
  · exact classProjector_eq_classSum_aux N P eqv hW hsec hB hL n _ _ hjn hr0 hs.1 hs.2.1 h le_rfl hw c

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
