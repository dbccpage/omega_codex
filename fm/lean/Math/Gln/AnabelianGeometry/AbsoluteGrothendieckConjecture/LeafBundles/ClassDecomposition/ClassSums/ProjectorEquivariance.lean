import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.CommuteWithUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LargerDisc

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem idempotentBundleSections_of_radius_le (N : leafBundle S L Y) {r r' : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hr' : r' ∈ admissibleNormRadii Cp p) (hle : r ≤ r') {u : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hu : u ∈ idempotentBundleSections (N.B.e r') r') : u ∈ idempotentBundleSections (N.B.e r) r := by
  refine ⟨fun i => mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hr).1 hle (hu.1 i), ?_⟩
  conv_lhs => rw [← hu.2]
  rw [Matrix.mulVec_mulVec, (N.B.idempotent_compat r' hr' r hr hle).2, hu.2]

theorem F_rho (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))) (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP)
    (hL : classSumsLinear N P eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖))
    (σ : N.H) {x y : Cp}
    (hxy : congrModDisc S ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (chiTwistedAction S σ x) y)
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hidem : levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) y r *
      levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) y r =
      levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) y r)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ subbundleSections N (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) x r) r) :
    N.B.ρ σ w ∈ subbundleSections N (levelClassProjector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) y r) r := by
  classical
  set μ : ℝ := (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖ with hμdef
  have hμ : 0 ≤ μ := by positivity
  obtain ⟨hjn, hr0, hrk, hrn⟩ := leastLevelForRadius_spec Y j hr.2.1
  set n := leastLevelForRadius Y j r with hn
  set r' := Y.rk (n - j) with hr'def
  have hr' : r' ∈ admissibleNormRadii Cp p := Y.rk_mem (n - j)
  set col : Fin N.B.n → Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
    fun l i => N.B.e (Y.rho n) i l with hcol
  have hcolsec : ∀ l, col l ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := fun l => col_mem_idempotentBundleSections N n l
  have hpc := fun {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
      (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) =>
    section_eq_sum_directImageSection_pieces N P eqv hW hsec hna n hjn hr0 XP EP
      (fun x hx => (hB.2.1 _ hr' x hx).1) (fun x hx => (hB.2.1 _ hr' x hx).2.1)
      (fun x hx => (hB.2.1 _ hr' x hx).2.2.1)
      (fun x hx w hw => ((hB.2.1 _ hr' x hx).2.2.2.2.2.1 w).1 hw) (hB.2.2.2.1 _ hr') hv
  have hcls : ∀ l, N.B.ρ σ (classSumVector N j eqv XP EP μ r' x (col l)) =
      classSumVector N j eqv XP EP μ r' y (N.B.ρ σ (col l)) := by
    intro l
    have h1 := hpc (hcolsec l)
    have h2 := hpc (N.B.ρ_mem _ (Y.rho_mem n) σ _ (hcolsec l))
    unfold classSumVector projectedPiece
    symm
    convert class_rhoI N σ hr' hμ XP (fun x => (p : Cp) ^ j * Y.cs * x)
      (centre_sep hB.1) _ _ h2.2 h1.2 (by rw [← h2.1, ← h1.1]) hxy using 2
  have hK : ∀ (c : Cp) (v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp),
      v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) →
      (levelClassProjector N j eqv XP EP μ c r).mulVec v = classSumVector N j eqv XP EP μ r' c v :=
    fun c v hv => classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr n hjn hr0 hrn hv c
  have hclsec : ∀ (c : Cp) (v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp),
      v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) →
      classSumVector N j eqv XP EP μ r' c v ∈ idempotentBundleSections (N.B.e r) r := by
    intro c v hv
    refine idempotentBundleSections_of_radius_le N hr hr' hrk ?_
    unfold classSumVector
    exact sec_sum_mem _ _ fun x hx => ((hpc hv).2 x (Finset.mem_filter.1 hx).1).1
  have hwe : (N.B.e (Y.rho n)).mulVec w = w := by
    conv_lhs => rw [← hw.1.2]
    rw [Matrix.mulVec_mulVec, (N.B.idempotent_compat _ (Y.rho_mem n) r hr hrn).1, hw.1.2]
  have hwcol : w = ∑ l, w l • col l := section_eq_sum_smul_matrixColumn (r := r) ⟨hw.1.1, hwe⟩
  have hwF : w = ∑ l, w l • classSumVector N j eqv XP EP μ r' x (col l) := by
    conv_lhs => rw [← hw.2, hwcol]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, hK x (col l) (hcolsec l)]
  have hρw : N.B.ρ σ w = ∑ l, Y.act σ (w l) •
      (levelClassProjector N j eqv XP EP μ y r).mulVec (N.B.ρ σ (col l)) := by
    conv_lhs => rw [hwF]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [N.B.ρ_semi r hr σ _ (hw.1.1 l) _ (hclsec x (col l) (hcolsec l)), hcls l,
      hK y _ (N.B.ρ_mem _ (Y.rho_mem n) σ _ (hcolsec l))]
  refine ⟨N.B.ρ_mem r hr σ w hw.1, ?_⟩
  rw [hρw, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hidem]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
