import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.ChangeOfCentresIndexed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PartitionOfIdempotent

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem centre_sep {j : ℕ} {XP : Finset Cp}
    (hX : ∀ x ∈ XP, ∀ y ∈ XP, x ≠ y → (p : ℝ) < ‖x - y‖) :
    ∀ x ∈ XP, ∀ y ∈ XP, x ≠ y → (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖ <
      ‖(p : Cp) ^ j * Y.cs * x - (p : Cp) ^ j * Y.cs * y‖ := by
  intro x hx y hy hxy
  have hA : 0 < ‖(p : Cp) ^ j * Y.cs‖ := by
    refine norm_pos_iff.2 (mul_ne_zero (pow_ne_zero _ ?_) Y.cs_ne)
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← mul_sub, norm_mul ((p : Cp) ^ j * Y.cs) (x - y), mul_comm (p : ℝ)]
  exact mul_lt_mul_of_pos_left (hX x hx y hy hxy) hA

theorem classSumVector_ua_smul (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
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
    (hB : splittingConclusions P XP EP) (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0)
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n))
    (c0 : Cp) :
    classSumVector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (Y.rk (n - j)) c0 (Y.ua a • v) =
      Y.ua a • classSumVector N j eqv XP EP ((p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖) (Y.rk (n - j)) c0 v := by
  classical
  have hr' := Y.rk_mem (n - j)
  have hv' : Y.ua a • v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
    sec_smul_mem (ua_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) ha) hv
  have hpc := fun {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
      (hw : w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) =>
    section_eq_sum_directImageSection_pieces N P eqv hW hsec hna n hjn hr0 XP EP
      (fun x hx => (hB.2.1 _ hr' x hx).1) (fun x hx => (hB.2.1 _ hr' x hx).2.1)
      (fun x hx => (hB.2.1 _ hr' x hx).2.2.1)
      (fun x hx w hw => ((hB.2.1 _ hr' x hx).2.2.2.2.2.1 w).1 hw) (hB.2.2.2.1 _ hr') hw
  have h1 := hpc hv
  have h2 := hpc hv'
  unfold classSumVector projectedPiece
  convert class_uaI N hr' (by positivity) XP (fun x => (p : Cp) ^ j * Y.cs * x)
    (centre_sep hB.1) ha (ua_mem_tateAlgebraEqualRadius (Y := Y) hr' ha) _ _ h2.2 h1.2
    (by rw [← h2.1, ← h1.1]) c0 using 2

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
