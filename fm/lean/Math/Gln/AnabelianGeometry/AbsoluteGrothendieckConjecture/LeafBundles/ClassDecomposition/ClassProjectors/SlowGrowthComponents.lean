import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LargerDisc
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.GrowthBasic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem centres_sep {XP : Finset Cp} (hsep : ∀ x ∈ XP, ∀ y ∈ XP, x ≠ y → (p : ℝ) < ‖x - y‖) :
    ∀ x ∈ XP, ∀ y ∈ XP, x ≠ y →
      p * ‖(p : Cp) ^ j * Y.cs‖ < ‖(p : Cp) ^ j * Y.cs * x - (p : Cp) ^ j * Y.cs * y‖ := by
  intro x hx y hy hxy
  have hl : ((p : Cp) ^ j * Y.cs) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) Y.cs_ne
  set l := (p : Cp) ^ j * Y.cs with hl'
  have h : ‖l * x - l * y‖ = ‖l‖ * ‖x - y‖ := by rw [← mul_sub, norm_mul]
  rw [h, mul_comm (p : ℝ)]
  exact mul_lt_mul_of_pos_left (hsep x hx y hy hxy) (norm_pos_iff.2 hl)

open Classical in
theorem projectedPiece_piece (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) (m : ℕ) (hjm : L.n0 + j ≤ m) (hrm : Y.rho L.n0 ≤ Y.rk (m - j))
    {u : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hu : u ∈ idempotentBundleSections (N.B.e (Y.rho m)) (Y.rho m))
    (hu' : u ∈ idempotentBundleSections (N.B.e (Y.rk (m - j))) (Y.rk (m - j))) {x0 : Cp} (hx0 : x0 ∈ XP)
    (hslow : sectionGrowthLe N (Y.rk (m - j)) ((p : Cp) ^ j * Y.cs * x0) (p * ‖(p : Cp) ^ j * Y.cs‖) u) :
    ∀ x ∈ XP, projectedPiece N j eqv EP (Y.rk (m - j)) x u = if x = x0 then u else 0 := by
  classical
  have hR := Y.rk_mem (m - j)
  have hμ : 0 ≤ p * ‖(p : Cp) ^ j * Y.cs‖ := mul_nonneg (Nat.cast_nonneg p) (norm_nonneg _)
  obtain ⟨hsum, hpc⟩ := section_eq_sum_directImageSection_pieces N P eqv hW hsec hna m hjm hrm XP EP
    (fun x hx => (hB.2.1 _ hR x hx).1) (fun x hx => (hB.2.1 _ hR x hx).2.1)
    (fun x hx => (hB.2.1 _ hR x hx).2.2.1) (fun x hx w hw => ((hB.2.1 _ hR x hx).2.2.2.2.2.1 w).1 hw)
    (hB.2.2.2.1 _ hR) hu
  have hite : ∀ x, (if x = x0 then u else 0) ∈ idempotentBundleSections (N.B.e (Y.rk (m - j))) (Y.rk (m - j)) ∧
      sectionGrowthLe N (Y.rk (m - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (if x = x0 then u else 0) := by
    intro x
    split_ifs with h
    · subst h; exact ⟨hu', hslow⟩
    · exact ⟨sec_zero_mem _ _, sectionGrowthLe_zero N hR _ _⟩
  have hq : ∀ x ∈ XP,
      projectedPiece N j eqv EP (Y.rk (m - j)) x u - (if x = x0 then u else 0) ∈
        idempotentBundleSections (N.B.e (Y.rk (m - j))) (Y.rk (m - j)) ∧
      sectionGrowthLe N (Y.rk (m - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (projectedPiece N j eqv EP (Y.rk (m - j)) x u - (if x = x0 then u else 0)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpc x hx
    obtain ⟨h3, h4⟩ := hite x
    refine ⟨sec_sub_mem h1 h3, ?_⟩
    rw [sub_eq_add_neg]
    exact sectionGrowthLe_add N hR hμ h1 (sec_neg_mem h3) h2 (sectionGrowthLe_neg N hR h3 h4)
  have h0 : ∑ x ∈ XP, (projectedPiece N j eqv EP (Y.rk (m - j)) x u - (if x = x0 then u else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' XP x0, if_pos hx0]
    exact sub_eq_zero.2 hsum.symm
  intro x hx
  exact sub_eq_zero.1 (uniq_slow N hR XP (fun x => (p : Cp) ^ j * Y.cs * x) hμ
    (centres_sep hB.1) _ (fun x hx => (hq x hx).1) (fun x hx => (hq x hx).2) h0 x hx)

open Classical in
theorem classSumVector_piece (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) (m : ℕ) (hjm : L.n0 + j ≤ m) (hrm : Y.rho L.n0 ≤ Y.rk (m - j))
    {u : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hu : u ∈ idempotentBundleSections (N.B.e (Y.rho m)) (Y.rho m))
    (hu' : u ∈ idempotentBundleSections (N.B.e (Y.rk (m - j))) (Y.rk (m - j))) {x0 : Cp} (hx0 : x0 ∈ XP)
    (hslow : sectionGrowthLe N (Y.rk (m - j)) ((p : Cp) ^ j * Y.cs * x0) (p * ‖(p : Cp) ^ j * Y.cs‖) u)
    (c : Cp) :
    classSumVector N j eqv XP EP (p * ‖(p : Cp) ^ j * Y.cs‖) (Y.rk (m - j)) c u =
      if congrModDisc S (p * ‖(p : Cp) ^ j * Y.cs‖) ((p : Cp) ^ j * Y.cs * x0) c then u else 0 := by
  unfold classSumVector
  rw [Finset.sum_congr rfl fun x hx => projectedPiece_piece N P eqv hW hsec hna hB m hjm hrm hu hu' hx0 hslow
    x (Finset.mem_filter.1 hx).1, Finset.sum_ite_eq']
  by_cases h : congrModDisc S (p * ‖(p : Cp) ^ j * Y.cs‖) ((p : Cp) ^ j * Y.cs * x0) c
  · rw [if_pos (Finset.mem_filter.2 ⟨hx0, h⟩), if_pos h]
  · have hm : x0 ∉ XP.filter (fun x => congrModDisc S (p * ‖(p : Cp) ^ j * Y.cs‖) ((p : Cp) ^ j * Y.cs * x) c) :=
      fun hm => h (Finset.mem_filter.1 hm).2
    rw [if_neg hm, if_neg h]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
