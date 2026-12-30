import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PullbackNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetModule

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem shiftedConnection_smul_of_mem_sections (N : leafBundle S L Y) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (y c : Cp)
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ idempotentBundleSections (N.B.e r) r) :
    shiftedLeafConnection N y (c • v) = c • shiftedLeafConnection N y v := by
  unfold shiftedLeafConnection
  rw [connection_smul_of_mem_sections N.B hr c hv, smul_sub, smul_comm]

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem directImageSection_mem_sections_and_norm_le
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hr0 : Y.rho L.n0 ≤ r) {u : Fin P.n → MvPowerSeries (Fin S.g) Cp}
    (hu : u ∈ idempotentBundleSections (P.e r) r) :
    sectionFromDirectImage Y j (u ∘ eqv.symm) ∈ idempotentBundleSections (N.B.e r) r ∧
      vectorGaussNorm r (sectionFromDirectImage Y j (u ∘ eqv.symm)) ≤ vectorGaussNorm r u := by
  obtain ⟨ht, he⟩ := (hsec r hr hr0 u).1 hu
  obtain ⟨h1, h2⟩ := vectorGaussNorm_directImageSection_le (Y := Y) j hr (u ∘ eqv.symm) (fun q => ht _)
    (vectorGaussNorm_nonneg₄ r u) (fun q => gauss_le_vnorm r u _)
  refine ⟨⟨h1, ?_⟩, h2⟩
  rw [← he, Matrix.mulVec_mulVec, (N.B.idempotent_compat r hr _ (Y.rho_mem _) hr0).1]

theorem shiftedConnection_directImageSection
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hr0 : Y.rho L.n0 ≤ r) (x : Cp)
    {u : Fin P.n → MvPowerSeries (Fin S.g) Cp} (hu : u ∈ idempotentBundleSections (P.e r) r) :
    shiftedLeafConnection N ((p : Cp) ^ j * Y.cs * x) (sectionFromDirectImage Y j (u ∘ eqv.symm)) =
      ((p : Cp) ^ j * Y.cs) • sectionFromDirectImage Y j (shiftedConnection P x u ∘ eqv.symm) := by
  have hl : ((p : Cp) ^ j * Y.cs) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) Y.cs_ne
  have hN : N.B.na (sectionFromDirectImage Y j (u ∘ eqv.symm)) =
      ((p : Cp) ^ j * Y.cs) • sectionFromDirectImage Y j (P.na u ∘ eqv.symm) := by
    rw [hna r hr hr0 u hu, Csmul_eq, smul_smul, mul_inv_cancel₀ hl, one_smul]
  unfold shiftedLeafConnection shiftedConnection
  rw [hN, show (P.na u - (MvPowerSeries.C x : MvPowerSeries (Fin S.g) Cp) • u) ∘ eqv.symm =
      P.na u ∘ eqv.symm - (MvPowerSeries.C x : MvPowerSeries (Fin S.g) Cp) • (u ∘ eqv.symm) from rfl,
    directImageSection_sub, phi_Csmul, smul_sub, Csmul_eq, Csmul_eq, smul_smul]

theorem shiftedConnection_iterate_directImageSection
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hr0 : Y.rho L.n0 ≤ r) (x : Cp)
    {u : Fin P.n → MvPowerSeries (Fin S.g) Cp} (hu : u ∈ idempotentBundleSections (P.e r) r) (k : ℕ) :
    (shiftedConnection P x)^[k] u ∈ idempotentBundleSections (P.e r) r ∧
      (shiftedLeafConnection N ((p : Cp) ^ j * Y.cs * x))^[k] (sectionFromDirectImage Y j (u ∘ eqv.symm)) =
        ((p : Cp) ^ j * Y.cs) ^ k • sectionFromDirectImage Y j ((shiftedConnection P x)^[k] u ∘ eqv.symm) := by
  induction k with
  | zero => exact ⟨hu, by simp⟩
  | succ k ih =>
    obtain ⟨hk, hk'⟩ := ih
    refine ⟨by rw [Function.iterate_succ_apply']; exact shiftedConnection_mem P hr x hk, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk',
      shiftedConnection_smul_of_mem_sections N hr _ _ (directImageSection_mem_sections_and_norm_le N P eqv hsec hr hr0 hk).1,
      shiftedConnection_directImageSection N P eqv hna hr hr0 x hk, smul_smul, pow_succ]

theorem phi_slow
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hr0 : Y.rho L.n0 ≤ r) {x : Cp}
    {w : Fin P.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ slowGrowthSections P x r) :
    sectionFromDirectImage Y j (w ∘ eqv.symm) ∈ idempotentBundleSections (N.B.e r) r ∧
      sectionGrowthLe N r ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (sectionFromDirectImage Y j (w ∘ eqv.symm)) := by
  refine ⟨(directImageSection_mem_sections_and_norm_le N P eqv hsec hr hr0 hw.1).1, fun t ht => ?_⟩
  have hl : ((p : Cp) ^ j * Y.cs) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) Y.cs_ne
  have hlp : 0 < ‖(p : Cp) ^ j * Y.cs‖ := norm_pos_iff.2 hl
  have hs : (p : ℝ) < t / ‖(p : Cp) ^ j * Y.cs‖ := (lt_div_iff₀ hlp).2 ht
  obtain ⟨K, hK⟩ := hw.2 _ hs
  refine ⟨K, fun k => ?_⟩
  obtain ⟨hk, hk'⟩ := shiftedConnection_iterate_directImageSection N P eqv hsec hna hr hr0 x hw.1 k
  rw [hk', vectorGaussNorm_smul₂, norm_pow]
  calc ‖(p : Cp) ^ j * Y.cs‖ ^ k * vectorGaussNorm r (sectionFromDirectImage Y j ((shiftedConnection P x)^[k] w ∘ eqv.symm))
      ≤ ‖(p : Cp) ^ j * Y.cs‖ ^ k * (K * (t / ‖(p : Cp) ^ j * Y.cs‖) ^ k) :=
        mul_le_mul_of_nonneg_left ((directImageSection_mem_sections_and_norm_le N P eqv hsec hr hr0 hk).2.trans (hK k))
          (pow_nonneg (norm_nonneg _) k)
    _ = K * t ^ k := by
        rw [div_pow]
        field_simp

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
