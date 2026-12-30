import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LargerDisc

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

theorem levelClassProjector_e (XP : Finset Cp) (EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp))
    (μ : ℝ) (c : Cp) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    levelClassProjector N j eqv XP EP μ c r * N.B.e r = levelClassProjector N j eqv XP EP μ c r := by
  unfold levelClassProjector
  rw [mul_assoc, N.B.e_idem r hr]

theorem levelClassProjector_mul_radius (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) {μ : ℝ} (hL : classSumsLinear N P eqv XP EP μ) (c : Cp)
    {r r' : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (hr' : r' ∈ admissibleNormRadii Cp p) (hle : r' ≤ r)
    (hidem : ∀ s ∈ admissibleNormRadii Cp p,
      levelClassProjector N j eqv XP EP μ c s * levelClassProjector N j eqv XP EP μ c s = levelClassProjector N j eqv XP EP μ c s) :
    levelClassProjector N j eqv XP EP μ c r * levelClassProjector N j eqv XP EP μ c r' = levelClassProjector N j eqv XP EP μ c r' ∧
      levelClassProjector N j eqv XP EP μ c r' * levelClassProjector N j eqv XP EP μ c r = levelClassProjector N j eqv XP EP μ c r := by
  have hs := leastLevelForRadius_spec Y j hr.2.1
  set n := leastLevelForRadius Y j r with hn
  have hcol : ∀ l, (levelClassProjector N j eqv XP EP μ c r).mulVec (fun i => N.B.e (Y.rho n) i l) =
      (levelClassProjector N j eqv XP EP μ c r').mulVec (fun i => N.B.e (Y.rho n) i l) := by
    intro l
    rw [classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr n hs.1 hs.2.1 hs.2.2.2 (col_mem_idempotentBundleSections N n l) c,
      classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr' n hs.1 hs.2.1 (hle.trans hs.2.2.2) (col_mem_idempotentBundleSections N n l) c]
  have hFe : levelClassProjector N j eqv XP EP μ c r * N.B.e (Y.rho n) =
      levelClassProjector N j eqv XP EP μ c r' * N.B.e (Y.rho n) := by
    refine Matrix.ext fun i l => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact congrFun (hcol l) i
  have hc1 := (N.B.idempotent_compat _ (Y.rho_mem n) r' hr' (hle.trans hs.2.2.2)).1
  have hc2 := (N.B.idempotent_compat _ (Y.rho_mem n) r hr hs.2.2.2).1
  have ha : levelClassProjector N j eqv XP EP μ c r' = levelClassProjector N j eqv XP EP μ c r * N.B.e r' := by
    calc levelClassProjector N j eqv XP EP μ c r'
        = levelClassProjector N j eqv XP EP μ c r' * N.B.e r' := (levelClassProjector_e N P eqv XP EP μ c hr').symm
      _ = levelClassProjector N j eqv XP EP μ c r' * N.B.e (Y.rho n) * N.B.e r' := by rw [mul_assoc, hc1]
      _ = levelClassProjector N j eqv XP EP μ c r * N.B.e (Y.rho n) * N.B.e r' := by rw [hFe]
      _ = levelClassProjector N j eqv XP EP μ c r * N.B.e r' := by rw [mul_assoc, hc1]
  have hb : levelClassProjector N j eqv XP EP μ c r = levelClassProjector N j eqv XP EP μ c r' * N.B.e r := by
    calc levelClassProjector N j eqv XP EP μ c r
        = levelClassProjector N j eqv XP EP μ c r * N.B.e r := (levelClassProjector_e N P eqv XP EP μ c hr).symm
      _ = levelClassProjector N j eqv XP EP μ c r * N.B.e (Y.rho n) * N.B.e r := by rw [mul_assoc, hc2]
      _ = levelClassProjector N j eqv XP EP μ c r' * N.B.e (Y.rho n) * N.B.e r := by rw [hFe]
      _ = levelClassProjector N j eqv XP EP μ c r' * N.B.e r := by rw [mul_assoc, hc2]
  constructor
  · conv_lhs => rw [ha]
    rw [← mul_assoc, hidem r hr, ← ha]
  · conv_lhs => rw [hb]
    rw [← mul_assoc, hidem r' hr', ← hb]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
