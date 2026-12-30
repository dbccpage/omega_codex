import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PullbackGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.DirectImage

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (Y) in
def recomposeAddHom (j n : ℕ) :
    (Fin n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) →+ (Fin n → MvPowerSeries (Fin S.g) Cp) where
  toFun w := sectionFromDirectImage Y j w
  map_zero' := by
    funext i
    exact isogenyRecombine_zero (Y := Y) j
  map_add' w w' := directImageSection_add j w w'

variable (Y) in
def componentsInCoordinates (j : ℕ) {m n : ℕ} (eqv : Fin m ≃ Fin n × (Fin S.h → Fin (p ^ j)))
    (v : Fin n → MvPowerSeries (Fin S.g) Cp) : Fin m → MvPowerSeries (Fin S.g) Cp :=
  fun q => isogenyComponents Y j (v (eqv q).1) (eqv q).2

theorem directImageSection_componentsInCoordinates (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n) (hr : Y.rho L.n0 ≤ Y.rk (n - j))
    {m k : ℕ} (eqv : Fin m ≃ Fin k × (Fin S.h → Fin (p ^ j))) (v : Fin k → MvPowerSeries (Fin S.g) Cp)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    (∀ q, componentsInCoordinates Y j eqv v q ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j))) ∧
      sectionFromDirectImage Y j (componentsInCoordinates Y j eqv v ∘ eqv.symm) = v := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  refine ⟨fun q => (hC _ (hv _)).1 _, ?_⟩
  funext i
  show isogenyRecombine Y j (fun κ => isogenyComponents Y j (v (eqv (eqv.symm (i, κ))).1) (eqv (eqv.symm (i, κ))).2) = v i
  simp only [Equiv.apply_symm_apply]
  exact ((hC _ (hv i)).2.2).symm

theorem idempotent_rho_mul_idempotent_rho (N : leafBundle S L Y) (n : ℕ) :
    N.B.e (Y.rho L.n0) * N.B.e (Y.rho n) = N.B.e (Y.rho n) := by
  rcases le_total (Y.rho L.n0) (Y.rho n) with h | h
  · exact (N.B.idempotent_compat _ (Y.rho_mem n) _ (Y.rho_mem L.n0) h).2
  · exact (N.B.idempotent_compat _ (Y.rho_mem L.n0) _ (Y.rho_mem n) h).1

variable (N : leafBundle S L Y) {j : ℕ} {H' : Subgroup G}
    {act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp)}
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j)))

theorem componentsInCoordinates_sec (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) :
    componentsInCoordinates Y j eqv v ∈ idempotentBundleSections (P.e (Y.rk (n - j))) (Y.rk (n - j)) := by
  obtain ⟨ht, hpp⟩ := directImageSection_componentsInCoordinates hW j n hjn hr0 eqv v hv.1
  refine (hsec _ (Y.rk_mem _) hr0 _).2 ⟨ht, ?_⟩
  rw [hpp, ← hv.2, Matrix.mulVec_mulVec, idempotent_rho_mul_idempotent_rho N n]

theorem section_eq_sum_directImageSection_pieces (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (n : ℕ) (hjn : L.n0 + j ≤ n) (hr0 : Y.rho L.n0 ≤ Y.rk (n - j))
    (X : Finset Cp) (E : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp))
    (hEmem : ∀ x ∈ X, ∀ i k, E x (Y.rk (n - j)) i k ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j)))
    (hEidem : ∀ x ∈ X, E x (Y.rk (n - j)) * E x (Y.rk (n - j)) = E x (Y.rk (n - j)))
    (hEe : ∀ x ∈ X, P.e (Y.rk (n - j)) * E x (Y.rk (n - j)) = E x (Y.rk (n - j)))
    (hEslow : ∀ x ∈ X, ∀ w, (w ∈ idempotentBundleSections (P.e (Y.rk (n - j))) (Y.rk (n - j)) ∧
      (E x (Y.rk (n - j))).mulVec w = w) → w ∈ slowGrowthSections P x (Y.rk (n - j)))
    (hEsum : ∑ x ∈ X, E x (Y.rk (n - j)) = P.e (Y.rk (n - j)))
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) :
    v = ∑ x ∈ X, sectionFromDirectImage Y j ((E x (Y.rk (n - j))).mulVec (componentsInCoordinates Y j eqv v) ∘ eqv.symm) ∧
    ∀ x ∈ X, sectionFromDirectImage Y j ((E x (Y.rk (n - j))).mulVec (componentsInCoordinates Y j eqv v) ∘ eqv.symm) ∈
        idempotentBundleSections (N.B.e (Y.rk (n - j))) (Y.rk (n - j)) ∧
      sectionGrowthLe N (Y.rk (n - j)) ((p : Cp) ^ j * Y.cs * x) (p * ‖(p : Cp) ^ j * Y.cs‖)
        (sectionFromDirectImage Y j ((E x (Y.rk (n - j))).mulVec (componentsInCoordinates Y j eqv v) ∘ eqv.symm)) := by
  have hps := componentsInCoordinates_sec N P eqv hW hsec n hjn hr0 hv
  have hpp := (directImageSection_componentsInCoordinates hW j n hjn hr0 eqv v hv.1).2
  have hr := Y.rk_mem (n - j)
  constructor
  · have hsum : componentsInCoordinates Y j eqv v =
        ∑ x ∈ X, (E x (Y.rk (n - j))).mulVec (componentsInCoordinates Y j eqv v) := by
      rw [← Matrix.sum_mulVec, hEsum, hps.2]
    have hcomp : (∑ x ∈ X, (E x (Y.rk (n - j))).mulVec (componentsInCoordinates Y j eqv v)) ∘ eqv.symm =
        ∑ x ∈ X, (E x (Y.rk (n - j))).mulVec (componentsInCoordinates Y j eqv v) ∘ eqv.symm := by
      funext q
      simp only [Function.comp_apply, Finset.sum_apply]
    conv_lhs => rw [← hpp, hsum, hcomp]
    exact map_sum (recomposeAddHom Y j N.B.n) _ X
  · intro x hx
    refine phi_slow N P eqv hsec hna hr hr0 (hEslow x hx _ ⟨⟨?_, ?_⟩, ?_⟩)
    · exact mulVec_mem_tateAlgebraEqualRadius (hEmem x hx) hps.1
    · rw [Matrix.mulVec_mulVec, hEe x hx]
    · rw [Matrix.mulVec_mulVec, hEidem x hx]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
