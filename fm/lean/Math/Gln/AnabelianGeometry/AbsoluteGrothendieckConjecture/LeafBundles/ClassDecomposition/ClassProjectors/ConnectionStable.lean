import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.RadiusCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageBound.PiecesConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImageBound.ProjectorsFixed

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

theorem levelClassProjector_connection_stable (hW : W4Norm S)
    (hsec : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm)))
    (hna : ∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm)))
    {XP : Finset Cp} {EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)}
    (hB : splittingConclusions P XP EP) {μ : ℝ} (hL : classSumsLinear N P eqv XP EP μ) (c : Cp)
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hidem : levelClassProjector N j eqv XP EP μ c r * levelClassProjector N j eqv XP EP μ c r = levelClassProjector N j eqv XP EP μ c r) :
    ∀ w ∈ subbundleSections N (levelClassProjector N j eqv XP EP μ c r) r,
      N.B.na w ∈ subbundleSections N (levelClassProjector N j eqv XP EP μ c r) r := by
  classical
  intro w hw
  have hs := leastLevelForRadius_spec Y j hr.2.1
  set n := leastLevelForRadius Y j r with hn
  set F := levelClassProjector N j eqv XP EP μ c r with hF
  have hr0 : 0 < r := (radii_pos' hr).1
  have hcol : ∀ l, (fun i => N.B.e (Y.rho n) i l) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
    fun l => col_mem_idempotentBundleSections N n l
  have hK1 : ∀ l, F.mulVec (fun i => N.B.e (Y.rho n) i l) =
      classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (fun i => N.B.e (Y.rho n) i l) := fun l =>
    classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr n hs.1 hs.2.1 hs.2.2.2 (hcol l) c
  have hK2 : ∀ l, F.mulVec (N.B.na (fun i => N.B.e (Y.rho n) i l)) =
      classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (N.B.na (fun i => N.B.e (Y.rho n) i l)) := fun l =>
    classProjector_mulVec_eq_classSum N P eqv hW hsec hB hL hr n hs.1 hs.2.1 hs.2.2.2
      (N.B.connectionMem _ (Y.rho_mem n) _ (hcol l)) c
  have hmna : ∀ l, N.B.na (classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (fun i => N.B.e (Y.rho n) i l)) =
      classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (N.B.na (fun i => N.B.e (Y.rho n) i l)) := by
    intro l
    unfold classSumVector
    rw [map_sum]
    exact Finset.sum_congr rfl fun x hx =>
      (projectedPiece_connection N P eqv hW hsec hna n hs.1 hs.2.1 hB (hcol l) x (Finset.mem_filter.1 hx).1).symm
  have hFfix : ∀ v, F.mulVec (F.mulVec v) = F.mulVec v := fun v => by rw [Matrix.mulVec_mulVec, hidem]
  have hmsec : ∀ l, classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (fun i => N.B.e (Y.rho n) i l) ∈
      idempotentBundleSections (N.B.e r) r := by
    intro l
    rw [← hK1 l]
    have heF := (idempotent_mul_classProjector N P eqv hW hsec hna hB μ c hr).1
    refine ⟨fun i => ?_, ?_⟩
    · exact mulVec_mem_tateAlgebraEqualRadius (levelClassProjector_tate N P eqv hW hsec hna hB μ c hr)
        (fun k => mem_tateAlgebraEqualRadius_of_radius_le hr0 hs.2.2.2 ((hcol l).1 k)) i
    · rw [Matrix.mulVec_mulVec, heF]
  have hwexp : w = ∑ l, w l • classSumVector N j eqv XP EP μ (Y.rk (n - j)) c (fun i => N.B.e (Y.rho n) i l) := by
    conv_lhs => rw [← hw.2, ← hw.1.2]
    rw [Matrix.mulVec_mulVec, hF]
    unfold levelClassProjector
    rw [mul_assoc, N.B.e_idem r hr, ← Matrix.mulVec_mulVec, hw.1.2]
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, classSumMatrix]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hnaw : N.B.na w = ∑ l, (Y.ds (w l) • classSumVector N j eqv XP EP μ (Y.rk (n - j)) c
      (fun i => N.B.e (Y.rho n) i l) + w l • classSumVector N j eqv XP EP μ (Y.rk (n - j)) c
      (N.B.na (fun i => N.B.e (Y.rho n) i l))) := by
    conv_lhs => rw [hwexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [N.B.nabla_leibniz r hr (w l) (hw.1.1 l) _ (hmsec l), hmna l]
  refine ⟨N.B.connectionMem r hr w hw.1, ?_⟩
  rw [hnaw, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hK1 l, ← hK2 l, hFfix, hFfix]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
