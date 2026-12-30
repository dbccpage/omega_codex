import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.ActionDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) (j : ℕ)

theorem pairVectorNorm_nonneg (r : ℝ) (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    0 ≤ pairVectorNorm N j r w :=
  Real.iSup_nonneg fun _ => polyradiusGaussNorm_const_nonneg _ _

theorem polyradiusGaussNorm_le_pairVectorNorm (r : ℝ) (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (x : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    polyradiusGaussNorm (fun _ : Fin S.g => r) (w x) ≤ pairVectorNorm N j r w :=
  le_ciSup (f := fun x => polyradiusGaussNorm (fun _ : Fin S.g => r) (w x)) (Set.finite_range _).bddAbove x

theorem pairVectorNorm_le_of_forall_le {r b : ℝ} {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hb : 0 ≤ b) (h : ∀ x, polyradiusGaussNorm (fun _ : Fin S.g => r) (w x) ≤ b) : pairVectorNorm N j r w ≤ b :=
  Real.iSup_le h hb

theorem pairVectorNorm_zero (r : ℝ) :
    pairVectorNorm N j r (0 : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) = 0 :=
  le_antisymm (pairVectorNorm_le_of_forall_le N j le_rfl fun x => by
    rw [Pi.zero_apply, polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero])
    (pairVectorNorm_nonneg N j r _)

theorem pairVectorNorm_add_le_max {r : ℝ} (hr : 0 < r)
    {v w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ x, v x ∈ tateAlgebraEqualRadius Cp S.g r) (hw : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r) :
    pairVectorNorm N j r (v + w) ≤ max (pairVectorNorm N j r v) (pairVectorNorm N j r w) :=
  pairVectorNorm_le_of_forall_le N j (le_max_of_le_left (pairVectorNorm_nonneg N j r v)) fun x =>
    (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max (fun _ => hr) (hv x) (hw x)).trans
      (max_le_max (polyradiusGaussNorm_le_pairVectorNorm N j r v x) (polyradiusGaussNorm_le_pairVectorNorm N j r w x))

theorem pairVectorNorm_sum_le {r : ℝ} (hr : 0 < r) {κ : Type*} (s : Finset κ)
    (f : κ → Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hf : ∀ k ∈ s, ∀ x, f k x ∈ tateAlgebraEqualRadius Cp S.g r) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k ∈ s, pairVectorNorm N j r (f k) ≤ b) : pairVectorNorm N j r (∑ k ∈ s, f k) ≤ b :=
  pairVectorNorm_le_of_forall_le N j hb fun x => by
    rw [Finset.sum_apply]
    exact polyradiusGaussNorm_const_sum_le hr s (fun k => f k x) (fun k hk => hf k hk x) hb
      fun k hk => (polyradiusGaussNorm_le_pairVectorNorm N j r (f k) x).trans (h k hk)

theorem pairVectorNorm_smul_le {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) {w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hw : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r) :
    pairVectorNorm N j r (f • w) ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f * pairVectorNorm N j r w :=
  pairVectorNorm_le_of_forall_le N j (mul_nonneg (polyradiusGaussNorm_const_nonneg _ _) (pairVectorNorm_nonneg N j r w)) fun x => by
    rw [Pi.smul_apply, smul_eq_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (fun _ => hr) hf (hw x)]
    exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_pairVectorNorm N j r w x) (polyradiusGaussNorm_const_nonneg _ _)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
