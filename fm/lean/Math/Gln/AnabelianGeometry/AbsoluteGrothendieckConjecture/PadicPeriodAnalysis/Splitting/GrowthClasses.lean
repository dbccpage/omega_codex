import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetsDisjoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetModule

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

def classProjectorsPolynomialLimit : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d →
    ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d) (ι : Type) [Fintype ι] (X : ι → C')
      (E : ι → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')),
      isPieceDecompositionData B ι X E → ∀ x : C', ∀ r ∈ admissibleNormRadii C' p, ∀ ε : ℝ, 0 < ε →
        ∃ P : Polynomial C', ∀ w ∈ idempotentBundleSections (B.e r) r,
          vectorGaussNorm r ((∑ i ∈ Finset.univ.filter (fun i => ‖X i - x‖ ≤ (p : ℝ)), E i r).mulVec w -
            polynomialOperatorApplyVector P B.na w) ≤ ε * vectorGaussNorm r w

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem matrix_sum_mulVec_mvPowerSeries {n : ℕ} {κ : Type*} (s : Finset κ)
    (M : κ → Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (v : Fin n → MvPowerSeries (Fin g) C') :
    (∑ i ∈ s, M i).mulVec v = ∑ i ∈ s, (M i).mulVec v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem matrix_mulVec_sum_mvPowerSeries {n : ℕ} {κ : Type*} (s : Finset κ)
    (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (v : κ → Fin n → MvPowerSeries (Fin g) C') :
    M.mulVec (∑ i ∈ s, v i) = ∑ i ∈ s, M.mulVec (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

theorem norm_sub_le_max_norm_sub₂ (a b c : C') : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have e : a - c = (a - b) + (b - c) := by abel
  rw [e]; exact IsUltrametricDist.norm_add_le_max _ _

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {ι : Type} [Fintype ι] (X : ι → C')
  (E : ι → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))

section pieces

variable {X E} (hD : isPieceDecompositionData B ι X E) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p)
include hD hr

theorem E_sec (i : ι) {v : Fin B.n → MvPowerSeries (Fin g) C'} (hv : v ∈ idempotentBundleSections (B.e r) r) :
    (E i r).mulVec v ∈ idempotentBundleSections (B.e r) r :=
  ⟨fun k => mulVec_mem_tateAlgebraEqualRadius (hD.1 r hr i).1 hv.1 k, by
    rw [Matrix.mulVec_mulVec, (hD.1 r hr i).2.2.1]⟩

theorem idempotent_mulVec_mulVec (i : ι) (v : Fin B.n → MvPowerSeries (Fin g) C') :
    (E i r).mulVec ((E i r).mulVec v) = (E i r).mulVec v := by
  rw [Matrix.mulVec_mulVec, (hD.1 r hr i).2.1]

theorem sum_idempotent_mulVec_eq_self {v : Fin B.n → MvPowerSeries (Fin g) C'} (hv : v ∈ idempotentBundleSections (B.e r) r) :
    ∑ i, (E i r).mulVec v = v := by
  rw [← matrix_sum_mulVec_mvPowerSeries, hD.2.2 r hr]
  exact hv.2

theorem mulVec_connection_comm (j : ι) {v : Fin B.n → MvPowerSeries (Fin g) C'} (hv : v ∈ idempotentBundleSections (B.e r) r) :
    (E j r).mulVec (B.na v) = B.na ((E j r).mulVec v) := by
  classical
  conv_lhs => rw [← sum_idempotent_mulVec_eq_self B hD hr hv, map_sum, matrix_mulVec_sum_mvPowerSeries]
  rw [Finset.sum_eq_single j]
  · exact (hD.1 r hr j).2.2.2.2.2.2 _ (E_sec B hD hr j hv) (idempotent_mulVec_mulVec B hD hr j v)
  · intro i _ hij
    have hfix := (hD.1 r hr i).2.2.2.2.2.2 _ (E_sec B hD hr i hv) (idempotent_mulVec_mulVec B hD hr i v)
    rw [← hfix, Matrix.mulVec_mulVec, (hD.1 r hr j).2.2.2.2.1 i hij, Matrix.zero_mulVec]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem idempotent_mulVec_shiftedConnection (j : ι) (x : C') {v : Fin B.n → MvPowerSeries (Fin g) C'}
    (hv : v ∈ idempotentBundleSections (B.e r) r) :
    (E j r).mulVec (shiftedConnection B x v) = shiftedConnection B x ((E j r).mulVec v) := by
  rw [shiftedConnection, shiftedConnection, Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_connection_comm B hD hr j hv]

theorem E_shift_iter (j : ι) (x : C') {v : Fin B.n → MvPowerSeries (Fin g) C'}
    (hv : v ∈ idempotentBundleSections (B.e r) r) (k : ℕ) :
    (E j r).mulVec ((shiftedConnection B x)^[k] v) = (shiftedConnection B x)^[k] ((E j r).mulVec v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      idempotent_mulVec_shiftedConnection B hD hr j x (shiftedConnection_iter_mem B hr x hv k), ih]

theorem E_growth (hp : 0 < p) (j : ι) (z : C') {t : ℝ} {v : Fin B.n → MvPowerSeries (Fin g) C'}
    (hv : v ∈ sectionsOfGrowthLe B z t r) : (E j r).mulVec v ∈ sectionsOfGrowthLe B z t r := by
  have hr0 := pos_of_mem_admissibleNormRadii hp hr
  obtain ⟨c, hc0, hc⟩ := exists_bound_polyradiusGaussNorm_entry r (E j r)
  refine ⟨E_sec B hD hr j hv.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hv.2 s hs
  refine ⟨c * K, fun k => ?_⟩
  rw [← E_shift_iter B hD hr j z hv.1 k]
  calc vectorGaussNorm r ((E j r).mulVec ((shiftedConnection B z)^[k] v))
      ≤ c * vectorGaussNorm r ((shiftedConnection B z)^[k] v) :=
        vnorm_mulVec_le hr0 (hD.1 r hr j).1 hc0 hc (shiftedConnection_iter_mem B hr z hv.1 k).1
    _ ≤ c * (K * s ^ k) := mul_le_mul_of_nonneg_left (hK k) hc0
    _ = c * K * s ^ k := by ring

theorem mulVec_mem_sectionsOfGrowthLe (i : ι) {v : Fin B.n → MvPowerSeries (Fin g) C'} (hv : v ∈ idempotentBundleSections (B.e r) r) :
    (E i r).mulVec v ∈ sectionsOfGrowthLe B (X i) p r :=
  (hD.1 r hr i).2.2.2.2.2.1 _ (E_sec B hD hr i hv) (idempotent_mulVec_mulVec B hD hr i v)

theorem E_kill (hp : 0 < p) (hd : derivationBoundAtRadius d r) (j : ι) (z : C')
    {v : Fin B.n → MvPowerSeries (Fin g) C'} (hv : v ∈ sectionsOfGrowthLe B z p r) (hjz : (p : ℝ) < ‖X j - z‖) :
    (E j r).mulVec v = 0 :=
  growth_disjoint B (pos_of_mem_admissibleNormRadii hp hr) hr hd (X j) z (Nat.cast_nonneg p) hjz
    (mulVec_mem_sectionsOfGrowthLe B hD hr j hv.1) (E_growth B hD hr hp j z hv)

end pieces

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
