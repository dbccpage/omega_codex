import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Regrouping
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.RegroupingByClasses

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem finset_sum_mulVec_mvPowerSeries {n g : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) Cp)) (v : Fin n → MvPowerSeries (Fin g) Cp) :
    (∑ i ∈ s, A i).mulVec v = ∑ i ∈ s, (A i).mulVec v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Matrix.add_mulVec, ih]

theorem refine_abstract (N : leafBundle S L Y) (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    {r R : ℝ} (hrad : r ∈ admissibleNormRadii Cp p) (hRad : R ∈ admissibleNormRadii Cp p) (hrR : r ≤ R)
    {μ μ' : ℝ} (hμ' : 0 ≤ μ') (hle : μ' ≤ μ)
    (XP XP' : Finset Cp) (lam lam' : Cp → Cp)
    (hsep : ∀ x ∈ XP, ∀ y ∈ XP, x ≠ y → μ < ‖lam x - lam y‖)
    (hsep' : ∀ x ∈ XP', ∀ y ∈ XP', x ≠ y → μ' < ‖lam' x - lam' y‖)
    (pc pc' : Cp → (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hpc : ∀ v ∈ idempotentBundleSections (N.B.e R) R, v = ∑ x ∈ XP, pc x v ∧
      ∀ x ∈ XP, pc x v ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sectionsOfGrowthLe N.B (lam x) μ r)
    (hpc' : ∀ v ∈ idempotentBundleSections (N.B.e R) R, v = ∑ x ∈ XP', pc' x v ∧
      ∀ x ∈ XP', pc' x v ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Split.sectionsOfGrowthLe N.B (lam' x) μ' r)
    (X' : Finset Cp)
    (hcov : ∀ x' ∈ XP', ∃ c' ∈ X', congrModDisc S μ' (lam' x') c' ∧
      ∀ y ∈ X', congrModDisc S μ' (lam' x') y → y = c')
    (F : Cp → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (F' : Cp → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hK : ∀ c, ∀ v ∈ idempotentBundleSections (N.B.e R) R,
      (F c).mulVec v = ∑ x ∈ XP.filter (fun x => congrModDisc S μ (lam x) c), pc x v)
    (hK' : ∀ c, ∀ v ∈ idempotentBundleSections (N.B.e R) R,
      (F' c).mulVec v = ∑ x ∈ XP'.filter (fun x => congrModDisc S μ' (lam' x) c), pc' x v)
    (hFe : ∀ c, F c * N.B.e r = F c) (hF'e : ∀ c, F' c * N.B.e r = F' c) (c : Cp) :
    F c = ∑ c' ∈ X'.filter (fun c' => congrModDisc S μ c' c), F' c' := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hr0 : 0 < r := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pos_of_mem_admissibleNormRadii hp hrad
  have heR : N.B.e R * N.B.e r = N.B.e r := (N.B.idempotent_compat R hRad r hrad hrR).1
  set Gm := ∑ c' ∈ X'.filter (fun c' => congrModDisc S μ c' c), F' c' with hGm
  have hGe : Gm * N.B.e r = Gm := by
    rw [hGm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c' _ => hF'e c'
  have hcolv : ∀ v ∈ idempotentBundleSections (N.B.e R) R, (F c).mulVec v = Gm.mulVec v := by
    intro v hv
    obtain ⟨hsum, hgr⟩ := hpc v hv
    obtain ⟨hsum', hgr'⟩ := hpc' v hv
    obtain ⟨ha, hb⟩ := AbsoluteGrothendieck.LeafBundles.ClassDecomposition.eq_sum_filter_norm_sub_le_and_eq_zero N.B hr0 hrad hp hμ' hle XP XP' lam lam' hsep hsep'
      (fun x => pc x v) (fun x => pc' x v) hgr hgr' (hsum.symm.trans hsum')
    rw [hK c v hv, hGm, finset_sum_mulVec_mvPowerSeries]
    rw [Finset.sum_congr rfl fun c' _ => hK' c' v hv]
    exact regroup_cls h0 hsub hle XP XP' lam lam' hsep (fun x => pc x v) (fun x => pc' x v)
      ha hb X' hcov c
  have hcols : F c * N.B.e R = Gm * N.B.e R := by
    refine Matrix.ext fun i k => ?_
    have hk := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.matrixColumn_mem (N.B.e_mem R hRad) (N.B.e_idem R hRad) k
    have h := congrFun (hcolv _ hk) i
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, AbsoluteGrothendieck.PadicPeriodAnalysis.Split.matrixColumn] using h
  calc F c = F c * N.B.e r := (hFe c).symm
    _ = F c * N.B.e R * N.B.e r := by rw [Matrix.mul_assoc, heR]
    _ = Gm * N.B.e R * N.B.e r := by rw [hcols]
    _ = Gm := by rw [Matrix.mul_assoc, heR, hGe]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
