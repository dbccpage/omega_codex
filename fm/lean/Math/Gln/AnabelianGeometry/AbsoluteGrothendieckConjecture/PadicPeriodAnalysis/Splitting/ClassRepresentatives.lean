import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthClasses

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

section classes

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C']
  {ι : Type} [Fintype ι] (X : ι → C') (t : ℝ)

def normCloseClassRepresentative (i : ι) : ι := by
  classical
  exact if h : (Finset.univ.filter fun j => ‖X j - X i‖ ≤ t).Nonempty then
    Classical.choose (Finset.exists_min_image _ (fun j => (Fintype.equivFin ι j : ℕ)) h) else i

variable {X t} (ht : 0 ≤ t)
include ht

theorem normCloseClassRepresentative_spec (i : ι) : ‖X (normCloseClassRepresentative X t i) - X i‖ ≤ t ∧
    ∀ j, ‖X j - X i‖ ≤ t → (Fintype.equivFin ι (normCloseClassRepresentative X t i) : ℕ) ≤ Fintype.equivFin ι j := by
  classical
  have hne : (Finset.univ.filter fun j => ‖X j - X i‖ ≤ t).Nonempty :=
    ⟨i, by simp [ht]⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image _
    (fun j => (Fintype.equivFin ι j : ℕ)) hne)
  have hrep : normCloseClassRepresentative X t i = Classical.choose (Finset.exists_min_image _
      (fun j => (Fintype.equivFin ι j : ℕ)) hne) := by
    unfold normCloseClassRepresentative
    rw [dif_pos hne]
  rw [hrep]
  refine ⟨(Finset.mem_filter.1 hspec.1).2, fun j hj => hspec.2 j (by simp [hj])⟩

theorem normCloseClassRepresentative_eq {i j : ι} (hij : ‖X i - X j‖ ≤ t) : normCloseClassRepresentative X t i = normCloseClassRepresentative X t j := by
  have hcl : ∀ k, ‖X k - X i‖ ≤ t ↔ ‖X k - X j‖ ≤ t := fun k =>
    ⟨fun h => (norm_sub_le_max_norm_sub₂ (C' := C') _ (X i) _).trans (max_le h hij), fun h =>
      (norm_sub_le_max_norm_sub₂ (C' := C') _ (X j) _).trans (max_le h (by rw [norm_sub_rev]; exact hij))⟩
  have si := normCloseClassRepresentative_spec (X := X) ht i
  have sj := normCloseClassRepresentative_spec (X := X) ht j
  have h1 := si.2 _ ((hcl _).2 sj.1)
  have h2 := sj.2 _ ((hcl _).1 si.1)
  exact (Fintype.equivFin ι).injective (Fin.ext (le_antisymm h1 h2))

theorem norm_sub_classRepresentative_le (i : ι) : ‖X i - X (normCloseClassRepresentative X t i)‖ ≤ t := by
  rw [norm_sub_rev]; exact (normCloseClassRepresentative_spec (X := X) ht i).1

theorem classRepresentative_eq_of_norm_sub_le {i j : ι} (h : ‖X (normCloseClassRepresentative X t i) - X (normCloseClassRepresentative X t j)‖ ≤ t) :
    X (normCloseClassRepresentative X t i) = X (normCloseClassRepresentative X t j) := by
  refine congrArg X (normCloseClassRepresentative_eq ht ?_)
  refine (norm_sub_le_max_norm_sub₂ (C' := C') _ (X (normCloseClassRepresentative X t i)) _).trans (max_le (norm_sub_classRepresentative_le (X := X) ht i) ?_)
  refine (norm_sub_le_max_norm_sub₂ (C' := C') _ (X (normCloseClassRepresentative X t j)) _).trans (max_le h ?_)
  rw [norm_sub_rev]; exact norm_sub_classRepresentative_le (X := X) ht j

theorem mem_cls_iff (i j : ι) :
    ‖X i - X (normCloseClassRepresentative X t j)‖ ≤ t ↔ X (normCloseClassRepresentative X t i) = X (normCloseClassRepresentative X t j) := by
  constructor
  · intro h
    refine congrArg X (normCloseClassRepresentative_eq ht ?_)
    refine (norm_sub_le_max_norm_sub₂ (C' := C') _ (X (normCloseClassRepresentative X t j)) _).trans (max_le h ?_)
    exact (normCloseClassRepresentative_spec (X := X) ht j).1
  · intro h; rw [← h]; exact norm_sub_classRepresentative_le (X := X) ht i

end classes

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d)

theorem zero_mem_sectionsOfGrowthLe (x : C') (t r : ℝ) : (0 : Fin B.n → MvPowerSeries (Fin g) C') ∈ sectionsOfGrowthLe B x t r := by
  refine ⟨sec_zero_mem _ r, fun s _ => ⟨0, fun k => ?_⟩⟩
  have h0 : shiftedConnection B x 0 = 0 := by simp [shiftedConnection]
  rw [Function.iterate_fixed h0, vnorm_zero, zero_mul]

theorem growth_sum (hp : 0 < p) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) (x : C') {t : ℝ}
    (ht : 0 ≤ t) {κ : Type*} (s : Finset κ) (v : κ → Fin B.n → MvPowerSeries (Fin g) C')
    (hv : ∀ i ∈ s, v i ∈ sectionsOfGrowthLe B x t r) : (∑ i ∈ s, v i) ∈ sectionsOfGrowthLe B x t r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_sectionsOfGrowthLe B x t r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_sectionsOfGrowthLe B (pos_of_mem_admissibleNormRadii hp hr) hr x ht (hv a (Finset.mem_insert_self a s))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
