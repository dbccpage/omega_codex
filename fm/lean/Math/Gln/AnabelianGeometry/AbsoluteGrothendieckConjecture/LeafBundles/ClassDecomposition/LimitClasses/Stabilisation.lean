import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Basic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def refiningClasses (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j : ℕ) (x : Cp) : Finset Cp :=
  (X (j + 1)).filter (fun x' => congrModDisc S (μ j) x' x)

def refiningClass (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j : ℕ) (x : Cp) : Cp :=
  if h : (refiningClasses S μ X j x).Nonempty then h.choose else 0

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
  {N : leafBundle S L Y} {μ : ℕ → ℝ} {X : ℕ → Finset Cp}
  {F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}

theorem refiningClasses_nonempty (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    {j : ℕ} {x : Cp} (hx : x ∈ X j) : (refiningClasses S μ X j x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h0r := Y.rho_mem 0
  have h := hRef j _ h0r x hx
  rw [hne, Finset.sum_empty] at h
  exact ((hLvl j).2.1 _ h0r x hx).2.2.2.2.2.1 h

theorem refiningClass_mem (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    {j : ℕ} {x : Cp} (hx : x ∈ X j) : refiningClass S μ X j x ∈ refiningClasses S μ X j x := by
  have hne := refiningClasses_nonempty hLvl hRef hx
  unfold refiningClass
  rw [dif_pos hne]
  exact hne.choose_spec

theorem refiningClass_mem' (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    {j : ℕ} {x : Cp} (hx : x ∈ X j) :
    refiningClass S μ X j x ∈ X (j + 1) ∧ congrModDisc S (μ j) (refiningClass S μ X j x) x :=
  Finset.mem_filter.1 (refiningClass_mem hLvl hRef hx)

theorem refiningClass_injOn (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    (j : ℕ) : Set.InjOn (refiningClass S μ X j) (X j : Set Cp) := by
  intro x₁ h₁ x₂ h₂ he
  simp only [Finset.mem_coe] at h₁ h₂
  have n₁ := (refiningClass_mem' hLvl hRef h₁).2
  have n₂ := (refiningClass_mem' hLvl hRef h₂).2
  rw [he] at n₁
  exact lvl_near_unique h0 hsub (hLvl j) h₁ h₂ n₁ n₂

theorem card_classes_le_card_succ (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    (j : ℕ) : (X j).card ≤ (X (j + 1)).card := by
  rw [← Finset.card_image_of_injOn (refiningClass_injOn h0 hsub hLvl hRef j)]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact (refiningClass_mem' hLvl hRef hx).1

theorem exists_card_classes_eventually_const (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r) :
    ∃ j0, ∀ j, j0 ≤ j → (X j).card = (X j0).card := by
  have hmono : Monotone (fun j => (X j).card) :=
    monotone_nat_of_le_succ (fun j => card_classes_le_card_succ h0 hsub hLvl hRef j)
  have hbd : ∀ j, (X j).card ≤ N.B.m := fun j => lvl_card (hLvl j)
  have hmax : ∃ j0, ∀ j, (X j).card ≤ (X j0).card := by
    by_contra hc
    push_neg at hc
    have key : ∀ k, ∃ j, k ≤ (X j).card := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨j', hj'⟩ := hc j
        exact ⟨j', by omega⟩
    obtain ⟨j, hj⟩ := key (N.B.m + 1)
    have := hbd j
    omega
  obtain ⟨j0, hj0⟩ := hmax
  exact ⟨j0, fun j hj => le_antisymm (hj0 j) (hmono hj)⟩

theorem refiningClass_surj (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    {j : ℕ} (hc : (X j).card = (X (j + 1)).card) :
    ∀ x' ∈ X (j + 1), ∃ x ∈ X j, refiningClass S μ X j x = x' := by
  have hinj := refiningClass_injOn h0 hsub hLvl hRef j
  have himg : (X j).image (refiningClass S μ X j) = X (j + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (refiningClass_mem' hLvl hRef hx).1
    · rw [Finset.card_image_of_injOn hinj]
      omega
  intro x' hx'
  rw [← himg] at hx'
  obtain ⟨x, hx, he⟩ := Finset.mem_image.1 hx'
  exact ⟨x, hx, he⟩

theorem refiningClasses_single (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    {j : ℕ} (hc : (X j).card = (X (j + 1)).card) {x : Cp} (hx : x ∈ X j) :
    refiningClasses S μ X j x = {refiningClass S μ X j x} := by
  ext x'
  rw [Finset.mem_singleton]
  constructor
  · intro h
    have h' := Finset.mem_filter.1 h
    obtain ⟨x'', hx'', rfl⟩ := refiningClass_surj h0 hsub hLvl hRef hc x' h'.1
    have he := lvl_near_unique h0 hsub (hLvl j) hx'' hx
      (refiningClass_mem' hLvl hRef hx'').2 h'.2
    rw [he]
  · rintro rfl
    exact refiningClass_mem hLvl hRef hx

theorem idempotent_eq_refiningClass (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
    (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
    (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
    {j : ℕ} (hc : (X j).card = (X (j + 1)).card) {x : Cp} (hx : x ∈ X j)
    {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) : F j x r = F (j + 1) (refiningClass S μ X j x) r := by
  rw [hRef j r hr x hx, refiningClasses_single h0 hsub hLvl hRef hc hx, Finset.sum_singleton]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
