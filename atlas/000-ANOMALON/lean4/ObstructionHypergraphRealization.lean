import Mathlib

namespace ObstructionHypergraph

noncomputable section

variable {V : Type*} [Fintype V]

def Compatible (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ¬e ⊆ S

def MaximalCompatible (H : Finset (Finset V)) (M : Finset V) : Prop :=
  Compatible H M ∧ ∀ T : Finset V, Compatible H T → M ⊆ T → T = M

def IsClutter (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ⊆ f → e = f

def MinimalIncompatible (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ¬Compatible H S ∧ ∀ T : Finset V, T ⊂ S → Compatible H T

-- The existential is nonemptiness of the intersection indexed by `S`.
def Realizes (H : Finset (Finset V)) {Y : Type*} (A : V → Set Y) : Prop :=
  ∀ S : Finset V, (∃ y, ∀ v ∈ S, y ∈ A v) ↔ Compatible H S

def WeightedRealizes (H : Finset (Finset V)) {Y : Type*}
    (weight : Y → ℕ) (A : V → Set Y) : Prop :=
  ∀ S : Finset V,
    (∃ y, 0 < weight y ∧ ∀ v ∈ S, y ∈ A v) ↔ Compatible H S

noncomputable instance maximalCompatibleFintype (H : Finset (Finset V)) :
    Fintype {M : Finset V // MaximalCompatible H M} := by
  classical
  infer_instance

lemma exists_maximal_compatible (H : Finset (Finset V)) {S : Finset V}
    (hS : Compatible H S) :
    ∃ M : Finset V, MaximalCompatible H M ∧ S ⊆ M := by
  classical
  let C : Finset (Finset V) :=
    Finset.univ.filter (fun T => Compatible H T ∧ S ⊆ T)
  have hSC : S ∈ C := by
    simp [C, hS]
  obtain ⟨M, hMC, hMmax⟩ :=
    Finset.exists_max_image C (fun T : Finset V => T.card) ⟨S, hSC⟩
  have hM : Compatible H M ∧ S ⊆ M := by
    simpa [C] using hMC
  refine ⟨M, ⟨hM.1, ?_⟩, hM.2⟩
  intro T hT hMT
  have hST : S ⊆ T := hM.2.trans hMT
  have hTC : T ∈ C := by
    simp [C, hT, hST]
  exact (Finset.eq_of_subset_of_card_le hMT (hMmax T hTC)).symm

def canonicalAcceptable (H : Finset (Finset V)) (v : V) :
    Set {M : Finset V // MaximalCompatible H M} :=
  {M | v ∈ M.1}

theorem canonical_realizes (H : Finset (Finset V)) :
    Realizes H (canonicalAcceptable H) := by
  classical
  intro S
  constructor
  · rintro ⟨M, hM⟩
    intro e heH heS
    apply M.2.1 e heH
    intro v hv
    have hvS : v ∈ S := heS hv
    simpa [canonicalAcceptable] using hM v hvS
  · intro hS
    obtain ⟨M, hM, hSM⟩ := exists_maximal_compatible H hS
    refine ⟨⟨M, hM⟩, ?_⟩
    intro v hv
    change v ∈ M
    exact hSM hv

def setToFinset (S : Set V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∈ S)

@[simp] lemma mem_setToFinset (S : Set V) (v : V) :
    v ∈ setToFinset S ↔ v ∈ S := by
  classical
  simp [setToFinset]

theorem canonical_realizes_set (H : Finset (Finset V)) (S : Set V) :
    (⋂ v ∈ S, canonicalAcceptable H v).Nonempty ↔
      ∀ e ∈ H, ¬((e : Set V) ⊆ S) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    simp only [Set.mem_iInter] at hM
    intro e heH heS
    apply M.2.1 e heH
    intro v hv
    have hvS : v ∈ S := heS (by simpa using hv)
    simpa [canonicalAcceptable] using hM v hvS
  · intro hS
    have hfin : Compatible H (setToFinset S) := by
      intro e heH heS
      apply hS e heH
      intro v hv
      apply (mem_setToFinset S v).mp
      apply heS
      simpa using hv
    obtain ⟨M, hM, hSM⟩ := exists_maximal_compatible H hfin
    refine ⟨⟨M, hM⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro v hv
    change v ∈ M
    exact hSM ((mem_setToFinset S v).2 hv)

theorem minimalIncompatible_iff_mem (H : Finset (Finset V))
    (hH : IsClutter H) (S : Finset V) :
    MinimalIncompatible H S ↔ S ∈ H := by
  classical
  constructor
  · rintro ⟨hSbad, hSmin⟩
    have hex : ∃ e ∈ H, e ⊆ S := by
      by_contra h
      apply hSbad
      intro e heH heS
      exact h ⟨e, heH, heS⟩
    obtain ⟨e, heH, heS⟩ := hex
    by_cases heq : e = S
    · simpa [heq] using heH
    · have hess : e ⊂ S :=
        (Finset.ssubset_iff_subset_ne).2 ⟨heS, heq⟩
      have hcomp : Compatible H e := hSmin e hess
      exact (hcomp e heH (fun _ hx => hx)).elim
  · intro hSH
    constructor
    · intro hcomp
      exact hcomp S hSH (fun _ hx => hx)
    · intro T hTS
      intro e heH heT
      have heS : e ⊆ S := heT.trans hTS.subset
      have heq : e = S := hH e heH S hSH heS
      have hST : S ⊆ T := by
        rw [← heq]
        exact heT
      have hEq : T = S := Finset.Subset.antisymm hTS.subset hST
      exact hTS.ne hEq

def support {Y : Type*} (A : V → Set Y) (y : Y) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => y ∈ A v)

@[simp] lemma mem_support {Y : Type*} (A : V → Set Y) (y : Y) (v : V) :
    v ∈ support A y ↔ y ∈ A v := by
  classical
  simp [support]

lemma support_compatible (H : Finset (Finset V)) {Y : Type*} {A : V → Set Y}
    (hA : Realizes H A) (y : Y) :
    Compatible H (support A y) := by
  apply (hA (support A y)).mp
  refine ⟨y, ?_⟩
  intro v hv
  exact (mem_support A y v).mp hv

theorem card_maximalCompatible_le (H : Finset (Finset V))
    {Y : Type*} [Fintype Y] {A : V → Set Y} (hA : Realizes H A) :
    Fintype.card {M : Finset V // MaximalCompatible H M} ≤ Fintype.card Y := by
  classical
  let f : {M : Finset V // MaximalCompatible H M} → Y := fun M =>
    Classical.choose ((hA M.1).mpr M.2.1)
  have hf : ∀ M, ∀ v ∈ M.1, f M ∈ A v := by
    intro M v hv
    exact Classical.choose_spec ((hA M.1).mpr M.2.1) v hv
  have hsupport : ∀ M, support A (f M) = M.1 := by
    intro M
    apply M.2.2 (support A (f M)) (support_compatible H hA (f M))
    intro v hv
    exact (mem_support A (f M) v).2 (hf M v hv)
  have finj : Function.Injective f := by
    intro M N hMN
    apply Subtype.ext
    calc
      M.1 = support A (f M) := (hsupport M).symm
      _ = support A (f N) := by rw [hMN]
      _ = N.1 := hsupport N
  exact Fintype.card_le_of_injective f finj

-- The canonical realizing type has exactly the cardinality in this lower bound.
theorem minimum_assignment_space_cardinality (H : Finset (Finset V)) :
    Realizes H (canonicalAcceptable H) ∧
      ∀ {Y : Type*} [Fintype Y] (A : V → Set Y),
        Realizes H A →
          Fintype.card {M : Finset V // MaximalCompatible H M} ≤ Fintype.card Y := by
  refine ⟨canonical_realizes H, ?_⟩
  intro Y instY A hA
  exact card_maximalCompatible_le H hA

lemma compatible_empty_clutter (S : Finset V) :
    Compatible (∅ : Finset (Finset V)) S := by
  simp [Compatible]

lemma maximalCompatible_empty_clutter (M : Finset V) :
    MaximalCompatible (∅ : Finset (Finset V)) M ↔ M = Finset.univ := by
  constructor
  · intro hM
    have h := hM.2 Finset.univ (by simp [Compatible]) (Finset.subset_univ M)
    exact h.symm
  · intro hM
    subst M
    refine ⟨by simp [Compatible], ?_⟩
    intro T hT hsub
    exact Finset.Subset.antisymm (Finset.subset_univ T) hsub

lemma compatible_empty (H : Finset (Finset V)) :
    Compatible H (∅ : Finset V) ↔ ∅ ∉ H := by
  constructor
  · intro h hEmpty
    exact h ∅ hEmpty (Finset.empty_subset _)
  · intro h e he heS
    have heq : e = ∅ := Finset.subset_empty.mp heS
    apply h
    simpa [heq] using he

lemma not_compatible_of_empty_mem {H : Finset (Finset V)} {S : Finset V}
    (h : (∅ : Finset V) ∈ H) : ¬Compatible H S := by
  intro hcomp
  exact hcomp ∅ h (Finset.empty_subset _)

lemma compatible_of_isEmpty [IsEmpty V] (H : Finset (Finset V)) (S : Finset V) :
    Compatible H S ↔ ∅ ∉ H := by
  have hS : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact isEmptyElim v
  rw [hS]
  exact compatible_empty H

lemma canonicalAcceptable_eq_empty_of_singleton (H : Finset (Finset V)) {v : V}
    (hv : ({v} : Finset V) ∈ H) :
    canonicalAcceptable H v = ∅ := by
  ext M
  change (v ∈ M.1) ↔ False
  constructor
  · intro hvM
    apply M.2.1 ({v} : Finset V) hv
    intro x hx
    have hxv : x = v := by simpa using hx
    simpa [hxv] using hvM
  · intro h
    exact h.elim

lemma isClutter_singleton (E : Finset V) :
    IsClutter ({E} : Finset (Finset V)) := by
  classical
  intro e he f hf hef
  have he' : e = E := by simpa using he
  have hf' : f = E := by simpa using hf
  rw [he', hf']

theorem minimalIncompatible_singleton (E S : Finset V) :
    MinimalIncompatible ({E} : Finset (Finset V)) S ↔ S = E := by
  simpa using
    (minimalIncompatible_iff_mem ({E} : Finset (Finset V))
      (isClutter_singleton E) S)

theorem arbitrary_minimal_obstruction_arity (n : ℕ) :
    MinimalIncompatible ({Finset.univ} : Finset (Finset (Fin n))) Finset.univ ∧
      (∀ T : Finset (Fin n), T ⊂ Finset.univ →
        Compatible ({Finset.univ} : Finset (Finset (Fin n))) T) ∧
      (Finset.univ : Finset (Fin n)).card = n := by
  refine ⟨?_, ?_, by simp⟩
  · exact (minimalIncompatible_singleton (Finset.univ : Finset (Fin n))
      Finset.univ).2 rfl
  · intro T hT
    intro e he heT
    have heq : e = Finset.univ := by simpa using he
    subst e
    have hEq : T = Finset.univ := Finset.Subset.antisymm hT.subset heT
    exact hT.ne hEq

theorem weightedRealizes_iff (H : Finset (Finset V)) {Y : Type*}
    (weight : Y → ℕ) (A : V → Set Y) (hw : ∀ y, 0 < weight y) :
    WeightedRealizes H weight A ↔ Realizes H A := by
  constructor
  · intro hW S
    constructor
    · rintro ⟨y, hy⟩
      exact (hW S).mp ⟨y, hw y, hy⟩
    · intro hS
      obtain ⟨y, hyw, hy⟩ := (hW S).mpr hS
      exact ⟨y, hy⟩
  · intro hR S
    constructor
    · rintro ⟨y, hyw, hy⟩
      exact (hR S).mp ⟨y, hy⟩
    · intro hS
      obtain ⟨y, hy⟩ := (hR S).mpr hS
      exact ⟨y, hw y, hy⟩

theorem canonical_weightedRealizes (H : Finset (Finset V))
    (weight : {M : Finset V // MaximalCompatible H M} → ℕ)
    (hw : ∀ M, 0 < weight M) :
    WeightedRealizes H weight (canonicalAcceptable H) :=
  (weightedRealizes_iff H weight (canonicalAcceptable H) hw).2
    (canonical_realizes H)

end

end ObstructionHypergraph

#print axioms ObstructionHypergraph.canonical_realizes
#print axioms ObstructionHypergraph.canonical_realizes_set
#print axioms ObstructionHypergraph.minimalIncompatible_iff_mem
#print axioms ObstructionHypergraph.minimum_assignment_space_cardinality
#print axioms ObstructionHypergraph.arbitrary_minimal_obstruction_arity
#print axioms ObstructionHypergraph.canonical_weightedRealizes