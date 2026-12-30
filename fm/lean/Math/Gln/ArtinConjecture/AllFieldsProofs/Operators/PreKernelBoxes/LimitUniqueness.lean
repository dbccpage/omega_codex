import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter IsLocalRing
namespace ArtinAllFieldsProofs.TestSetAtoms
open ArtinAllFields.EF.Op

theorem formalSum_unique {Λ M ι : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [AddCommGroup M] [Module Λ M]
    {x : ι → M} {y y' : M} (h : FSum Λ x y) (h' : FSum Λ x y') : y = y' := by
  obtain ⟨B, hB, hy⟩ := h
  obtain ⟨B', hB', hy'⟩ := h'
  have hC : (B ⊔ B').FG := hB.sup hB'
  have mem : ∀ n : ℕ, y - y' ∈ maximalIdeal Λ ^ n • (B ⊔ B') := fun n => by
    obtain ⟨s, hs, hs'⟩ := ((hy n).and (hy' n)).exists
    have e : y - y' = (y - ∑ i ∈ s, x i) - (y' - ∑ i ∈ s, x i) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mono le_rfl le_sup_left hs) (Submodule.smul_mono le_rfl le_sup_right hs')
  have hx : y - y' ∈ B ⊔ B' := by simpa using mem 0
  have : Module.Finite Λ (B ⊔ B' : Submodule Λ M) := Module.Finite.iff_fg.2 hC
  have key : (⟨y - y', hx⟩ : (B ⊔ B' : Submodule Λ M)) ∈
      ⨅ n : ℕ, (maximalIdeal Λ ^ n • ⊤ : Submodule Λ (B ⊔ B' : Submodule Λ M)) := by
    refine (Submodule.mem_iInf _).2 fun n => ?_
    have h2 : y - y' ∈ (maximalIdeal Λ ^ n • (⊤ : Submodule Λ (B ⊔ B' : Submodule Λ M))).map (B ⊔ B').subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]; exact mem n
    obtain ⟨z, hz, hz'⟩ := h2
    have e : z = ⟨y - y', hx⟩ := Subtype.ext hz'
    exact e ▸ hz
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Λ).ne_top] at key
  have e := congrArg Subtype.val ((Submodule.mem_bot Λ).1 key)
  exact sub_eq_zero.1 e

theorem isDist_empty {X M : Type} [TopologicalSpace X] [AddCommGroup M] {O : Set X} {m : Set X → M}
    (hm : ArtinAllFields.Kron.IsDist O m) : m ∅ = 0 := by
  have t : ArtinAllFields.Kron.IsTest O (∅ : Set X) := ⟨isCompact_empty, isOpen_empty, Set.empty_subset _⟩
  have := hm ∅ ∅ t t (disjoint_bot_left)
  simpa using this

theorem isDist_biUnion {X M ι : Type} [TopologicalSpace X] [AddCommGroup M] {O : Set X} {m : Set X → M}
    (hm : ArtinAllFields.Kron.IsDist O m) (s : Finset ι) (B : ι → Set X) (hB : ∀ i ∈ s, ArtinAllFields.Kron.IsTest O (B i))
    (hd : (s : Set ι).PairwiseDisjoint B) : m (⋃ i ∈ s, B i) = ∑ i ∈ s, m (B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isDist_empty hm
  | insert a s ha ih =>
    have hB' : ∀ i ∈ s, ArtinAllFields.Kron.IsTest O (B i) := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hd' : (s : Set ι).PairwiseDisjoint B := hd.subset (by simp)
    have tU : ArtinAllFields.Kron.IsTest O (⋃ i ∈ s, B i) :=
      ⟨s.isCompact_biUnion fun i hi => (hB' i hi).compact, isOpen_biUnion fun i hi => (hB' i hi).isOpen,
        Set.iUnion₂_subset fun i hi => (hB' i hi).sub⟩
    have dj : Disjoint (B a) (⋃ i ∈ s, B i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun e => ha (e ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, hm _ _ (hB a (Finset.mem_insert_self a s)) tU dj, ih hB' hd']

theorem formalSum_add {Λ M ι : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    {x x' : ι → M} {y y' : M} (h : FSum Λ x y) (h' : FSum Λ x' y') : FSum Λ (x + x') (y + y') := by
  obtain ⟨B, hB, hy⟩ := h
  obtain ⟨B', hB', hy'⟩ := h'
  refine ⟨B ⊔ B', hB.sup hB', fun n => ((hy n).and (hy' n)).mono fun s hs => ?_⟩
  have e : y + y' - ∑ i ∈ s, (x + x') i = (y - ∑ i ∈ s, x i) + (y' - ∑ i ∈ s, x' i) := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mono le_rfl le_sup_left hs.1) (Submodule.smul_mono le_rfl le_sup_right hs.2)

theorem formalSum_zero {Λ M ι : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M] :
    FSum Λ (fun _ : ι => (0 : M)) 0 := ⟨⊥, Submodule.fg_bot, fun n => Filter.Eventually.of_forall fun s => by simp⟩

theorem formalSum_finset_sum {Λ M ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    (t : Finset κ) {x : κ → ι → M} {y : κ → M} (h : ∀ k ∈ t, FSum Λ (x k) (y k)) :
    FSum Λ (fun i => ∑ k ∈ t, x k i) (∑ k ∈ t, y k) := by
  induction t using Finset.induction_on with
  | empty => simpa using (formalSum_zero (Λ := Λ) (M := M) (ι := ι))
  | insert a t ha ih =>
    have := formalSum_add (h a (Finset.mem_insert_self a t)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert ha]
    exact this

theorem formalSum_neg {Λ M ι : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    {x : ι → M} {y : M} (h : FSum Λ x y) : FSum Λ (-x) (-y) := by
  obtain ⟨B, hB, hy⟩ := h
  refine ⟨B, hB, fun n => (hy n).mono fun s hs => ?_⟩
  have e : -y - ∑ i ∈ s, (-x) i = -(y - ∑ i ∈ s, x i) := by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; abel
  rw [e]; exact Submodule.neg_mem _ hs

theorem formalSum_sub {Λ M ι : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    {x x' : ι → M} {y y' : M} (h : FSum Λ x y) (h' : FSum Λ x' y') : FSum Λ (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using formalSum_add h (formalSum_neg h')

theorem formalSum_coboundary {Λ M ι I : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    (t : List I) {x : List I → ι → M} {y : List I → M} (h : ∀ s, FSum Λ (x s) (y s)) :
    FSum Λ (fun α => ArtinSoluble.Z.K.cob (fun s => x s α) t) (ArtinSoluble.Z.K.cob y t) := by
  induction t generalizing x y with
  | nil => simpa using (formalSum_zero (Λ := Λ) (M := M) (ι := ι))
  | cons a t ih =>
    simp only [ArtinSoluble.Z.K.cob_cons]
    exact formalSum_sub (h t) (ih (x := fun s => x (a :: s)) (y := fun s => y (a :: s)) fun s => h (a :: s))

end ArtinAllFieldsProofs.TestSetAtoms
