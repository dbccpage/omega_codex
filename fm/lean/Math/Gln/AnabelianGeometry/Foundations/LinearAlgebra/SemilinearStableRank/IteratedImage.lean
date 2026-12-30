import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements

namespace PadicSections
namespace G

section
variable {k : Type} [Field k] (σ : RingAut k) {V : Type} [AddCommGroup V] [Module k V]
  (T : V →+ V)

theorem ringAut_pow_succ_apply (i : ℕ) (x : k) : (σ ^ (i+1)) x = (σ ^ i) (σ x) := by
  rw [pow_succ]; rfl

theorem semilinear_iterate_map_smul (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (i : ℕ) (c : k) (v : V) :
    T^[i] (c • v) = (σ ^ i) c • T^[i] v := by
  induction i generalizing c v with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT, ih, ringAut_pow_succ_apply]

theorem semilinear_iterate_map_add (i : ℕ) (u v : V) : T^[i] (u + v) = T^[i] u + T^[i] v := by
  induction i generalizing u v with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

theorem semilinear_iterate_map_zero (i : ℕ) : T^[i] 0 = 0 := Function.iterate_fixed (map_zero T) i

def iteratedRangeSubmodule (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (i : ℕ) : Submodule k V where
  carrier := Set.range (T^[i])
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, semilinear_iterate_map_add T i u v⟩
  zero_mem' := ⟨0, semilinear_iterate_map_zero T i⟩
  smul_mem' := by
    rintro c _ ⟨v, rfl⟩
    refine ⟨(σ ^ i).symm c • v, ?_⟩
    rw [semilinear_iterate_map_smul σ T hT, RingEquiv.apply_symm_apply]

theorem range_iterate_succ_eq_image (i : ℕ) : Set.range (T^[i+1]) = T '' Set.range (T^[i]) := by
  rw [Function.iterate_succ', Set.range_comp]

theorem range_succ_sub (i : ℕ) : Set.range (T^[i+1]) ⊆ Set.range (T^[i]) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨T v, (Function.iterate_succ_apply _ _ _).symm⟩

theorem range_iterate_antitone {i j : ℕ} (h : i ≤ j) : Set.range (T^[j]) ⊆ Set.range (T^[i]) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (range_succ_sub T _).trans ih

theorem range_iterate_add_eq_of_succ_eq {i : ℕ} (h : Set.range (T^[i+1]) = Set.range (T^[i])) (j : ℕ) :
    Set.range (T^[i+j]) = Set.range (T^[i]) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, range_iterate_succ_eq_image, ih, ← range_iterate_succ_eq_image, h]

theorem stab_n [FiniteDimensional k V] (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    Set.range (T^[Module.finrank k V + 1]) = Set.range (T^[Module.finrank k V]) := by
  by_contra hne
  have key : ∀ i, i ≤ Module.finrank k V + 1 →
      Module.finrank k (iteratedRangeSubmodule σ T hT i) + i ≤ Module.finrank k V := by
    intro i hi
    induction i with
    | zero =>
      have := Submodule.finrank_le (iteratedRangeSubmodule σ T hT 0)
      omega
    | succ i ih =>
      have hlt : iteratedRangeSubmodule σ T hT (i+1) < iteratedRangeSubmodule σ T hT i := by
        refine lt_of_le_of_ne (fun x hx => range_succ_sub T i hx) ?_
        intro heq
        apply hne
        have h1 : Set.range (T^[i+1]) = Set.range (T^[i]) :=
          congrArg (fun S : Submodule k V => (S : Set V)) heq
        have a := range_iterate_add_eq_of_succ_eq T h1 (Module.finrank k V + 1 - i)
        have b := range_iterate_add_eq_of_succ_eq T h1 (Module.finrank k V - i)
        rw [show i + (Module.finrank k V + 1 - i) = Module.finrank k V + 1 by omega] at a
        rw [show i + (Module.finrank k V - i) = Module.finrank k V by omega] at b
        rw [a, b]
      have h2 := Submodule.finrank_lt_finrank_of_lt hlt
      have h3 := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem stablePartSet_eq_range_iterate_finrank [FiniteDimensional k V] (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    stablePartSet T = Set.range (T^[Module.finrank k V]) := by
  unfold stablePartSet
  apply Set.Subset.antisymm
  · exact Set.iInter_subset (fun i => Set.range (T^[i])) _
  · refine Set.subset_iInter fun i => ?_
    rcases le_total i (Module.finrank k V) with h | h
    · exact range_iterate_antitone T h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [range_iterate_add_eq_of_succ_eq T (stab_n σ T hT) j]

theorem stableRank_eq_finrank_iteratedRange [FiniteDimensional k V] (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    stableRank k T = Module.finrank k (iteratedRangeSubmodule σ T hT (Module.finrank k V)) := by
  have h : stablePartSet T = ((iteratedRangeSubmodule σ T hT (Module.finrank k V) : Submodule k V) : Set V) :=
    stablePartSet_eq_range_iterate_finrank σ T hT
  unfold stableRank
  rw [h, Submodule.span_eq]

end

end G
end PadicSections
