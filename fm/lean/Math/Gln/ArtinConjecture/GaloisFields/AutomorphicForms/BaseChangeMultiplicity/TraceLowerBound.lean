import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Main
set_option autoImplicit false
open scoped Classical
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.MultiplicityBound
open UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.AdelicMatching UnitaryBaseChange.InertHeckeOperators
theorem sum_le {ι Y : Type} [AddCommGroup Y] [Module ℂ Y] (p : ι → Submodule ℂ Y) (hp : iSupIndep p)
    (X : Submodule ℂ Y) [FiniteDimensional ℂ X] (s : Finset ι) (h : ∀ i ∈ s, p i ≤ X) :
    ∑ i ∈ s, Module.finrank ℂ (p i) ≤ Module.finrank ℂ X := by
  have key : ∀ t : Finset ι, t ⊆ s → Module.finrank ℂ (⨆ i ∈ t, p i : Submodule ℂ Y) = ∑ i ∈ t, Module.finrank ℂ (p i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      have : (⨆ i ∈ (∅ : Finset ι), p i) = ⊥ := by simp
      rw [this]; simp
    | insert a t ha ih =>
      intro hs
      have hat : p a ≤ X := h a (hs (Finset.mem_insert_self a t))
      have htX : (⨆ i ∈ t, p i : Submodule ℂ Y) ≤ X := iSup₂_le fun i hi => h i (hs (Finset.mem_insert_of_mem hi))
      have : FiniteDimensional ℂ (p a) := Submodule.finiteDimensional_of_le hat
      have : FiniteDimensional ℂ (⨆ i ∈ t, p i : Submodule ℂ Y) := Submodule.finiteDimensional_of_le htX
      have d : Disjoint (p a) (⨆ i ∈ t, p i) := hp.disjoint_biSup ha
      have e := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ t, p i)
      rw [d.eq_bot, finrank_bot, add_zero] at e
      rw [Finset.sum_insert ha, ← ih (fun x hx => hs (Finset.mem_insert_of_mem hx)), ← e, Finset.iSup_insert]
  rw [← key s le_rfl]
  exact Submodule.finrank_mono (iSup₂_le h)
section abs
variable {G Γ : Type} [Group G] [Group Γ] {M : Rp G} {J : Subgroup G} {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ}
  {Jv : Subgroup Γ} {X : Type} {Λ : Set X} {t : X → G} {χ : X → ℂ}
theorem g_lowerM (P : IsLocalProductDecomposition J Jv i p) (hJ : Fin' J) (hv : Fin' Jv) (ht : ∀ x ∈ Λ, p (t x) = 1) (hM : IsSemisimpleRepresentation₂ M) (hσ : IsSchurIrreducible σ)
    [FiniteDimensional ℂ (fx σ Jv)] [FiniteDimensional ℂ (fx M J)]
    {Ty : Submodule ℂ M.Y → Prop} (hT : ∀ N N', IsIrreducibleSubrepresentation M N → IsIrreducibleSubrepresentation M N' → Cl M N' = Cl M N → Ty N → Ty N') {op g}
    (ho : Acts M J (gen M J Λ t χ) Ty op 1 (i g))
    (h : ∀ N, IsIrreducibleSubrepresentation M N → Ty N → N ⊓ gen M J Λ t χ ≠ ⊥ → ∃ j ∈ IntertwinersAlong σ M i, j ≠ 0 ∧ ∀ y, j y ∈ N)
    (D : Finset (Submodule ℂ M.Y)) (hD : ∀ c ∈ D, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N ∧ Ty N) :
    ‖trOn (fx σ Jv) (hkL σ Jv g)‖ * (∑ c ∈ D, Module.finrank ℂ (c ⊓ gen M J Λ t χ : Submodule ℂ M.Y) : ℕ) ≤
      ‖trOn (gen M J Λ t χ) op‖ * Module.finrank ℂ (fx σ Jv) := by
  have := Submodule.finiteDimensional_of_le (gen_le hJ : gen M J Λ t χ ≤ fx M J)
  have sg := stable_genEigenspace_heckeOp (M := M) (χ := χ) P hJ hv ht g
  obtain ⟨C, h1, h2⟩ := hM.cover (gen M J Λ t χ)
  have h1' : ∀ c ∈ D ∪ C, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N := fun c hc => by
    rcases Finset.mem_union.1 hc with e | e
    exacts [(hD c e).imp fun N h => ⟨h.1, h.2.1⟩, h1 c e]
  let f : Submodule ℂ M.Y → ℕ := fun c => if ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N ∧ Ty N then
    Module.finrank ℂ (c ⊓ gen M J Λ t χ : Submodule ℂ M.Y) else 0
  have k : trOn (gen M J Λ t χ) op * Module.finrank ℂ (fx σ Jv) =
      trOn (fx σ Jv) (hkL σ Jv g) * (∑ c ∈ D ∪ C, f c : ℕ) := by
    rw [hM.split (fn_gen hJ) (operator_stable hM (fn_gen hJ) hJ hT sg ho) (fun N hN => ⟨N, hN, fun y hy =>
      (op_st hM (fn_gen hJ) hJ hT sg ho hN y hy).1⟩) _ h1' (h2.trans (biSup_mono fun c hc => Finset.mem_union_right _ hc)),
      Finset.sum_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨N, hN, rfl⟩ := h1' c hc
    rw [op_tr hM (fn_gen hJ) hJ hT sg ho hN]
    by_cases q : Ty N
    · simp only [f, if_pos q, if_pos (⟨N, hN, rfl, q⟩ : ∃ N', IsIrreducibleSubrepresentation M N' ∧ Cl M N = Cl M N' ∧ Ty N'), one_mul]
      by_cases b : Cl M N ⊓ gen M J Λ t χ = ⊥
      · rw [b, trOn_zero (V := ⊥) fun y hy => by simp [show y = 0 from hy]]; simp
      · obtain ⟨j, a, b, c⟩ := h N hN q (cl_bot hM (fn_gen hJ) hN b)
        exact (cls_tr P hJ hv ht hM hN hσ a b c g).1
    · have : ¬ ∃ N', IsIrreducibleSubrepresentation M N' ∧ Cl M N = Cl M N' ∧ Ty N' := fun ⟨N', a, b, c⟩ => q (hT _ _ a hN b c)
      simp [f, q, this]
  have := congrArg norm k
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at this
  rw [this]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (norm_nonneg _)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (f := f) Finset.subset_union_left
    fun _ _ _ => Nat.zero_le _)
  refine Finset.sum_congr rfl fun c hc => ?_
  exact (if_pos (hD c hc)).symm
end abs
end ArtinGaloisProofs.MultiplicityBound
