import Gln.GaussianModel.AllRanks.Families.Sections
import Gln.GaussianModel.AllRanks.Families.EulerCharacteristic
import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section

namespace Grand

open Finset Toric ParametrisedFamilies TensorProduct
open Chow (ch)

variable {E R M : Type} [AddCommGroup E] [Ring R] [AddCommGroup M] [Module R M] {N : (Val E → ℝ) → Submodule R M} {Z : Submodule R M}
  {Δ D : Val E → ℝ} {χ : Chow E →ₗ[ℝ] ℝ} {𝔤 : QuaternionForms.Gauge R}

def CountsFrom (𝔤 : QuaternionForms.Gauge R) (N : (Val E → ℝ) → Submodule R M) (Z : Submodule R M) (Δ : Val E → ℝ) (χ : Chow E →ₗ[ℝ] ℝ) : Prop :=
  ∀ P, IsPolytope P → 𝔤 (N (Δ + P)) Z ≠ ⊤ ∧ (𝔤 (N (Δ + P)) Z).toReal = χ (ch (Δ + P))

theorem CountsFrom.at (h : CountsFrom 𝔤 N Z Δ χ) (p : IsPolytope (D - Δ)) : 𝔤 (N D) Z ≠ ⊤ ∧ (𝔤 (N D) Z).toReal = χ (ch D) := by
  simpa only [add_sub_cancel] using h _ p

theorem ParametrisedFamilies.gauge_torus {σ : Type} [Finite σ] (Λ : Val (E × (σ → ℤ)) → ℝ) :
    𝔤 (torus N Λ) ⊥ = ∑ m ∈ (finite_shadow Λ).toFinset, 𝔤 (N (slice Λ m)) ⊥ := by
  classical
  set s := (finite_shadow Λ).toFinset
  let F : (s → M) →ₗ[R] (σ → ℤ) →₀ M := ∑ i : s, Finsupp.lsingle i.1 ∘ₗ .proj i
  have a (x) (i : s) : F x i = x i := by simp [F, Finsupp.single_apply, Subtype.coe_inj]
  have b (x m) (h : m ∉ s) : F x m = 0 := by simp [F, fun i : s => ne_of_mem_of_not_mem i.2 h]
  have c {m} : m ∈ s ↔ m ∈ shadow Λ := by simp [s]
  have : torus N Λ = (Submodule.pi .univ fun i : s => N (slice Λ i)).map F := by
    refine le_antisymm (fun f h => ?_) fun _ => ?_
    · refine ⟨(f ·), fun i _ => by simpa [onSlice_of_mem (c.1 i.2)] using mem_torus.1 h i, ?_⟩
      ext m; by_cases k : m ∈ s
      exacts [a _ ⟨m, k⟩, (b _ m k).trans (not_not.1 (mt (mem_shadow_of_ne h) (c.not.1 k))).symm]
    · rintro ⟨x, h, rfl⟩
      refine mem_torus.2 fun m => ?_
      by_cases k : m ∈ s
      · rw [a x ⟨m, k⟩, onSlice_of_mem (c.1 k)]; exact h ⟨m, k⟩ trivial
      · simp [b x m k]
  rw [this, 𝔤.map_bot, LinearMap.ker_eq_bot.2 fun x y e => funext fun i => by rw [← a x, e, a], ← Submodule.pi_univ_bot, 𝔤.pi,
    sum_coe_sort s fun m => 𝔤 (N (slice Λ m)) ⊥]

variable [Module ℚ E]

theorem CountsFrom.torus {σ : Type} [Fintype σ] (c : CountsFrom 𝔤 N ⊥ Δ χ) (d : IsPolytope Δ) :
    CountsFrom 𝔤 (torus N) ⊥ (left (σ → ℤ) Δ) (torusChi _ χ) := fun P p => by
  have e (m) (h : m ∈ (finite_shadow (left _ Δ + P)).toFinset) := c.at (D := slice (left _ Δ + P) m) <| by
    rw [Set.Finite.mem_toFinset, (slice_left_add d p).1] at h
    simpa [(slice_left_add d p).2 m h] using isPolytope_slice p h
  rw [gauge_torus, torusChi_chernCharacter χ (by fun_prop), finsum_mem_eq_finite_toFinset_sum _ (finite_shadow _), ENNReal.toReal_sum fun m h => (e m h).1]
  exact ⟨ENNReal.sum_ne_top.2 fun m h => (e m h).1, sum_congr rfl fun m h => (e m h).2⟩

namespace Blocks

variable (V : Blocks) {J : Finset V.β} {b : V.β}

theorem comap_rel (new : b ∉ J) : (V.ideal R M J).comap (V.rel R M b) = V.ideal R M J := by
  have h : ExactFrom (fun _ : Val ℚ → ℝ => (⊥ : Submodule R M)) 0 := ⟨.zero, by simp, by simp, by simp⟩
  have e (P) : partly (fun _ : Val ℚ → ℝ => (⊥ : Submodule R M)) J P = V.ideal R M J := by simp [partly]
  exact le_antisymm (fun a m => (e _).le (mem_of_rel_mem h (exact_partly h J) new ((e _).ge m))) fun a m => (e _).le (rel_mem_partly h .zero ((e _).ge m))

theorem counts_partly (h : ExactFrom N Δ) (c : CountsFrom 𝔤 N ⊥ Δ χ) (J : Finset V.β) :
    CountsFrom 𝔤 (partly N J) (V.ideal R M J) (left V.Lat Δ + ∑ b ∈ J, V.simplex E b)
      (torusChi V.Lat χ ∘ₗ .mulLeft ℝ (∏ b ∈ J, (1 - ch (-V.simplex E b)))) := by
  induction J using Finset.induction with
  | empty => simpa [CountsFrom, partly, ideal] using c.torus (σ := V.ι ⊕ V.β) h.polytope
  | insert b J new ih =>
    intro P p
    have k := (exact_partly h J).add p
    have y := isPolytope_simplex (E := E) b
    have A := ih P p
    have B := ih _ (p.add y)
    rw [← add_assoc] at B
    rw [sum_insert new, add_comm (V.simplex E b), ← add_assoc, add_right_comm _ _ P]
    generalize left V.Lat Δ + ∑ b ∈ J, V.simplex E b + P = Λ at k A B
    have le : V.ideal R M J ≤ V.ideal R M (insert b J) := le_sup_left.trans ideal_insert.ge
    have e : partly N J (Λ + V.simplex E b) ⊓ V.ideal R M (insert b J) = (partly N J Λ).map (V.rel R M b) ⊔ V.ideal R M J := by
      refine le_antisymm (fun x m => ?_) (sup_le (fun _ ⟨a, m, e⟩ => e ▸ ⟨rel_mem_partly h k.polytope m, rel_mem (mem_insert_self ..) a⟩)
        (le_inf le_sup_right le))
      obtain ⟨u, hu, _, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (ideal_insert.le m.2)
      exact add_mem (Submodule.mem_sup_right hu) (Submodule.mem_sup_left
        ⟨a, mem_of_rel_mem h k new ((Submodule.add_mem_iff_right _ (Submodule.mem_sup_right hu)).1 m.1), rfl⟩)
    have s := 𝔤.inf_right (partly N J (Λ + V.simplex E b)) (V.ideal R M (insert b J)) (V.ideal R M J)
    rw [e, inf_of_le_right le, 𝔤.sup_self, 𝔤.map_left, V.comap_rel new] at s
    rw [s, ENNReal.add_ne_top] at B
    rw [partly, 𝔤.sup_self, ← 𝔤.sup_self, ← sup_of_le_right le, ← sup_assoc, sup_of_le_right le, 𝔤.sup_self, ← partly]
    refine ⟨B.1.1, ?_⟩
    rw [eq_sub_of_add_eq ((ENNReal.toReal_add B.1.1 B.1.2).symm.trans B.2), A.2, ← map_sub]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, prod_insert new, Chow.chernCharacter_add k.polytope.toric y.toric]
    congr 1
    linear_combination (∏ b ∈ J, (1 - ch (-V.simplex E b))) * ch Λ * Chow.chernChar_neg_mul y.toric

theorem counts_times [Module ℚ M] (h : ExactFrom N Δ) (c : CountsFrom 𝔤 N ⊥ Δ χ) : CountsFrom 𝔤 (V.times N) ⊥ (V.start Δ) (V.chi χ) := fun P p => by
  rw [V.times_eq h ((V.exact_times h).polytope.add p), 𝔤.map_bot, ker_value, ← 𝔤.sup_self]
  exact V.counts_partly h c univ P p

end Blocks

end Grand
