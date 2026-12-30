import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Definable

namespace ValuedModule

open MetricLattice

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J]

theorem relVal_le_sum {J α : Type} [LinearOrder α] {μ : J → Type} [∀ j, Fintype (μ j)]
    (s : Finset J) (g : J → α) (t : ∀ j, Matrix (μ j) ι R) {B C : ∀ j, M.Sub (μ j)} {X Y : M.Sub ι}
    (bound : ∀ x ∈ X, ∀ j ∈ s, (∀ k ∈ s, g j < g k → (t k).onTuples _ x ∈ B k) →
      (t j).onTuples _ x ∈ C j)
    (solutions : ∀ x ∈ X, (∀ j ∈ s, (t j).onTuples _ x ∈ B j) → x ∈ Y) :
    relVal X Y ≤ ∑ j ∈ s, relVal (C j) (B j) := by
  classical
  induction s using Finset.induction_on_max_value g generalizing X with
  | empty => exact relVal_nonpos_iff.2 (by simpa using! solutions)
  | insert j s notMem first ih =>
    let X' := X.infComap (t j) (B j)
    have image : X.mapSup (t j) (B j) ≤ C j ⊔ B j := Sub.mapSup_le_iff.2
      ⟨Sub.hom_mono le_rfl le_sup_left fun x hx => bound x hx j (by simp) (by grind), le_sup_right⟩
    have cut : relVal X X' ≤ relVal (C j) (B j) := by
      rw [relVal_of_ge (Sub.infComap_le_left ..), relVal_eq_val_sup_sub]
      linarith [val_mono image, val_mapSup_add_val_infComap X (t j) (B j)]
    have rest : relVal X' Y ≤ ∑ k ∈ s, relVal (C k) (B k) := by
      simp only [Finset.forall_mem_insert] at bound solutions
      exact ih (by grind [Sub.mem_infComap]) (by grind [Sub.mem_infComap])
    grw [relVal_triangle X X', cut, rest, Finset.sum_insert notMem]

theorem relVal_pi_le {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ)
    (A B : ∀ j, M.Sub (μ j)) :
    relVal (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, relVal (A j) (B j) :=
  relVal_le_sum _ (fun _ => 0) (fun j => .selectionMatrix R (e ∘ .mk j)) (by simp) (by simp)

@[fun_prop]
theorem continuous_mapSup (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.mapSup t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_mapSup

@[fun_prop]
theorem continuous_infComap (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.infComap t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_infComap

@[fun_prop]
theorem continuous_box : Continuous (Sub.box : (ι → M.Sub Unit) → M.Sub ι) := by
  refine (LipschitzWith.of_dist_le' (K := Fintype.card ι) fun U V => ?_).continuous
  have le : dist (Sub.box U) (Sub.box V) ≤ ∑ i, dist (U i) (V i) := by
    simpa only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib] using!
      add_le_add (relVal_pi_le _ U V) (relVal_pi_le _ V U)
  grw [le, dist_le_pi_dist U V]
  simp

theorem SubspaceFamily.IsClosedUnderMatrices.closure {M : RankModule R} {𝒲 : M.SubspaceFamily}
    (h : 𝒲.IsClosedUnderMatrices) : IsClosedUnderMatrices fun ι _ => closure (𝒲 ι) where
  bot ι _ := subset_closure (h.bot ι)
  mapSup hA t _ hB :=
    map_mem_closure₂ (f := (·.mapSup t ·)) (by fun_prop) hA hB fun _ hA _ => h.mapSup hA t
  infComap hA t _ hB :=
    map_mem_closure₂ (f := (·.infComap t ·)) (by fun_prop) hA hB fun _ hA _ => h.infComap hA t

end ValuedModule

namespace RankModule

open ValuedModule MetricLattice

variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

def dim (A : M.Sub ι) : ℝ := M.val A

theorem val_eq_dim (A : M.Sub ι) : val A = dim A := rfl

theorem dim_sup_add_dim_inf (A B : M.Sub ι) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B :=
  MetricLattice.val_sup_add_val_inf A B

theorem dim_bot : dim (⊥ : M.Sub ι) = 0 := M.valuation_bot ι

end RankModule
