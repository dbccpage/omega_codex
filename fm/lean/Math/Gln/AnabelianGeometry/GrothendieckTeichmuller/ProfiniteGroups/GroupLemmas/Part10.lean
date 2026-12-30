import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part02

namespace PadicSections.GrothendieckTeichmullerTheory

section
variable {α P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P]

private theorem ProfinitePowerProducts.profinitePower_mul (x : P) (m n : ProfiniteInt₃) : zp x (m * n) = zp x m * zp x n := by
  unfold zp; exact map_mul _ m n

private theorem ProfinitePowerProducts.profinitePower_exponent_one (x : P) : zp x 1 = 1 := by
  unfold zp; exact map_one _

private theorem ProfinitePowerProducts.zp_zi_one (x : P) : zp x (zi 1) = x := by
  unfold zp zi; rw [Hat.lift_of]; simp

private theorem ProfinitePowerProducts.commute_profinitePower (hz : P1.ProfinitePowerFacts) {a b : P} (h : Commute a b) (m n : ProfiniteInt₃) :
    Commute (zp a m) (zp b n) := by
  have e1 : b * a * b⁻¹ = a := by rw [← h.eq, mul_inv_cancel_right]
  have t1 := (hz P P a).2.2.2.1 b m
  rw [e1] at t1
  have h1 : Commute b (zp a m) := mul_inv_eq_iff_eq_mul.mp t1.symm
  have e2 : zp a m * b * (zp a m)⁻¹ = b := by rw [← h1.eq, mul_inv_cancel_right]
  have t2 := (hz P P b).2.2.2.1 (zp a m) n
  rw [e2] at t2
  exact mul_inv_eq_iff_eq_mul.mp t2.symm

private theorem ProfinitePowerProducts.pmul (f : α → P) (l : List α)
    (hc : ∀ A ∈ l, ∀ B ∈ l, ∀ m n : ProfiniteInt₃, Commute (zp (f A) m) (zp (f B) n)) (m n : α → ProfiniteInt₃) :
    (l.map fun A => zp (f A) (m A)).prod * (l.map fun A => zp (f A) (n A)).prod =
      (l.map fun A => zp (f A) (m A * n A)).prod := by
  induction l with
  | nil => simp
  | cons B l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hB : Commute (l.map fun A => zp (f A) (m A)).prod (zp (f B) (n B)) := by
      apply Commute.list_prod_left
      intro x hx
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
      exact hc A (List.mem_cons_of_mem _ hA) B (by simp) _ _
    rw [ProfinitePowerProducts.profinitePower_mul, ← ih (fun A hA B' hB' =>
      hc A (List.mem_cons_of_mem _ hA) B' (List.mem_cons_of_mem _ hB'))]
    rw [mul_assoc, mul_assoc, ← mul_assoc (l.map fun A => zp (f A) (m A)).prod, hB.eq]
    simp only [mul_assoc]

private theorem ProfinitePowerProducts.prod_profinitePow_one (f : α → P) (l : List α) :
    (l.map fun A => zp (f A) (1 : ProfiniteInt₃)).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨A, _, rfl⟩ := List.mem_map.mp hx
  exact ProfinitePowerProducts.profinitePower_exponent_one _

private theorem ProfinitePowerProducts.prod_profinitePow_single [DecidableEq α] (f : α → P) (l : List α) (hl : l.Nodup) (A : α)
    (hA : A ∈ l) : (l.map fun B => zp (f B) (if B = A then zi 1 else 1)).prod = f A := by
  induction l with
  | nil => simp at hA
  | cons B l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    by_cases h : B = A
    · subst h
      rw [if_pos rfl, ProfinitePowerProducts.zp_zi_one, List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
      rw [if_neg (fun (e : C = B) => hl.1 (e ▸ hC)), ProfinitePowerProducts.profinitePower_exponent_one]
    · rw [if_neg h, ProfinitePowerProducts.profinitePower_exponent_one, one_mul]
      exact ih hl.2 ((List.mem_cons.mp hA).resolve_left (Ne.symm h))
end

open Classical in
theorem ProfinitePowerProducts.mem (H : PureBraidPremises) {I : Type} [Finite I] {o : I ↪ ℝ} {L : List (Set I)} {a : M I}
    {g : Set I → G (M I)} (ht : Tor o L a g) :
    ∀ p, p ∈ tor L g ↔ ∃ m : Set I → ProfiniteInt₃, p = (L.dedup.map fun A => zp (g A) (m A)).prod := by
  have hc : ∀ A ∈ L.dedup, ∀ B ∈ L.dedup, ∀ m n : ProfiniteInt₃, Commute (zp (g A) m) (zp (g B) n) := by
    intro A hA B hB m n
    rw [List.mem_dedup] at hA hB
    exact ProfinitePowerProducts.commute_profinitePower H.h1.zp (TwistCommutation.comm H ht.1 (ht.2.2 A hA) (ht.2.2 B hB) (ht.2.1 A hA B hB)) m n
  have hF : Continuous fun m : Set I → ProfiniteInt₃ => (L.dedup.map fun A => zp (g A) (m A)).prod := by
    apply continuous_list_prod
    intro A _
    exact (map_continuous (Hat.lift (zpowersHom (G (M I)) (g A)))).comp (continuous_apply A)
  let T : Subgroup (G (M I)) :=
    { carrier := Set.range fun m : Set I → ProfiniteInt₃ => (L.dedup.map fun A => zp (g A) (m A)).prod
      mul_mem' := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨fun A => m A * n A, (ProfinitePowerProducts.pmul g _ hc m n).symm⟩
      one_mem' := ⟨fun _ => 1, ProfinitePowerProducts.prod_profinitePow_one g _⟩
      inv_mem' := by
        rintro _ ⟨m, rfl⟩
        refine ⟨fun A => (m A)⁻¹, ?_⟩
        apply eq_inv_of_mul_eq_one_left
        rw [ProfinitePowerProducts.pmul g _ hc]
        simp only [inv_mul_cancel]
        exact ProfinitePowerProducts.prod_profinitePow_one g _ }
  have hT : IsClosed (T : Set (G (M I))) := (isCompact_range hF).isClosed
  intro p
  constructor
  · intro hp
    have hle : tor L g ≤ T := by
      apply Subgroup.topologicalClosure_minimal _ _ hT
      rw [Subgroup.closure_le]
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨fun B => if B = A then zi 1 else 1,
        ProfinitePowerProducts.prod_profinitePow_single g _ (List.nodup_dedup L) A (List.mem_dedup.mpr hA)⟩
    obtain ⟨m, hm⟩ := hle hp
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, rfl⟩
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    have hr : zp (g A) (m A) ∈ cl {g A} := by
      have e := (H.h1.zp (G (M I)) (G (M I)) (g A)).2.2.2.2.2.2.2.1
      show zp (g A) (m A) ∈ ((cl {g A} : Subgroup (G (M I))) : Set (G (M I)))
      rw [← e]
      exact ⟨m A, rfl⟩
    refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_) hr
    rw [Set.singleton_subset_iff]
    exact ⟨A, List.mem_dedup.mp hA, rfl⟩

end PadicSections.GrothendieckTeichmullerTheory
