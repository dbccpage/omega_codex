import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

private theorem seg_mem {P : Type} [Group P] (x : ℕ → P) (H : Subgroup P) (a b : ℕ)
    (h : ∀ i, a ≤ i → i < b → x i ∈ H) : seg x a b ∈ H := by
  refine H.list_prod_mem ?_
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_range'_1] at hi
  exact h i hi.1 (by omega)

private theorem seg_split {P : Type} [Group P] (x : ℕ → P) (j m : ℕ) :
    seg x 0 (j + m + 1) = seg x 0 j * (x j * seg x (j + 1) (j + m + 1)) := by
  have e1 : j + m + 1 - (j + 1) = m := by omega
  have e2 : List.range' 0 (j + m + 1) = List.range' 0 j ++ j :: List.range' (j + 1) m := by
    rw [Nat.add_assoc, ← List.range'_append_1, List.range'_succ, Nat.zero_add]
  simp only [seg, Nat.sub_zero, e1, e2, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons]

private theorem cl_eq {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (x : ℕ → P) (n j : ℕ)
    (hj : j ≤ n) (h1 : seg x 0 (n + 1) = 1) (S : Set P) (hS : S ⊆ x '' Set.Iic n)
    (h : ∀ i ≤ n, i ≠ j → x i ∈ S) : cl S = cl (x '' Set.Iic n) := by
  unfold cl
  congr 1
  refine le_antisymm (Subgroup.closure_mono hS) ((Subgroup.closure_le _).2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    have ha := seg_mem x (Subgroup.closure S) 0 i
      fun k _ hk => Subgroup.subset_closure (h k (by omega) (by omega))
    have hb := seg_mem x (Subgroup.closure S) (i + 1) (i + m + 1)
      fun k _ hk => Subgroup.subset_closure (h k (by omega) (by omega))
    have hc := (Subgroup.closure S).one_mem
    rw [← h1, seg_split] at hc
    exact (Subgroup.mul_mem_cancel_right _ hb).1 ((Subgroup.mul_mem_cancel_left _ ha).1 hc)
  · exact Subgroup.subset_closure (h i hi hij)

private def rot (n e i : ℕ) : ℕ := if i < n - e then i + e + 1 else i - (n - e)
private def fw (n e : ℕ) (A : ℕ × ℕ) : ℕ × ℕ :=
  if A.2 ≤ A.1 then (Nat.pair A.1 A.2, 0)
  else if e < A.1 then (A.1 - (e + 1), A.2 - (e + 1)) else (A.1 + (n - e), A.2 + (n - e))
private def bw (n e : ℕ) (B : ℕ × ℕ) : ℕ × ℕ :=
  if B.2 = 0 then Nat.unpair B.1
  else if B.1 < n - e then (B.1 + e + 1, B.2 + e + 1) else (B.1 - (n - e), B.2 - (n - e))

private theorem bw_fw_eq_self {n e : ℕ} {A : ℕ × ℕ} (h : A.2 ≤ n + 1) : bw n e (fw n e A) = A := by
  obtain ⟨a, b⟩ := A
  simp only [fw] at *
  split_ifs with h1 h2
  · simp [bw]
  · simp only [bw]
    rw [if_neg (by omega), if_pos (by omega)]
    ext <;> simp only <;> omega
  · simp only [bw]
    rw [if_neg (by omega), if_neg (by omega)]
    ext <;> simp only <;> omega

private theorem fw_snd_le {n e : ℕ} {A : ℕ × ℕ} (he : e ≤ n) (h : A.2 ≤ n + 1) (h' : ¬InIndexRange A e) :
    (fw n e A).2 ≤ n := by
  simp only [fw, InIndexRange] at *
  split_ifs <;> simp only <;> omega

private theorem in_fw_iff {n e : ℕ} {A : ℕ × ℕ} (he : e ≤ n) (h : A.2 ≤ n + 1) (h' : ¬InIndexRange A e)
    (i : ℕ) : InIndexRange (fw n e A) i ↔ i < n ∧ InIndexRange A (rot n e i) := by
  simp only [fw, InIndexRange, rot] at *
  split_ifs <;> simp only <;> omega

private theorem seg_rot_fw_eq {P : Type} [Group P] (x : ℕ → P) {n e : ℕ} {A : ℕ × ℕ}
    (h : A.2 ≤ n + 1) :
    seg (fun i => x (rot n e i)) (fw n e A).1 (fw n e A).2 = seg x A.1 A.2 := by
  unfold seg
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_map, List.length_range', fw]
    split_ifs <;> simp only <;> omega
  · intro i _ h2
    simp only [List.length_map, List.length_range'] at h2
    simp only [List.getElem_map, List.getElem_range']
    congr 1
    unfold fw
    split_ifs <;> simp only [rot] <;> split_ifs <;> omega

theorem multiTwistFixedPointsSphere_of_disc (h : P1.All) (hf : FreenessUniversalProperty₂) (h0 : MultiTwistFixedPointsDisc) : MultiTwistFixedPointsSphere := by
  intro P _ _ _ n x L t V k e hfr h1 tw hV hk he hL hc p hp hcm
  have r1 : ∀ i < n, rot n e i ≤ n ∧ rot n e i ≠ e := by
    intro i hi; unfold rot; split_ifs <;> omega
  have r2 : ∀ i ≤ n, i ≠ e → ∃ j < n, rot n e j = i := by
    intro i hi hie
    by_cases hl : e < i
    · exact ⟨i - (e + 1), by omega, by unfold rot; split_ifs <;> omega⟩
    · exact ⟨i + (n - e), by omega, by unfold rot; split_ifs <;> omega⟩
  have c0 : cl (Set.range fun i : Fin n => x (i + 1)) = cl (x '' Set.Iic n) := by
    refine cl_eq x n 0 (Nat.zero_le _) h1 _ ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨i + 1, i.2, rfl⟩
    · intro i hi h0
      exact ⟨⟨i - 1, by omega⟩, congrArg x (by simp only; omega)⟩
  have c1 : cl (Set.range fun i : Fin n => x (rot n e i)) = cl (x '' Set.Iic n) := by
    refine cl_eq x n e he h1 _ ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (r1 i i.2).1, rfl⟩
    · intro i hi h0
      obtain ⟨j, hj, rfl⟩ := r2 i hi h0
      exact ⟨⟨j, hj⟩, rfl⟩
  have c2 : cl ((fun i => x (rot n e i)) '' Set.Iio n) = cl (x '' Set.Iic n) := by
    refine cl_eq x n e he h1 _ ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨_, (r1 i hi).1, rfl⟩
    · intro i hi h0
      obtain ⟨j, hj, rfl⟩ := r2 i hi h0
      exact ⟨j, hj, rfl⟩
  have hin := fun A hA => in_fw_iff he (tw.le A hA) (hL A hA)
  refine h0 P n (fun i => x (rot n e i)) (L.map (fw n e)) (fun B => t (bw n e B)) V k
    ((hf P P (Fin n) _).2.2.2.2.1 inferInstance hfr _ (c1.trans c0.symm)) ⟨?_, ?_, ?_, ?_, ?_⟩
    hV hk ?_ p (c2 ▸ hp) ?_
  · simp only [List.forall_mem_map]
    exact fun A hA => fw_snd_le he (tw.le A hA) (hL A hA)
  · simp only [List.forall_mem_map]
    intro A hA B hB
    simp only [hin A hA, hin B hB]
    rcases tw.lam A hA B hB with q | q | q
    · exact .inl fun i hi => ⟨hi.1, q _ hi.2⟩
    · exact .inr (.inl fun i hi => ⟨hi.1, q _ hi.2⟩)
    · exact .inr (.inr fun i hi hj => q _ hi.2 hj.2)
  · simp only [List.forall_mem_map]
    intro A hA B hB
    rw [bw_fw_eq_self (tw.le A hA), bw_fw_eq_self (tw.le B hB)]
    exact tw.cm A hA B hB
  · simp only [List.forall_mem_map]
    intro A hA i hi
    rw [bw_fw_eq_self (tw.le A hA), seg_rot_fw_eq x (tw.le A hA)]
    exact tw.ins A hA _ ((hin A hA i).1 hi).2
  · simp only [List.forall_mem_map]
    intro A hA i hi hn
    rw [bw_fw_eq_self (tw.le A hA)]
    exact tw.out A hA _ (Nat.lt_succ_of_le (r1 i hi).1) fun q => hn ((hin A hA i).2 ⟨hi, q⟩)
  · intro i hi
    rcases hc _ (r1 i hi).1 (r1 i hi).2 with q | ⟨A, hA, q, q'⟩
    · exact .inl q
    · refine .inr ⟨_, List.mem_map_of_mem hA, (hin A hA i).2 ⟨hi, q⟩, ?_⟩
      rw [seg_rot_fw_eq x (tw.le A hA)]
      exact q'
  · have : (L.map (fw n e)).map (fun B => t (bw n e B)) = L.map t := by
      rw [List.map_map]
      exact List.map_congr_left fun A hA => congrArg t (bw_fw_eq_self (tw.le A hA))
    rw [this]
    exact hcm

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
