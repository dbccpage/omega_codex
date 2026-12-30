import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.ConnectedList

namespace AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights

theorem nf_ofFn {β : Type} (l : List β) (m : ℕ) (h : l.length = m) : ∃ f : Fin m → β, l = List.ofFn f := by
  subst h
  exact ⟨l.get, (List.ofFn_get l).symm⟩

theorem nf_list {G : Type} [Group G] {α : Type} (A : Finset α) (e : α → G) (s : ℕ)
    (w : Fin (s + 1) → List (α × Bool)) (hQ : Quad w) (hC : Conn w)
    (hA : ∀ (j : Fin (s + 1)) (a : α) (b : Bool), (a, b) ∈ w j → a ∈ A) :
    nf_N (Subgroup.closure (e '' (A : Set α))) A.card (List.ofFn fun j : Fin (s + 1) => ev e (w j)) := by
  classical
  have hm : ∀ x : α × Bool, x ∈ (List.ofFn w).flatten ↔ ∃ j : Fin (s + 1), x ∈ w j := fun x => by
    simp only [List.mem_flatten, List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨j, h⟩, k⟩ => ⟨j, h ▸ k⟩, fun ⟨j, k⟩ => ⟨_, ⟨j, rfl⟩, k⟩⟩
  have h1 : nf_Q A (List.ofFn w).flatten := by
    refine ⟨hQ.1, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨j, k⟩ := (hm x).1 hx
      exact (hm _).2 (hQ.2 j x.1 x.2 k)
    · obtain ⟨j, k⟩ := (hm x).1 hx
      exact hA j x.1 x.2 k
  rw [List.ofFn_succ, List.flatten_cons] at h1
  have k := nf_many e _ A _ _ rfl h1 fun J ⟨u, hu, uJ⟩ => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    obtain ⟨j, hj, j', hj', a, b, k1, k2⟩ := hC (Finset.univ.filter fun j : Fin (s + 1) => j ≠ 0 ∧ w j ∈ J)
      ⟨i.succ, by simpa using uJ⟩ fun e1 => by
        have h0 := Finset.mem_univ (0 : Fin (s + 1))
        rw [← e1] at h0
        simp at h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj hj'
    obtain ⟨i1, rfl⟩ := Fin.exists_succ_eq.2 hj.1
    refine ⟨_, List.mem_ofFn.2 ⟨i1, rfl⟩, hj.2, (a, b), k1, ?_⟩
    by_cases e1 : j' = 0
    · exact .inl (e1 ▸ k2)
    · obtain ⟨i2, rfl⟩ := Fin.exists_succ_eq.2 e1
      exact .inr ⟨_, List.mem_ofFn.2 ⟨i2, rfl⟩, hj' e1, k2⟩
  rw [List.ofFn_succ]
  rwa [List.map_ofFn] at k

theorem nf_main : QuadraticWordNormalForm := by
  intro G _ α A e s w hQ hC hA
  obtain ⟨ab, Y, Z, h1, h2, h3, h4⟩ := nf_list A e s w hQ hC hA
  obtain ⟨y, rfl⟩ := nf_ofFn Y (s + 1) (by simpa using h3.length_eq)
  obtain ⟨g, hg⟩ : ∃ g : ℕ, ab.length = g := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, Z.length = r := ⟨_, rfl⟩
  obtain ⟨f, rfl⟩ := nf_ofFn ab g hg
  obtain ⟨z, rfl⟩ := nf_ofFn Z r hr
  rw [List.map_ofFn] at h2
  simp only [List.length_ofFn] at h1
  simp only [List.forall_mem_ofFn_iff] at h4
  refine ⟨g, r, fun i => (f i).1, fun i => (f i).2, y, z, by omega, h2, fun j => ?_, le_antisymm ?_ ?_⟩
  · have := (List.forall₂_iff_get.1 h3).2 j (by simpa using j.2) (by simpa using j.2)
    simpa only [List.get_ofFn, Fin.cast_mk, Fin.eta] using this
  · obtain ⟨k1, k2, k3⟩ := (h4 _).1 le_rfl
    rw [Subgroup.closure_le]
    rintro _ ⟨((i | i | i) | i), rfl⟩
    exacts [(k1 i).1, (k1 i).2, k2 _, k3 i]
  · generalize hK : Subgroup.closure (Set.range (Sum.elim (bs (fun i => (f i).1) (fun i => (f i).2) y) z)) = K
    have hk : ∀ i : (Fin g ⊕ Fin g ⊕ Fin s) ⊕ Fin r,
        Sum.elim (bs (fun i => (f i).1) (fun i => (f i).2) y) z i ∈ K :=
      fun i => hK ▸ Subgroup.subset_closure ⟨i, rfl⟩
    have ka : ∀ i : Fin g, (f i).1 ∈ K := fun i => hk (.inl (.inl i))
    have kb : ∀ i : Fin g, (f i).2 ∈ K := fun i => hk (.inl (.inr (.inl i)))
    have ky : ∀ i : Fin s, y i.castSucc ∈ K := fun i => hk (.inl (.inr (.inr i)))
    refine (h4 K).2 ⟨fun i => ⟨ka i, kb i⟩, fun j => ?_, fun i => hk (.inr i)⟩
    refine Fin.lastCases ?_ ky j
    rw [List.ofFn_succ', List.prod_concat, ← mul_assoc] at h2
    rw [eq_inv_of_mul_eq_one_right h2]
    refine K.inv_mem (K.mul_mem (K.list_prod_mem ?_) (K.list_prod_mem ?_))
    · exact List.forall_mem_ofFn_iff.2 fun i =>
        K.mul_mem (K.mul_mem (K.mul_mem (ka i) (kb i)) (K.inv_mem (ka i))) (K.inv_mem (kb i))
    · exact List.forall_mem_ofFn_iff.2 ky

end AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
