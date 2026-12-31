import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProPQuotientSignature.OpenSubgroupCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

theorem as_hom {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} {U : Subgroup F} {l : F → ZMod m}
    (h : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) : ∃ t : U →* Multiplicative (ZMod m), ∀ u : U, t u = Multiplicative.ofAdd (l u) :=
  ⟨MonoidHom.mk' (fun u => Multiplicative.ofAdd (l u)) fun a b => by
    rw [Subgroup.coe_mul, h.2 _ a.2 _ b.2, ofAdd_add], fun _ => rfl⟩

theorem as_ev_map {G H α : Type} [Group G] [CommGroup H] (t : G →* H) (e : α → G) (l : List (α × Bool)) :
    t (ev e l) = (l.map fun a => cond a.2 (t (e a.1)) (t (e a.1))⁻¹).prod := by
  unfold ev
  rw [FreeGroup.lift_mk, map_list_prod, List.map_map]
  congr 2
  funext a
  rcases a with ⟨a, _ | _⟩ <;> simp

theorem as_quad_uniq {α : Type} {s : ℕ} {w : Fin s → List (α × Bool)} (h : Quad w) {j j' : Fin s} {a : α × Bool}
    (h1 : a ∈ w j) (h2 : a ∈ w j') : j = j' := by
  by_contra hne
  have := (List.nodup_flatten.1 h.1).2
  rw [List.pairwise_ofFn] at this
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact this h3 h1 h2
  · exact this h3 h2 h1

theorem as_con (hV : Val_Cut) : Con_Cut := by
  intro F _ _ _ _ _ _ g n α β x U n1 cb tb κ s w hP hU hL hQ hC J ⟨j0, hj0⟩ hJ
  classical
  by_contra hno
  push Not at hno
  obtain ⟨j1, hj1⟩ : ∃ j1, j1 ∉ J := by
    by_contra h
    push Not at h
    exact hJ (Finset.eq_univ_of_forall h)
  obtain ⟨l, l1, l2⟩ := (hV F g n α β x U n1 cb tb 2 (Pi.single j0 1 - Pi.single j1 1) two_pos hP hU hL).2 (by
    simp [Finset.sum_sub_distrib])
  obtain ⟨t, ht⟩ := as_hom l1
  have e1 : ∀ b, t (ev s (w b)) = Multiplicative.ofAdd ((Pi.single j0 1 - Pi.single j1 1 : Fin n1 → ZMod 2) b) :=
    fun b => by
    obtain ⟨u, hu⟩ := hC b
    have : ev s (w b) = u * ⟨_, Malnormality.cu_mem_of_isOpen hU (tb b) (x (cb b))⟩ * u⁻¹ := Subtype.ext hu
    rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm, ht, l2]
  let f : κ × Bool → Multiplicative (ZMod 2) := fun a => cond a.2 (t (s a.1)) (t (s a.1))⁻¹
  have nd : ∀ b, (w b).Nodup := fun b => (List.nodup_flatten.1 hQ.1).1 _ (List.mem_ofFn.2 ⟨b, rfl⟩)
  have e2 : ∏ b ∈ J, t (ev s (w b)) = ∏ a ∈ J.biUnion fun b => (w b).toFinset, f a := by
    rw [Finset.prod_biUnion fun b _ b' _ hb => Finset.disjoint_left.2 fun a h1 h2 =>
      hb (as_quad_uniq hQ (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h2))]
    exact Finset.prod_congr rfl fun b _ => by rw [as_ev_map, List.prod_toFinset _ (nd b)]
  have e3 : ∏ a ∈ J.biUnion fun b => (w b).toFinset, f a = 1 := by
    refine Finset.prod_involution (fun a _ => (a.1, !a.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, _ | _⟩ - <;> simp [f]
    · rintro ⟨a, _ | _⟩ - - <;> simp
    · rintro ⟨a, b⟩ ha
      simp only [Finset.mem_biUnion, List.mem_toFinset] at ha ⊢
      obtain ⟨j, hj, h1⟩ := ha
      obtain ⟨j', h2⟩ := hQ.2 j a b h1
      exact ⟨j', by by_contra h3; exact hno j hj j' h3 a b h1 h2, h2⟩
    · rintro ⟨a, b⟩ -
      simp
  rw [e3, Finset.prod_congr rfl fun b _ => e1 b, ← ofAdd_sum, ofAdd_eq_one] at e2
  simp [Finset.sum_sub_distrib, Finset.sum_pi_single', hj0, hj1] at e2

theorem as_zero (hV : Val_Cut) : Zero_Cut := by
  intro F _ _ _ _ _ _ g n α β x U s cb tb g1 r a b y z hP hU hL hC hr hF
  classical
  by_contra hne
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  obtain ⟨κ, ⟨k1, k2⟩, -⟩ := hF (Multiplicative (ZMod 2)) (Sum.elim (fun _ => 1) fun _ => Multiplicative.ofAdd 1)
  have ka : ∀ i, κ (a i) = 1 := fun i => k2 (Sum.inl (Sum.inl i)) (Finset.mem_univ _)
  have kb : ∀ i, κ (b i) = 1 := fun i => k2 (Sum.inl (Sum.inr (Sum.inl i))) (Finset.mem_univ _)
  have kc : ∀ i : Fin s, κ (y i.castSucc) = 1 := fun i => k2 (Sum.inl (Sum.inr (Sum.inr i))) (Finset.mem_univ _)
  have kz : κ (z 0) = Multiplicative.ofAdd 1 := k2 (Sum.inr 0) (Finset.mem_univ _)
  have ky : ∀ i, κ (y i) = 1 := fun i => Fin.lastCases (by
    have := congrArg κ hr
    simpa [rel, List.ofFn_succ', map_list_prod, List.map_ofFn, Function.comp_def, ka, kb, kc, -List.ofFn_succ]
      using this) kc i
  choose u hu using hC
  have ey : ∀ j, cu U ((u j : F) * tb j) (x (cb j)) = y j := fun j => by
    rw [hu, ProPQuotientSignature.cu_mul_eq_conj (U := U)]
    intro i
    refine ⟨fun h => ?_, fun h => U.mul_mem (U.mul_mem (u j).2 h) (U.inv_mem (u j).2)⟩
    simpa [mul_assoc] using U.mul_mem (U.mul_mem (U.inv_mem (u j).2) h) (u j).2
  have h0 : ∀ j, κ ⟨_, Malnormality.cu_mem_of_isOpen hU ((u j : F) * tb j) (x (cb j))⟩ = 1 := fun j => by
    rw [← ky j]
    exact congrArg κ (Subtype.ext (ey j))
  let e := (Fintype.equivFin (Fin (s + 1) × ZMod 2)).symm
  obtain ⟨t1, t2, t3⟩ := ProPQuotientSignature.cuspElement_quotientKernel_eq_conj hU (ProPQuotientSignature.listsCuspDoubleCosets_mul_left hL u) κ k1 (z 0) kz h0 e
  let v : Fin (s + 1) × ZMod 2 → ZMod 2 := fun c => if c.1 = 0 then 1 else 0
  obtain ⟨l, l1, l2⟩ := (hV F g n α β x (QuotientKernel κ) _ _ _ 2 (fun i => v (e i)) two_pos hP t1 t2).2 (by
    rw [Equiv.sum_comp e v, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [v]
    split_ifs
    · decide
    · decide)
  obtain ⟨t, ht⟩ := as_hom l1
  let a' : Fin g1 → QuotientKernel κ := fun i => ⟨a i, (Malnormality.coe_mem_quotientKernel_iff _).2 (ka i)⟩
  let b' : Fin g1 → QuotientKernel κ := fun i => ⟨b i, (Malnormality.coe_mem_quotientKernel_iff _).2 (kb i)⟩
  let y' : Fin (s + 1) → QuotientKernel κ := fun i => ⟨y i, (Malnormality.coe_mem_quotientKernel_iff _).2 (ky i)⟩
  have r1 : rel a' b' y' = 1 := Subtype.ext (by
    have h1 := ProLQuotients.gr_map_rel (QuotientKernel κ).subtype a' b' y'
    have h2 := ProLQuotients.gr_map_rel U.subtype a b y
    rw [hr] at h2
    exact h1.trans h2.symm)
  have r2 : ∀ j, t (y' j) = Multiplicative.ofAdd (v (j, 0)) := fun j => by
    have := l2 (e.symm (j, 0))
    simp only [Equiv.apply_symm_apply] at this
    rw [t3, ey] at this
    rw [ht, ← this]
    simp [y']
  have r3 := congrArg t r1
  rw [ProLQuotients.gr_map_rel, map_one, rel, List.prod_ofFn, List.prod_ofFn] at r3
  simp only [r2, mul_inv_cancel_comm, mul_inv_cancel, Finset.prod_const_one, one_mul] at r3
  rw [← ofAdd_sum, ofAdd_eq_one] at r3
  simp [v] at r3

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
