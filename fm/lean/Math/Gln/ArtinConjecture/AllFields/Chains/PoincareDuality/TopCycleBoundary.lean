import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.FundamentalCycle
noncomputable section
open Filter Topology Set Metric
namespace ArtinAllFields.Ch.PD.Top
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (map_cob cob_mem cob_map)
variable {Γ V M : Type} [Group Γ] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} [MulAction Γ X] {B K : Set X}
  {D n : ℕ} {η : List X → ℤ} {F : List X → List X →₀ ℤ} {x : List X → M}

theorem bdry_push : bdry x = push (cob dl) x := funext fun r => finsum_congr fun u => by
  dsimp only; rw [cob_at]; congr 2; ext t; by_cases e : t = r <;> simp [dl, e]

theorem fin_push (h : IsProper Γ X) (e : Eqv Γ F) (c : IsCompact K) : Cof Γ x → {s | x s ≠ 0 ∧ ∃ r, F s r ≠ 0 ∧ ∃ p ∈ K, p ∈ hull r}.Finite := by
  rintro ⟨T, cof⟩
  refine ((h.proper _ (c.union (T.isCompact_biUnion fun t _ => (F t).support.isCompact_biUnion fun r _ => cpt_hull h.convex r))).image2
    (fun (γ : Γ) (r : List X) => r.map (γ⁻¹ • ·)) T.finite_toSet).subset ?_
  rintro s ⟨k, r, f, p, a, b⟩
  obtain ⟨γ, m⟩ := cof s k
  exact ⟨γ, ⟨p, .inl a, .inr (mem_iUnion₂.2 ⟨_, m, mem_iUnion₂.2 ⟨_, Finsupp.mem_support_iff.2 (by rwa [eqv_iff.1 e]), hull_act h.toIsLin γ b⟩⟩)⟩,
    _, m, undo γ s⟩

theorem fin_meet (h : IsProper Γ X) (c : IsCompact K) (cof : Cof Γ x) : {s | x s ≠ 0 ∧ ∃ p ∈ K, p ∈ hull s}.Finite :=
  (fin_push h (F := dl) (fun _ _ => FiniteDomination.map_delta₂.symm) c cof).subset fun s k => ⟨k.1, s, by simp [dl], k.2⟩

theorem push_ne {r} (k : push F x r ≠ 0) : ∃ s, F s r ≠ 0 ∧ x s ≠ 0 :=
  (not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero k)).imp fun _ k => ⟨left_ne_zero_of_smul k, right_ne_zero_of_smul k⟩

theorem cof_push (e : Eqv Γ F) : Cof Γ x → Cof Γ (push F x) := fun ⟨T, cof⟩ => by
  classical
  refine ⟨T.biUnion fun t => (F t).support, fun r k => ?_⟩
  obtain ⟨s, a, b⟩ := push_ne k
  exact (cof s b).imp fun γ m => Finset.mem_biUnion.2 ⟨_, m, Finsupp.mem_support_iff.2 (by rwa [eqv_iff.1 e])⟩

theorem fubini (h : IsProper Γ X) (e : Eqv Γ F) (c : IsCompact K) (u : CochainSupportedOn K η) (cof : Cof Γ x) : pair η (push F x) = pair (fun s => ex η (F s)) x := by
  have f := fin_push h e c cof
  have one (r : List X) : η r • push F x r = ∑ s ∈ f.toFinset, (F s r • η r) • x s := by
    by_cases k : η r = 0
    · simp [k]
    rw [push, pair, finsum_eq_sum_of_support_subset (fun s => F s r • x s) (s := f.toFinset)
      fun s m => f.mem_toFinset.2 ⟨right_ne_zero_of_smul m, r, left_ne_zero_of_smul m, u r k⟩]
    simp only [Finset.smul_sum, smul_smul, smul_eq_mul, mul_comm]
  have sub (s : List X) : Function.support (fun r => (F s r • η r) • x s) ⊆ (F s).support :=
    fun r k => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul (left_ne_zero_of_smul k))
  rw [pair, finsum_congr one, finsum_sum_comm _ _ fun s _ => (Finset.finite_toSet _).subset (sub s), pair,
    finsum_eq_sum_of_support_subset (fun s => ex η (F s) • x s) (s := f.toFinset) fun s k => ?_]
  · exact Finset.sum_congr rfl fun s _ => (finsum_eq_sum_of_support_subset _ (sub s)).trans Finset.sum_smul.symm
  obtain ⟨r, -, m⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun r => F s r • η r) (s := (F s).support) (left_ne_zero_of_smul k)
  exact f.mem_toFinset.2 ⟨right_ne_zero_of_smul k, r, left_ne_zero_of_smul m, u r (right_ne_zero_of_smul m)⟩

variable [FiniteDimensional ℝ V]

theorem off_near (h : IsProper Γ X) (cp : IsCompact B) (cof : Cof Γ x) (off : Off B x) :
    ∃ δ > 0, IsCompact (cthickening δ B) ∧ Off (cthickening δ B) x := by
  have := h.isOpen.locallyCompactSpace
  obtain ⟨ε, e, c⟩ := cp.exists_isCompact_cthickening
  obtain ⟨δ, d, k⟩ := cp.exists_cthickening_subset_open ((fin_meet h c cof).isOpen_biInter fun s _ => (cpt_hull h.convex s).isClosed.isOpen_compl)
    (subset_iInter₂ fun s m p a b => m.1 (off s p a b))
  have le := cthickening_mono (min_le_left ε δ) B
  exact ⟨_, lt_min e d, c.of_isClosed_subset isClosed_cthickening le, fun s p a b => by_contra fun n =>
    mem_iInter₂.1 (k (cthickening_mono (min_le_right ε δ) B a)) s ⟨n, p, le a, b⟩ b⟩

theorem bounds (h : IsProper Γ X) (o : Orient X D) (cp : IsCompact B) {ρ : Representation ℤ Γ M} (ch : IsCh ρ n x) (lt : D < n)
    (cl : Off B (bdry x)) (deg : ∀ p ∈ B, pair (o.θ p) x = 0) : ∃ y, IsCh ρ (n + 1) y ∧ Off B (x - bdry y) := by
  have de : Eqv Γ (cob (dl (I := X))) := fun γ s => by simp only [cob_map, map_cob, FiniteDomination.map_delta₂]
  simp only [bdry_push] at cl ⊢
  obtain ⟨δ, pos, cδ, off⟩ := off_near h cp (cof_push de ch.cof) cl
  obtain ⟨P, H, N, low⟩ := exists_low h o cp pos cδ
  refine ⟨push H x, ⟨fun r k => ?_, fun γ r => ?_, cof_push N.eqv ch.cof⟩, fun r p a b => ?_⟩
  · obtain ⟨s, a, b⟩ := push_ne k
    rw [N.len s r a, ch.len s b]
  · refine (((ρ γ).toAddMonoidHom.map_finsum_of_injective (ρ.apply_bijective γ).1 _).trans ?_).symm
    exact finsum_eq_of_bijective (List.map (γ • ·)) (MulAction.bijective γ).list_map fun s => by
      dsimp only; rw [eqv_iff.1 N.eqv, ch.eqv, map_zsmul]; rfl
  have c := cpt_ball cδ a
  have self : p ∈ closedBall p δ := mem_closedBall_self pos.le
  have up {u : List X} (k : cob dl u r ≠ 0) : p ∈ hull u := hull_le (fun y m => vertex ((face_of k).1 m)) b
  obtain ⟨S, sum⟩ : ∃ S : Finset (List X), ∀ {α}, CochainSupportedOn (closedBall p δ) α → pair α x = ∑ s ∈ S, α s • x s :=
    ⟨(fin_meet h c ch.cof).toFinset, fun u => finsum_eq_sum_of_support_subset _ fun s k =>
      (Finite.mem_toFinset _).2 ⟨right_ne_zero_of_smul k, u s (left_ne_zero_of_smul k)⟩⟩
  have stokes {β} (u : CochainSupportedOn (closedBall p δ) β) : ∑ s ∈ S, cob β s • x s = 0 := by
    have := fubini h de c u ch.cof
    simp only [map_cob, FiniteDomination.extend_delta] at this
    rw [← sum (α := cob β) fun s k => ?_, ← this]
    · exact finsum_eq_zero_of_forall_eq_zero fun s => by_contra fun k =>
        let ⟨q, i, j⟩ := u s (left_ne_zero_of_smul k); right_ne_zero_of_smul k (off s q (closedBall_subset_cthickening a δ i) j)
    by_contra no
    exact k (cob_mem (S := (⊥ : AddSubgroup ℤ)) fun t sub _ => by_contra fun k =>
      no ((u t k).imp fun q m => ⟨m.1, hull_le (fun y m => vertex (sub m)) m.2⟩))
  have top : ∑ s ∈ S, P s r • x s = 0 := by
    by_cases len : r.length = D + 1
    · obtain ⟨β, u, e⟩ := split o c (isConvex_closedBall h.convex _ _) self (N.on a b) (N.closed h.toIsLin (len ▸ low) (.of a b))
      have z := (sum (α := o.θ p) fun s k => (o.supp p s k).imp fun q e => ⟨singleton_subset_iff.2 self e.1, e.2⟩).symm.trans (deg p a)
      simpa only [e, Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, smul_assoc, ← Finset.smul_sum, z, smul_zero, sub_zero] using stokes u
    exact Finset.sum_eq_zero fun s _ => by_contra fun k => by
      have := ch.len s (right_ne_zero_of_smul k); have := N.isOp.len s r (left_ne_zero_of_smul k); have := low s r p a b (left_ne_zero_of_smul k); omega
  have e (s : List X) : ex (cob dl · r) (H s) = bd (H s) r := (FiniteDomination.map_ex (Finsupp.lapply r) _ _).symm
  rw [Pi.sub_apply, push, fubini h N.eqv c (fun u k => ⟨p, self, up k⟩) ch.cof, funext e,
    sum (α := fun s => bd (H s) r) fun s k => let ⟨u, i, j⟩ := ex_ne k; N.onH u p a (up j) s i]
  simp only [N.bd, Finsupp.sub_apply, sub_smul, Finset.sum_sub_distrib, top, cob_at, stokes (N.onH r p a b), sub_zero]
  rw [← sum (α := (dl · r)) fun s k => ⟨p, self, eq_of_kroneckerDelta_ne_zero k ▸ b⟩, pair, finsum_eq_single _ r fun s k => by simp [dl, k]]
  simp [dl]

end ArtinAllFields.Ch.PD.Top
