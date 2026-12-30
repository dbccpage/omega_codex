import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Specialization
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module TrivSqZeroExt
open scoped Classical
theorem snd_mem_of_mem_span_of_fst_eq_zero {A C D J E F : Type} [CommRing A] [IsDomain A] [Field D] [CommRing C] (e₀ : A →+* D) (e : A →+* C) (un : ∀ a, e₀ a ≠ 0 → IsUnit (e a)) [AddCommGroup E] [Module A E] [AddCommGroup F] [Module C F] (π : E →ₗ[A] J → A) (v : E →ₛₗ[e] F) (W W' : Submodule A (J → A)) [Module.Finite A W'] (w : LinearMap.range π = W) (l : W ≤ W')
    [Module.Finite A W] (k : finrank A W' ≤ finrank D (vs e₀ W)) (B : Submodule C F) (b : ∀ s, π s = 0 → v s ∈ B) {y} (m : y ∈ span C (Set.range fun s => (e ∘ π s, v s))) (z : y.1 = 0) : y.2 ∈ B := by
  obtain ⟨s, j, n⟩ := fr_ex e₀ W
  choose t o using fun i => w.ge (s i).2
  obtain ⟨c, u, q⟩ : ∃ c : _ → C, ∑ i, c i • e ∘ (s i).1 = y.1 ∧ y.2 - ∑ i, c i • v (t i) ∈ B := by
    clear z
    induction m using span_induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c + d, by simp [add_smul, Finset.sum_add_distrib, a.1, b.1], by convert add_mem a.2 b.2 using 1; simp [add_smul, Finset.sum_add_distrib]; abel⟩
    | smul d _ _ a => exact a.elim fun c a => ⟨d • c, by simp [← a.1, Finset.smul_sum, mul_smul], by convert B.smul_mem d a.2 using 1; simp [smul_sub, Finset.smul_sum, mul_smul]⟩
    | mem _ a =>
      obtain ⟨x, rfl⟩ := a
      have li := linearIndependent_of_minor_ne_zero₂ (s := fun i => (s i).1) (j := j) fun z => n (by rw [z, map_zero])
      obtain ⟨a, a0, m⟩ := exists_smul_mem_of_le_of_finrank_le (S := span A (Set.range fun i => (s i).1)) (span_le.2 (Set.range_subset_iff.2 fun i => l (s i).2)) (by rwa [finrank_span_eq_card li, Fintype.card_fin]) (l (w.le ⟨x, rfl⟩))
      obtain ⟨d, m⟩ := (mem_span_range_iff_exists_fun A).1 m
      generalize hM : (of fun a b => (s b).1 (j a)) = M at n
      have y : a • M.adjugate *ᵥ (π x ∘ j) = M.det • d := by
        rw [← mulVec_smul, show a • π x ∘ j = M *ᵥ d from funext fun i => (congrFun m _).symm.trans (by simp [← hM, mulVec, dotProduct, mul_comm]), mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      have z : π (M.det • x - ∑ i, (M.adjugate *ᵥ (π x ∘ j)) i • t i) = 0 := smul_right_injective _ a0 (by
        simp only [map_sub, map_sum, map_smul, o, smul_sub, Finset.smul_sum, smul_smul a, show ∀ i, a * _ = M.det * d i from congrFun y, mul_comm a, mul_smul, ← m, smul_zero, sub_self])
      obtain ⟨ι, n⟩ := (un _ n).exists_left_inv
      refine ⟨fun i => ι * e ((M.adjugate *ᵥ (π x ∘ j)) i), funext fun i => ?_, ?_⟩
      · have := congrArg e (congrFun z i)
        simp [o, sub_eq_zero] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        rw [← mul_assoc, n, one_mul]
      convert B.smul_mem ι (b _ z) using 1
      simp [map_smulₛₗ, smul_sub, Finset.smul_sum, smul_smul, n]
  simpa [Fintype.linearIndependent_iff.1 (LinearIndependent.of_comp (v := fun i => e ∘ (s i).1) (LinearMap.funLeft C C j) (linearIndependent_cols_of_isUnit (A := e.mapMatrix (of fun a b => (s b).1 (j a))) ((isUnit_iff_isUnit_det _).2 ((un _ n).imp fun _ h => h.trans (RingHom.map_det e _))))) c (u.trans z)] using q
section
variable {A ι : Type} [CommRing A] (D D' : Finset ι)
def tr : (D → A) →ₗ[A] D' → A := .pi fun T => if h : T.1 ∈ D then .proj ⟨T, h⟩ else 0
theorem tr_a (a : D → A) (T) : tr D D' a T = if h : T.1 ∈ D then a ⟨T, h⟩ else 0 := by rw [tr, LinearMap.pi_apply]; split_ifs <;> rfl
theorem tr_mv (m : Matrix ι ι A) (h : ∀ T ∈ D', ∀ J ∈ D, (T ∈ D ↔ J ∈ D') ∨ m T J = 0) (a : D → A) : tr D D' (m.submatrix (↑) (↑) *ᵥ a) = m.submatrix (↑) (↑) *ᵥ tr D D' a := funext fun T => by
  have q : ∑ J : D', m T J * tr D D' a J = ∑ J : D, if J.1 ∈ D' then m T J * a J else 0 := by
    simp only [tr_a]
    rw [Finset.sum_coe_sort D' fun J => m T J * if h : J ∈ D then a ⟨J, h⟩ else 0, ← Finset.sum_subset (Finset.inter_subset_right (s₁ := D)) fun J u v => by rw [dif_neg fun w => v (Finset.mem_inter_of_mem w u), mul_zero],
      ← Finset.sum_ite_mem, ← Finset.sum_coe_sort D]
    simp
  refine .trans ?_ q.symm
  rw [tr_a]; split_ifs with u
  · exact Finset.sum_congr rfl fun J _ => (h _ T.2 _ J.2).elim (fun v => (if_pos (v.1 u)).symm) fun v => by simp [v]
  exact (Finset.sum_eq_zero fun J _ => (h _ T.2 _ J.2).elim (fun v => if_neg fun w => u (v.2 w)) fun v => by simp [v]).symm
end
section
variable {A U I : Type} [CommRing A] {χ g : I → U → A} {D D' : Finset (Finset I)}
theorem truncation_mulVec_comm (h : ∀ T ∈ D', ∀ J ∈ D, J ⊆ T → (T ∈ D ↔ J ∈ D') ∨ ∃ i ∈ T \ J, g i = 0) (x a) : tr D D' (mt χ g D x *ᵥ a) = mt χ g D' x *ᵥ tr D D' a :=
  tr_mv D D' (of fun T J => if J ⊆ T then (∏ i ∈ J, χ i x) * ∏ i ∈ T \ J, g i x else 0) (fun T u J v => (em (J ⊆ T)).elim (fun w => (h T u J v w).imp_right fun ⟨i, a, b⟩ => by simp [Finset.prod_eq_zero (f := (g · x)) a (congrFun b x)]) fun w => .inr (if_neg w)) a
theorem mt_map_ringHom {C : Type} [CommRing C] (e : A →+* C) (x) : (mt χ g D x).map e = mt (e ∘ χ ·) (e ∘ g ·) D x := by ext; simp [mt, apply_ite e]
theorem mt_congr₂ {χ' g'} (h : ∀ T ∈ D, (∀ i ∈ T, χ i = χ' i) ∧ ∀ J ∈ D, ∀ i ∈ T \ J, g i = g' i) : mt χ g D = mt χ' g' D := by
  ext x T J; exact if_congr .rfl (congrArg₂ _ (Finset.prod_congr rfl fun i m => congrFun ((h _ J.2).1 i m) x) (Finset.prod_congr rfl fun i m => congrFun ((h _ T.2).2 _ J.2 i m) x)) rfl
theorem mt_triangular (h : ∅ ∉ D) : Tri (·.1.card - 1) (mt χ g D) := fun x T J n l => if_neg fun s => by
  have := Finset.card_lt_card (ssubset_of_subset_of_ne s fun e => n (Subtype.ext e))
  have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun e : J.1 = ∅ => h (e ▸ J.2))
  dsimp only at l; omega
variable [Group U] [TopologicalSpace U] [TopologicalSpace A] [IsTopologicalRing A] {χ : I → U →* A}
omit [TopologicalSpace U] [TopologicalSpace A] [IsTopologicalRing A] in
theorem mt_diagonal (x) (T : D) : mt (χ ·) g D x T T = (∏ i ∈ T.1, χ i) x := by simp [mt]
theorem prod_cocycles_mul_eq_sum_Icc (z : ∀ i, g i ∈ ContinuousTwistedCocycles (χ i)) (x y) {T J : Finset I} (s : J ⊆ T) : (∏ i ∈ J, χ i x) * ∏ i ∈ T \ J, g i (x * y) = ∑ K ∈ Finset.Icc J T, ((∏ i ∈ K, χ i x) * ∏ i ∈ T \ K, g i x) * ∏ i ∈ K \ J, g i y := by
  rw [Finset.Icc_eq_image_powerset s, Finset.sum_image fun a u b v e => by rw [← Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right (Finset.mem_powerset.1 u) Finset.disjoint_sdiff), e,
    Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right (Finset.mem_powerset.1 v) Finset.disjoint_sdiff)], Finset.prod_congr rfl fun i _ => ((mem_continuousTwistedCocycles_iff₂.1 (z i)).2 x y).trans (add_comm ..), Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K u => ?_
  have d := Finset.disjoint_of_subset_right (Finset.mem_powerset.1 u) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_cancel_left d, Finset.prod_union d, Finset.prod_mul_distrib, sdiff_sdiff_left, Finset.sup_eq_union]; ring
theorem Rp_mt_of_cocycles (c : ∀ i, Continuous (χ i)) (z : ∀ i, g i ∈ ContinuousTwistedCocycles (χ i)) (h : ∀ J ∈ D, ∀ T ∈ D, Finset.Icc J T ⊆ D) : IsContinuousMatrixAction (mt (χ ·) g D) := by
  refine ⟨continuous_matrix fun T J => .if_const _ ((continuous_finsetProd _ fun i _ => c i).mul (continuous_finsetProd _ fun i _ => (mem_continuousTwistedCocycles_iff₂.1 (z i)).1)) continuous_const, Matrix.ext fun T J => ?_, fun x y => Matrix.ext fun T J => ?_⟩
  · have : ∀ i, g i 1 = 0 := fun i => by simpa using (mem_continuousTwistedCocycles_iff₂.1 (z i)).2 1 1
    simp [mt, this, one_apply, zero_pow_eq, ← ite_and, ← le_antisymm_iff, eq_comm (a := T)]
  rw [mul_apply]; simp only [mt, of_apply]
  rw [Finset.sum_coe_sort D fun K => (if K ⊆ T.1 then (∏ i ∈ K, χ i x) * ∏ i ∈ T.1 \ K, g i x else 0) * if J.1 ⊆ K then (∏ i ∈ J.1, χ i y) * ∏ i ∈ K \ J.1, g i y else 0,
    ← Finset.sum_subset (h _ J.2 _ T.2) fun K _ n => (not_and_or.1 (fun e => n (Finset.mem_Icc.2 e))).elim (by simp [·]) (by simp [·])]
  split_ifs with s
  · simp only [map_mul, Finset.prod_mul_distrib]
    rw [mul_right_comm, prod_cocycles_mul_eq_sum_Icc z x y s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun K u => by rw [if_pos (Finset.mem_Icc.1 u).2, if_pos (Finset.mem_Icc.1 u).1]; ring
  rw [Finset.Icc_eq_empty s]; rfl
end
variable {p : ℕ} [Fact p.Prime] {U O S : Type} [Group U] [TopologicalSpace U] [Group O] [TopologicalSpace O] [Fintype S] {r : S → ℕ} {o : S} {N N' : Set (U → U)} {ρ : U → Matrix S S ℂ_[p]} {Y : Submodule ℂ_[p] (U → ℂ_[p])}
theorem cocycleTransfer_le {ψ χ : Pt p U} (h : HasNoInvariantMap N ψ χ Y) (l : LiesInSpanOnPointSum N N' ![ψ, χ]) (s : TwistedCoboundaries ψ ≤ Y) (z : Y ≤ ContinuousTwistedCocycles ψ) (c : TwistedCoboundaries χ ≤ ContinuousTwistedCocycles χ) (f : ∀ k ∈ N, ψ ∘ k = ψ ∧ χ ∘ k = χ) : HasNoInvariantMap N' ψ χ Y := fun Γ a b w m => by
  refine h (Γ ⊔ (TwistedCoboundaries ψ).prod (TwistedCoboundaries χ)) (fun c m => (a c m).imp fun _ => mem_sup_left) (fun w m => ?_) w (mem_sup_left m)
  rw [mem_sup] at m; obtain ⟨w, m, v, n, rfl⟩ := m
  refine ⟨add_mem (b w m).1 (s n.1), add_mem (b w m).2.1 (c n.2), fun u => add_mem ((b w m).2.2.1 ((Submodule.add_mem_iff_left _ n.1).1 u)) n.2, fun k u => add_mem (a := (w.1 ∘ k, w.2 ∘ k)) (b := (v.1 ∘ k, v.2 ∘ k)) ?_
    (mem_sup_right ⟨mem_coboundaries_iff_exists_mul_sub_one.2 ((mem_coboundaries_iff_exists_mul_sub_one.1 n.1).imp fun _ e y => congrFun (f k u).1 y ▸ e _), mem_coboundaries_iff_exists_mul_sub_one.2 ((mem_coboundaries_iff_exists_mul_sub_one.1 n.2).imp fun _ e y => congrFun (f k u).2 y ▸ e _)⟩)⟩
  obtain ⟨β, e, q⟩ := l k u
  exact mem_sup.2 ⟨_, sum_mem fun k u => Γ.smul_mem (β k) ((b w m).2.2.2 k (e u)), (_, _), ⟨q 0 _ (z (b w m).1), q 1 _ (b w m).2.1⟩, Prod.ext (by simp [Prod.fst_sum, Finsupp.sum]) (by simp [Prod.snd_sum, Finsupp.sum])⟩
theorem isInvariantSectionGraph_of_normal {θ : S → Pt p U} (t : Tri r ρ) (d : ∀ x T, ρ x T T = θ T x) (n : ∀ T, θ T ≠ 1) (h : ∀ T ≠ o, HasNoInvariantMap N' (θ o) (θ T) Y) (z : r o = 0) (l : N' ⊆ N) (f : ∀ k ∈ N, ρ ∘ k = ρ ∧ (∀ b ∈ MatrixCocycles₃ ρ, b ∘ k ∈ MatrixCocycles₃ ρ) ∧ (∀ c ∈ Y, c ∘ k ∈ Y) ∧
    (∃ k' ∈ N, k ∘ k' = id ∧ k' ∘ k = id) ∧ ∀ u ∈ N', ∃ u' ∈ N', k ∘ u = u' ∘ k) {M} (m : IsInvariantSectionGraph ρ N' o Y M) : IsInvariantSectionGraph ρ N o Y M := by
  refine ⟨m.1, m.2.1, m.2.2.1, fun b u => ⟨(m.2.2.2 b u).1, fun k v => isInvariantSectionGraph_le t d n h z (fun k u => (f k (l u)).1) (M := M.map (.funLeft _ _ k)) ?_ m ⟨b, u, rfl⟩⟩⟩
  obtain ⟨f1, f2, f3, ⟨k', v', e, e'⟩, f4⟩ := f k v
  refine ⟨fun b u => ⟨b ∘ k', m.1 ((f k' v').1 ▸ precomp_mem_matrixCoboundaries k' u), congrArg (b ∘ ·) e'⟩, map_le_iff_le_comap.2 fun b u => f2 b (m.2.1 u), fun c => ⟨fun u => ((m.2.2.1 _).1 ((f k' v').2.2.1 c u)).elim fun b w =>
    ⟨_, ⟨b, w.1, rfl⟩, (congrArg (· ∘ k) w.2).trans (congrArg (c ∘ ·) e')⟩, by rintro ⟨_, ⟨b, u, rfl⟩, rfl⟩; exact f3 _ ((m.2.2.1 _).2 ⟨b, u, rfl⟩)⟩, ?_⟩
  rintro _ ⟨b, u, rfl⟩
  exact ⟨fun w => f1 ▸ precomp_mem_matrixCoboundaries k ((m.2.2.2 b u).1 ((congrArg ((b · o) ∘ ·) e).symm.trans (congrArg (· ∘ k') w))), fun a w => (f4 a w).elim fun a' w => ⟨b ∘ a', (m.2.2.2 b u).2 a' w.1, congrArg (b ∘ ·) w.2.symm⟩⟩
theorem transfer_coboundaries_and_Ms {j : O →* U} {ψ : Pt p U} (h : IsContinuousMatrixAction ρ) (t : Tri r ρ) (z : r o = 0) (d : ∀ x, ρ x o o = ψ x) (s : TwistedCoboundaries ψ ≤ Y) {τ : (O → S → ℂ_[p]) →ₗ[ℂ_[p]] U → S → ℂ_[p]} (a : ∀ b ∈ MatrixCocycles₃ ρ, τ (b ∘ j) - b ∈ MatrixCoboundaries₂ ρ) (L : Submodule ℂ_[p] (O → S → ℂ_[p]))
    (e : ∀ b ∈ L, ∀ c ∈ Y, (b · o) = c ∘ j → (τ b · o) - c ∈ TwistedCoboundaries ψ) (on : ∀ c ∈ Y, ∃ b ∈ L, (b · o) = c ∘ j) (l : ∀ b ∈ L, τ b ∈ MatrixCocycles₃ ρ ∧ (∃ c ∈ Y, (b · o) = c ∘ j ∧ (c ∈ TwistedCoboundaries ψ → b ∈ MatrixCoboundaries₂ (ρ ∘ j))) ∧ ∀ k ∈ N, ∃ b' ∈ L, τ b' - τ b ∘ k ∈ MatrixCoboundaries₂ ρ)
    (f : ∀ k ∈ N, ρ ∘ k = ρ) : (∀ b ∈ MatrixCoboundaries₂ (ρ ∘ j), τ b ∈ MatrixCoboundaries₂ ρ) ∧ IsInvariantSectionGraph ρ N o Y (L.map τ ⊔ MatrixCoboundaries₂ ρ) := by
  have bo := fun {c} => mem_coboundaries_iff_entry_matrixCoboundary t z d (c := c)
  have q : ∀ b ∈ MatrixCoboundaries₂ (ρ ∘ j), τ b ∈ MatrixCoboundaries₂ ρ := by rintro _ ⟨b, rfl⟩; exact (sub_mem_iff_left (MatrixCoboundaries₂ ρ) ⟨b, rfl⟩).1 (a _ (h.bo ⟨b, rfl⟩))
  refine ⟨q, le_sup_right, sup_le (map_le_iff_le_comap.2 fun b m => (l b m).1) h.bo, fun c => ⟨fun m => (on c m).elim fun b u => (bo.1 (e b u.1 c m u.2)).elim fun v w =>
    ⟨τ b - v, sub_mem (mem_sup_left ⟨b, u.1, rfl⟩) (mem_sup_right w.1), (congrArg ((τ b · o) - ·) w.2).trans (sub_sub_cancel ..)⟩, fun ⟨b, m, u⟩ => ?_⟩, fun b m => ?_⟩ <;> rw [mem_sup] at m <;> obtain ⟨_, ⟨b, m, rfl⟩, v, w, rfl⟩ := m <;>
    obtain ⟨-, ⟨c, c1, c2, c3⟩, y⟩ := l b m
  · exact u ▸ add_mem ((sub_mem_iff_left _ c1).1 (s (e b m c c1 c2))) (s (bo.2 ⟨v, w, rfl⟩))
  exact ⟨fun u => add_mem (q b (c3 ((sub_mem_iff_right _ ((Submodule.add_mem_iff_left _ (bo.2 ⟨v, w, rfl⟩)).1 (u.symm ▸ zero_mem (TwistedCoboundaries ψ) :))).1 (e b m c c1 c2)))) w,
    fun k u => (y k u).elim fun b' i => add_mem ((sub_mem_iff_right _ (mem_sup_left (mem_map_of_mem i.1))).1 (mem_sup_right i.2)) (mem_sup_right (f k u ▸ precomp_mem_matrixCoboundaries k w))⟩
end ProPGrothendieck.VirtuallySolubleAction
