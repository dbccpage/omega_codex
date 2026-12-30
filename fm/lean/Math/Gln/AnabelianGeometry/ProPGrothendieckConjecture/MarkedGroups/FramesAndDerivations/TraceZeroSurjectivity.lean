import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
variable {G : Type} [Group G]
theorem cocycle_list_prod_eq_sum_prefix {m : ℕ} (c : Fin m → G) : ∃ q : Fin m → G, (∀ (H : Subgroup G) i, (∀ j < i, c j ∈ H) → q i ∈ H) ∧ ∀ (V : Type) [AddCommGroup V] (φ : G →* AddMonoid.End V) (r : G → V),
    (∀ s t, r (s * t) = r s + φ s (r t)) → r (List.ofFn c).prod = ∑ i, φ (q i) (r (c i)) := by
  induction m with
  | zero => exact ⟨c, fun _ i => i.elim0, fun V _ φ r d => by simpa using d 1 1⟩
  | succ m ih =>
    obtain ⟨q, a, b⟩ := ih fun i => c i.succ
    refine ⟨Fin.cons 1 fun i => c 0 * q i, fun H => Fin.cases (fun _ => H.one_mem) fun i h => H.mul_mem (h 0 i.succ_pos) (a H i fun j l => h _ (Fin.succ_lt_succ_iff.2 l)), fun V _ φ r d => ?_⟩
    rw [List.ofFn_succ, List.prod_cons, d, b V φ r d, Fin.sum_univ_succ]
    simp [map_sum]
theorem cocycle_first_loop_eq_zero_iff_sum_key {g k : ℕ} (a : HandleIndex g → G) (x₀ : G) (x ζ y : Fin k → G) (w : (List.ofFn fun i => a (.inl i) * a (.inr i) * (a (.inl i))⁻¹ * (a (.inr i))⁻¹).prod * (x₀ * (List.ofFn y).prod) = 1)
    (hy : ∀ c, ζ c * x c = y c * ζ c) : ∃ u v : HandleIndex g ⊕ Fin k → G, (∀ H : Subgroup G, (∀ i, v i * (u i)⁻¹ ∈ H) → ∀ i, Sum.elim a y i ∈ H) ∧
    ∀ (V : Type) [AddCommGroup V] (φ : G →* AddMonoid.End V) (r : G → V), (∀ s t, r (s * t) = r s + φ s (r t)) → (∀ c, r (x c) = 0) →
      (r x₀ = 0 ↔ ∑ i, (φ (u i) (r (Sum.elim a ζ i)) - φ (v i) (r (Sum.elim a ζ i))) = 0) := by
  obtain ⟨p, p1, p2⟩ := cocycle_list_prod_eq_sum_prefix y
  obtain ⟨q, q1, q2⟩ := cocycle_list_prod_eq_sum_prefix fun i => a (.inl i) * a (.inr i) * (a (.inl i))⁻¹ * (a (.inr i))⁻¹
  rw [mul_eq_one_comm, mul_assoc] at w
  refine ⟨Sum.elim (Sum.elim (fun i => (List.ofFn y).prod * q i) fun i => (List.ofFn y).prod * q i * a (.inl i)) p, Sum.elim (Sum.elim (fun i => (List.ofFn y).prod * q i * (a (.inl i) * a (.inr i) * (a (.inl i))⁻¹))
    fun i => (List.ofFn y).prod * q i * (a (.inl i) * a (.inr i) * (a (.inl i))⁻¹ * (a (.inr i))⁻¹)) fun c => p c * y c, fun H h => ?_, fun V _ φ r d h => ?_⟩
  · have cj {s t} (e : s ∈ H) (f : s * t * s⁻¹ ∈ H) : t ∈ H := by simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem e) f) e
    have k1 (c) : y c ∈ H := by
      induction c using WellFoundedLT.induction with | _ c ih => exact cj (p1 H c ih) (h (.inr c))
    have k2 (i) : a (.inl i) ∈ H ∧ a (.inr i) ∈ H := by
      induction i using WellFoundedLT.induction with | _ i ih => ?_
      have e := H.mul_mem (H.list_prod_mem (List.forall_mem_ofFn_iff.2 k1)) (q1 H i fun j l => H.mul_mem (H.mul_mem (H.mul_mem (ih j l).1 (ih j l).2) (H.inv_mem (ih j l).1)) (H.inv_mem (ih j l).2))
      have e1 := cj e (h (.inl (.inl i)))
      have e2 : a (.inl i) * a (.inr i) * (a (.inl i))⁻¹ * (a (.inr i))⁻¹ * (a (.inl i))⁻¹ ∈ H := cj e (by simpa [mul_assoc] using h (.inl (.inr i)))
      have e3 : a (.inl i) ∈ H := by simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem e1) e2) e1
      exact ⟨e3, cj e3 e1⟩
    rintro ((i | i) | c)
    exacts [(k2 i).1, (k2 i).2, k1 c]
  have r1 : r 1 = 0 := by simpa using d 1 1
  have ri (s t) : r (s * t⁻¹) = r s - φ (s * t⁻¹) (r t) := by rw [eq_sub_iff_add_eq, ← d, inv_mul_cancel_right]
  have ry (c) : r (y c) = r (ζ c) - φ (y c) (r (ζ c)) := by rw [eq_sub_iff_add_eq, ← d, ← hy, d, h, map_zero, add_zero]
  have e := d x₀⁻¹ x₀
  rw [inv_mul_cancel, r1, eq_comm, add_eq_zero_iff_eq_neg] at e
  have e' : r x₀ = 0 ↔ r x₀⁻¹ = 0 := ⟨fun f => by simp [e, f], fun f => by simpa [r1, f] using (d x₀ x₀⁻¹).symm⟩
  rw [e', inv_eq_of_mul_eq_one_right w, d, p2 V φ r d, q2 V φ r d, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib, add_comm]
  refine Eq.congr_left (congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_))
  · rw [ri, ri, d]
    simp only [Sum.elim_inl, Sum.elim_inr, map_mul φ _ (q i), map_mul φ (_ * q i), map_sub, map_add, AddMonoid.End.coe_mul, Function.comp]
    abel
  · simp [ry]
variable {A n ι : Type} [CommRing A] [Fintype n] [DecidableEq n] [Fintype ι] (ρ : G →* Matrix n n A) (u v : ι → G)
def conjAddAction : G →* AddMonoid.End (Matrix n n A) where
  toFun q := (AddMonoidHom.mulRight (ρ q⁻¹)).comp (AddMonoidHom.mulLeft (ρ q))
  map_one' := AddMonoidHom.ext fun Y => show ρ 1 * Y * ρ 1⁻¹ = Y by simp
  map_mul' s t := AddMonoidHom.ext fun Y => show ρ (s * t) * Y * ρ (s * t)⁻¹ = ρ s * (ρ t * Y * ρ t⁻¹) * ρ s⁻¹ by simp [mul_assoc]
def conjDifferenceSum (ξ : ι → Matrix n n A) : Matrix n n A := ∑ i, (ρ (u i) * ξ i * ρ (u i)⁻¹ - ρ (v i) * ξ i * ρ (v i)⁻¹)
theorem derivation_mul_inv_cocycle {D : G → Matrix n n A} (d : ∀ s t, D (s * t) = D s * ρ t + ρ s * D t) (s t) : D (s * t) * ρ (s * t)⁻¹ = D s * ρ s⁻¹ + conjAddAction ρ s (D t * ρ t⁻¹) := by
  rw [d, add_mul, mul_assoc, ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, map_mul, ← mul_assoc, mul_assoc (ρ s)]; rfl
theorem isLinearMap_conjDifferenceSum : IsLinearMap A (conjDifferenceSum ρ u v) :=
  ⟨fun x y => by simp only [conjDifferenceSum, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun i _ => by noncomm_ring, fun s x => by simp [conjDifferenceSum, Finset.smul_sum, smul_sub]⟩
theorem trace_conjDifferenceSum (ξ) : (conjDifferenceSum ρ u v ξ).trace = 0 := by
  have k (q Y) : (ρ q * Y * ρ q⁻¹).trace = Y.trace := by rw [trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp [conjDifferenceSum, trace_sum, k]
theorem conjDifferenceSum_map {B : Type} [CommRing B] (φ : A →+* B) (ρ' : G →* Matrix n n B) (h : ∀ q, (ρ q).map φ = ρ' q) (ξ : ι → Matrix n n A) : conjDifferenceSum ρ' u v (fun c => (ξ c).map φ) = (conjDifferenceSum ρ u v ξ).map φ := by
  simp only [conjDifferenceSum, ← h, ← RingHom.mapMatrix_apply, map_sum, map_sub, map_mul]
theorem exists_conjDifferenceSum_eq_of_trace_eq_zero {K : Type} [Field K] (ρ : G →* Matrix n n K) (s : ∀ Z, (∀ i, Z * ρ (v i * (u i)⁻¹) = ρ (v i * (u i)⁻¹) * Z) → ∃ s, Z = scalar n s) (W : Matrix n n K) (w : W.trace = 0) : ∃ ξ, conjDifferenceSum ρ u v ξ = W := by
  classical
  by_contra c
  obtain ⟨f, f1, f2⟩ := (IsLinearMap.mk' _ (isLinearMap_conjDifferenceSum ρ u v)).range.exists_dual_map_eq_bot_of_notMem (x := W) c inferInstance
  have k (i Y) : f (ρ (u i) * Y * ρ (u i)⁻¹) = f (ρ (v i) * Y * ρ (v i)⁻¹) := by
    have : f (conjDifferenceSum ρ u v (Pi.single i Y)) = 0 := (Submodule.eq_bot_iff _).1 f2 _ ⟨_, ⟨_, rfl⟩, rfl⟩
    rwa [conjDifferenceSum, Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same, map_sub, sub_eq_zero] at this
  have t (Y) : f Y = ((of fun i j => f (single j i 1)) * Y).trace := by
    conv_lhs => rw [matrix_eq_sum_single Y]
    rw [trace_mul_comm]
    simp only [map_sum, trace, diag, mul_apply, of_apply, ← smul_eq_mul, ← map_smul, smul_single]
    simp
  obtain ⟨r, e⟩ := s (of fun i j => f (single j i 1)) fun c => ext_iff_trace_mul_right.2 fun Y => by
    have := k c (ρ (u c)⁻¹ * Y * ρ (v c))
    rw [mul_assoc, ← t, mul_assoc, trace_mul_comm, mul_assoc, ← t]
    simpa [← mul_assoc, mul_assoc _ (ρ _) (ρ _), ← map_mul] using this.symm
  exact f1 (by rw [t, e, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, w, smul_zero])
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
