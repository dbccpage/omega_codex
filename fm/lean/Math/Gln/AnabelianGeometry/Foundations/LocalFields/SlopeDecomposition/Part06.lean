import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part07
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K} {π : K}

private theorem det_mem_subfield_of_entries_mem (k : Subfield K) {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (hG : ∀ i j, G i j ∈ k) :
    G.det ∈ k := by
  rw [Matrix.det_apply']
  exact k.sum_mem fun s _ => k.mul_mem (intCast_mem k _) (k.prod_mem fun i _ => hG _ _)

private theorem mul_entry_mem_subfield₂ (k : Subfield K) {a b c : ℕ} {X : Matrix (Fin a) (Fin b) K} {Y : Matrix (Fin b) (Fin c) K}
    (hX : ∀ i j, X i j ∈ k) (hY : ∀ i j, Y i j ∈ k) (i j) : (X * Y) i j ∈ k := by
  rw [Matrix.mul_apply]
  exact k.sum_mem fun _ _ => k.mul_mem (hX _ _) (hY _ _)

private theorem main [IsUltrametricDist K] [CompleteSpace K] (hs : ∀ x, ‖si x‖ = ‖x‖) (h0 : π ≠ 0)
    (h1 : ‖π‖ < 1) (hp : si π = π) (hv : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) (k : Subfield K)
    (hk : ∀ x, si x ∈ k ↔ x ∈ k) (hc : IsClosed (k : Set K)) (nt : ∃ x ∈ k, 1 < ‖x‖) (N : ℕ)
    (hN : ∀ x ∈ k, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π ^ N‖ ^ n) (n : ℕ) :
    ∀ G : Matrix (Fin n) (Fin n) K, IsUnit G → (∀ i j, G i j ∈ k) → (∀ d, 0 < d → d ≤ n → d ∣ N) →
      hasSlopeDecomposition si π G := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro G uG hG hd
  obtain ⟨s, hs'⟩ : ∃ s : ℤ, ‖G.det‖ = (‖π‖ ^ s) ^ n := by
    rcases n.eq_zero_or_pos with rfl | h
    · exact ⟨0, by simp⟩
    obtain ⟨m, rfl⟩ := hd n h le_rfl
    obtain ⟨z, hz⟩ := hN _ (det_mem_subfield_of_entries_mem k G hG) ((Matrix.isUnit_iff_isUnit_det _).1 uG).ne_zero
    refine ⟨m * z, ?_⟩
    rw [hz, norm_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  have p0 : π ^ s ≠ 0 := zpow_ne_zero _ h0
  set t := (π ^ s)⁻¹ with ht
  have t0 : t ≠ 0 := inv_ne_zero p0
  have dM : ‖(t • G).det‖ = 1 := by
    have := norm_ne_zero_iff.2 p0
    rw [det_smul, norm_mul, hs', norm_pow, ht, norm_inv, Fintype.card_fin, ← mul_pow, ← norm_zpow,
      inv_mul_cancel₀ this, one_pow]
  have uM : IsUnit (t • G) := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (by rintro h; simp [h] at dM))
  let W : Submodule k (Fin n → k) :=
    { carrier := {v | Tendsto (fun m => (semilinearMulVec si (t • G))^[m] fun i => (v i : K)) atTop (nhds 0)}
      add_mem' := fun {a b} ha hb => by
        have := Tendsto.add ha hb
        simp only [← iterate_map_add, add_zero] at this
        exact this
      zero_mem' := tendsto_const_nhds.congr fun m => (iterate_map_zero _ m).symm
      smul_mem' := fun c v hv => by
        refine squeeze_zero_norm (fun m => le_of_eq ?_) (by simpa using hv.norm.const_mul ‖(c : K)‖)
        rw [show (fun i => ((c • v) i : K)) = (c : K) • fun i => (v i : K) from rfl,
          iterate_smul_of_semilinear _ (semilinearMulVec_smul₂ _), norm_smul, norm_iterate_eq hs] }
  obtain ⟨a, b, Q1, Q2, R1, R2, q1, q2, hW⟩ := exists_adapted_basis_submodule W
  have ab : n = a + b := by simpa using Fintype.card_congr (Matrix.indexEquivOfInv q1 q2)
  have q3 := q2
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at q3
  have q1' := congrArg (Matrix.map · k.subtype) q1
  have q2' := congrArg (Matrix.map · k.subtype) q2
  simp only [Matrix.map_mul, fromCols_map, fromRows_map, Matrix.map_one _ (map_zero k.subtype)
    (map_one k.subtype)] at q1' q2'
  have dec : ∀ v : Fin n → K, R2.map k.subtype *ᵥ v = 0 → v = Q1.map k.subtype *ᵥ (R1.map k.subtype *ᵥ v) :=
    fun v h => by
      conv_lhs => rw [← one_mulVec v, ← q1', fromCols_mul_fromRows, add_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, h, mulVec_zero, add_zero]
  have key : ∀ v, Tendsto (fun m => (semilinearMulVec si (t • G))^[m] v) atTop (nhds 0) ↔
      R2.map k.subtype *ᵥ v = 0 := fun v => by
    refine ⟨fun h => funext fun r => (Module.forall_dual_apply_eq_zero_iff k _).1 fun la => ?_, fun h => ?_⟩
    · have := congrFun ((hW fun i => la (v i)).1
        (tendsto_semilinearMulVec_iterate_descent hs k hk hc nt G hG t (by rw [ht, map_inv₀, map_zpow₀, hp]) la v h)) r
      rw [← show _ = (0 : k) from this, Matrix.mulVec, dotProduct, map_sum, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ => la.map_smul (R2 r i) (v i)
    · rw [dec v h]
      refine squeeze_zero_norm (fun m => norm_semilinearMulVec_iterate_mulVec_le hs _ _ _ m) ?_
      have := tendsto_finsetSum Finset.univ fun j _ => (Tendsto.norm ((hW (Q1.col j)).2
        (funext fun r => congrFun (congrFun q3.2.2.1 r) j))).const_mul ‖R1.map k.subtype *ᵥ v‖
      rw [norm_zero, mul_zero, Finset.sum_const_zero] at this
      exact this
  rcases a.eq_zero_or_pos with rfl | ha
  · obtain ⟨c, -, hc⟩ := exists_norm_le_tendsto_semilinearMulVec_iterate_sub hs uM
    have := hasSlopeDecomposition_zpow_smul hs h0 h1 hv dM (C := c) (fun j y => by
      obtain ⟨w, hw, h⟩ := hc j y
      have := dec _ ((key _).1 h)
      rw [Matrix.mulVec_empty, sub_eq_zero] at this
      exact (congrArg norm this).trans_le hw) s
    rwa [ht, smul_inv_smul₀ p0] at this
  rcases b.eq_zero_or_pos with rfl | hb
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact (not_tendsto_semilinearMulVec_iterate_of_norm_det hs dM fun v => (key v).2 (Subsingleton.elim _ _)).elim
  obtain ⟨uA, uC, Q, Q', e1, e2, e⟩ := exists_semilinear_block_diagonal hs q1' q2' uM key
  have us : ∀ {m : ℕ} {X : Matrix (Fin m) (Fin m) K}, IsUnit (t • X) → IsUnit X := fun h => by
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    rw [det_smul] at h
    exact isUnit_of_mul_isUnit_right h
  simp only [Matrix.mul_smul, Matrix.smul_mul] at uA uC e
  refine hasSlopeDecomposition_conj e1 e2 (smul_right_injective _ t0 ?_) (hasSlopeDecomposition_fromBlocks
    (ih a (by omega) _ (us uA) (mul_entry_mem_subfield₂ k (mul_entry_mem_subfield₂ k (fun i j => (R1 i j).2) hG) fun i j => (hk _).2 (Q1 i j).2)
      fun d h h' => hd d h (by omega))
    (ih b (by omega) _ (us uC) (mul_entry_mem_subfield₂ k (mul_entry_mem_subfield₂ k (fun i j => (R2 i j).2) hG) fun i j => (hk _).2 (Q2 i j).2)
      fun d h h' => hd d h (by omega)))
  simp only [e, ← Matrix.mul_smul Q, fromBlocks_smul, smul_zero]

theorem s6_holds : S6 := by
  intro K _ _ _ si hs π π' D k G h0 h1 hp hv e hk hN hc hG
  subst e
  by_cases nt : ∃ x ∈ k, 1 < ‖x‖
  · obtain ⟨μ, _, _, P, P', U, V, s, a, b, c, d, e⟩ := main hs h0 h1 hp hv k hk hc nt _ hN D G.val G.isUnit hG
      fun d => Nat.dvd_factorial
    let f := Matrix.indexEquivOfInv a b
    have c' : U.submatrix f f * V.submatrix f f = 1 := by rw [submatrix_mul_equiv, c, submatrix_one_equiv]
    have a' : P.submatrix id f * P'.submatrix f id = 1 := by rw [submatrix_mul_equiv, a, submatrix_id_id]
    refine ⟨⟨_, _, a', mul_eq_one_comm.1 a'⟩, ⟨_, _, c', mul_eq_one_comm.1 c'⟩, s ∘ f, fun i j => d _ _, ?_⟩
    have := congrArg (Matrix.submatrix · id f) e
    rw [← submatrix_mul_equiv P _ _ f, ← submatrix_mul_equiv _ U _ f, submatrix_diagonal_equiv] at this
    exact this
  · push Not at nt
    have d0 := ((Matrix.isUnit_iff_isUnit_det _).1 G.isUnit).ne_zero
    have d1 : ‖G.val.det‖ = 1 := le_antisymm (nt _ (det_mem_subfield_of_entries_mem k _ hG)) (by
      have := nt _ (k.inv_mem (det_mem_subfield_of_entries_mem k _ hG))
      rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 d0)] at this)
    exact ⟨1, G, 0, fun i j => ⟨nt _ (hG i j), norm_inv_apply_le_one_of_norm_det_eq_one₂ _ _ G.mul_inv (fun i j => nt _ (hG i j)) d1 i j,
      fun h => (h rfl).elim⟩, by simp⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
