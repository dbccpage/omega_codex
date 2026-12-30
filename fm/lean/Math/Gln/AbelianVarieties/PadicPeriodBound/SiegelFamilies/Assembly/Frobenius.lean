import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
variable {K₀ : IntermediateField ℚ ℂ} {n g k q : ℕ} [Fact q.Prime] {Φ : Raw K₀ n g}

theorem pair_fix {S : Type} [CommRing S] {T P N D : Mx g S} {a c : S} (m : T * StandardAlternatingMatrix₂ S g * Tᵀ = c • StandardAlternatingMatrix₂ S g) (h : P * N * Pᵀ = a • (D * StandardAlternatingMatrix₂ S g))
    (k : D * T = T * D) : T * P * Nᵀ * (T * P)ᵀ = c • (P * Nᵀ * Pᵀ) := by
  have e : T * P * N * (T * P)ᵀ = c • (P * N * Pᵀ) := by
    have : T * P * N * (T * P)ᵀ = T * (P * N * Pᵀ) * Tᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, h, Matrix.mul_smul, Matrix.smul_mul, smul_comm, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc D, Matrix.mul_assoc D, m, Matrix.mul_smul]
  simpa only [transpose_mul, transpose_transpose, transpose_smul, Matrix.mul_assoc] using congrArg transpose e

theorem span_fix {M P : Mx g ℂ_[q]} {c : ℂ_[q]} {G : Set (TensorCoordinates₂ g k ℚ)}
    (h : ∀ w ∈ G, slotwiseTensorAction (fun _ => M) (fun s => (w s : ℂ_[q])) = c • slotwiseTensorAction (fun _ => P) fun s => (w s : ℂ_[q])) {w : TensorCoordinates₂ g k ℚ} (hw : w ∈ Submodule.span ℚ G) :
    slotwiseTensorAction (fun _ => M) (fun s => (w s : ℂ_[q])) = c • slotwiseTensorAction (fun _ => P) fun s => (w s : ℂ_[q]) := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero =>
    funext s
    simp [slotwiseTensorAction]
  | add x y _ _ h1 h2 =>
    have : (fun s => ((x + y) s : ℂ_[q])) = (fun s => (x s : ℂ_[q])) + fun s => (y s : ℂ_[q]) := funext fun s => Rat.cast_add _ _
    rw [this, tensorProdAction_add, tensorProdAction_add, h1, h2, smul_add]
  | smul a x _ h1 =>
    have : (fun s => ((a • x) s : ℂ_[q])) = (a : ℂ_[q]) • fun s => (x s : ℂ_[q]) := funext fun s => Rat.cast_mul _ _
    rw [this, tensorProdAction_smul, tensorProdAction_smul, h1, smul_comm]

theorem per_form {z} (leg : AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per z)) (u : IsUnit (Φ.per z).det) (φ : Mx g ℤ) :
    Φ.per z * (φ.map ((↑) : ℤ → ℂ) * StandardAlternatingMatrix₂ ℂ g) * (Φ.per z)ᵀ = (2 * Real.pi * I : ℂ)⁻¹ • (dRm Φ z φ * StandardAlternatingMatrix₂ ℂ g) := by
  have c0 := AH.two_mul_pi_mul_I_ne_zero₂
  have l1 : Φ.per z * StandardAlternatingMatrix₂ ℂ g * (Φ.per z)ᵀ = (2 * Real.pi * I : ℂ)⁻¹ • StandardAlternatingMatrix₂ ℂ g := by
    have := (mul_adj c0 leg).2.2
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul] at this
    exact (eq_inv_smul_iff₀ c0).2 (smul_right_injective _ c0 this)
  rw [← Matrix.mul_smul, ← l1, dRm]
  simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ u]

theorem lefschetz_tensor_frobenius_eigen {z} (j : ℂ →+* ℂ_[q]) (leg : AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per z)) (u : IsUnit (Φ.per z).det) {T : Mx g ℂ_[q]}
    (m : Tᵀ * StandardAlternatingMatrix₂ _ g * T = q • StandardAlternatingMatrix₂ _ g) (c : ∀ ψ, Hom Φ z z ψ → Commute ((dRm Φ z ψ).map j) T) {e : TensorCoordinates₂ g k ℤ} (h : Lef Φ z e) :
    slotwiseTensorAction (fun _ => T) (fun t => j (Φ.deRhamFormOfTensor e t z)) = (q : ℂ_[q]) ^ k • fun t => j (Φ.deRhamFormOfTensor e t z) := by
  have q0 : (q : ℂ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  have m' := (mul_adj q0 (m.trans (Nat.cast_smul_eq_nsmul _ _ _).symm)).2.2
  have e1 : (fun t => j (Φ.deRhamFormOfTensor e t z)) = j (2 * Real.pi * I) ^ k • slotwiseTensorAction (fun _ => (Φ.per z).map j) fun s => ((e s : ℚ) : ℂ_[q]) := by
    funext t
    simp only [Raw.deRhamFormOfTensor, slotwiseTensorAction, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast, map_apply]
    rw [map_mul, map_pow, map_sum]
    simp only [map_mul j (∏ _, _), map_prod, map_intCast]
  rw [e1, tensorProdAction_smul, ← tensorPower_mul₃, span_fix (c := (q : ℂ_[q]) ^ k) (P := (Φ.per z).map j) ?_ h, smul_comm]
  rintro _ ⟨π, φ, hφ, rfl⟩
  have b2 : ∀ t s s', (bil (φ t) s s' : ℂ_[q]) = (((φ t).map ((↑) : ℤ → ℂ) * StandardAlternatingMatrix₂ ℂ g).map j)ᵀ s s' := fun t s s' => by
    simp only [bil, mul_apply, standardSymplectic_apply_eq_intCast (S := ℂ), transpose_apply, map_apply, map_sum, map_mul, map_intCast, Int.cast_sum, Int.cast_mul]
  have a := fun t => pair_fix (P := (Φ.per z).map j) (N := ((φ t).map ((↑) : ℤ → ℂ) * StandardAlternatingMatrix₂ ℂ g).map j) (a := j (2 * Real.pi * I)⁻¹) m' (by
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, per_form leg u, Matrix.map_smul' _ _ _ (map_mul j), Matrix.map_mul, map_standardSymplectic]) (c _ (hφ t)).eq
  simp only [Rat.cast_prod, Rat.cast_intCast, b2]
  rw [tensorPower_prod_pairs, tensorPower_prod_pairs]
  funext s
  simp only [a, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply]
end Z
open Z

theorem frobJoin : FrobJoin := by
  intro hC hW K₀ n g Φ Z c l _ hS hF k J _ z e h
  obtain ⟨K, fK, H⟩ := hC K₀ n g Φ Z c l hS hF J z fun i => (h i).1
  have := fun i => (h i).1.2
  choose C' hC' using fun i => hW K₀ n g Φ Z c l hS hF _ (h i).1
  obtain ⟨C₁, b1⟩ := (Set.finite_range C').bddAbove
  refine ⟨K ⊔ ⨆ i, Φ.fld (z i), inferInstance, fun K' hK => ⟨2, fun m => ?_⟩⟩
  obtain ⟨C, H⟩ := H (m + 2)
  refine ⟨C + C₁, fun q hq j le rg => ?_⟩
  have G := fun i => hC' i q j ((b1 ⟨i, rfl⟩).trans (by omega))
  obtain ⟨φ, δ, d1, d2, H⟩ := H q j (by omega) fun a ha => rg a (hK ((le_sup_left : K ≤ _) ha))
  have mo : C * q ≤ (C + C₁) * q := Nat.mul_le_mul_right _ (by omega)
  refine ⟨fun i => (G i).2, adj φ, δ, d1.trans mo, fun s t => (deg_adj d2 s t).trans mo, fun i x hx => ?_⟩
  obtain ⟨T₀, m0, c0, H⟩ := H i
  intro ev f
  obtain ⟨u, T, m1, e1, H⟩ := H x hx
  have hz := (h i).1.1
  have q0 : (q : ℂ_[q]) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
  have q1 : (1 : ℝ) < q := by exact_mod_cast hq.out.one_lt
  have d0 : ev δ ≠ 0 := fun a => by simp [show _ = _ from a, ev] at u
  obtain ⟨a1, a2, -⟩ := mul_adj q0 (m1.trans (Nat.cast_smul_eq_nsmul _ _ _).symm)
  have iT : MatrixRadiusCondition 1 T := fun s t => (H s t).1
  have iE : MatrixRadiusCondition ((q : ℝ) ^ (m + 2))⁻¹ ((ev δ)⁻¹ • (adj φ).map ev - adj T) := by
    have : MatrixRadiusCondition _ (adj ((ev δ)⁻¹ • φ.map ev - T)) := MatrixRadiusCondition.adj fun s t => (H s t).2
    rw [show (adj φ).map ev = adj (φ.map ev) from map_adj ev.toRingHom φ]
    simpa only [adj, transpose_sub, transpose_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using this
  have lt : (q : ℝ) * ((q : ℝ) ^ (m + 2))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (by positivity), one_mul]
    exact lt_self_pow₀ q1 (by omega)
  have le' : ((q : ℝ) ^ (m + 2))⁻¹ ≤ ((q : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ q1.le (by omega))
  set M := (ev δ)⁻¹ • (adj φ).map ev with hM
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨W, iW, eW⟩ := MatrixRadiusCondition.inv (N := (q : ℂ_[q])⁻¹ • (T * (M - adj T))) (fun s t => by
      rw [Matrix.smul_apply, norm_smul, norm_inv, norm_q, inv_inv]
      exact mul_le_mul_of_nonneg_left ((iT.mul iE s t).trans_eq (one_mul _)) (by positivity)) (by positivity) lt
    refine ⟨(ev δ)⁻¹ • (W * T), fun s t => ?_, ?_⟩
    · rw [Matrix.smul_apply, norm_smul, norm_inv, u, inv_one, one_mul]
      exact (iW.mul iT s t).trans_eq (one_mul _)
    · rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hM, ← eW, ← Matrix.mul_smul, smul_add, smul_inv_smul₀ q0, ← a2, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_assoc]
  · have nq : Φ.Near j (z i) (x ^ q) := fun s => fermat (rg _ (hK ((le_sup_of_le_right (le_iSup (fun i => Φ.fld (z i)) i) : _ ≤ K ⊔ _)
      (reg_fld Φ _ (Algebra.subset_adjoin (.inr (.inr ⟨s, rfl⟩))))))) ((G i).1.2.1 s) (hx s)
    have v : ∀ x, Φ.Near j (z i) x → f x = slotwiseTensorAction (fun _ => Jm Φ j (z i) x) fun t => j (Φ.deRhamFormOfTensor (e i) t (z i)) := fun x hx =>
      funext fun s => (hF.value_deRham_eq_tensorPower hz (G i).2 hx _ s).2
    have w : slotwiseTensorAction (fun _ => adj T) (f (x ^ q)) = (q : ℂ_[q]) ^ k • f x := by
      apply smul_right_injective _ (pow_ne_zero k q0)
      dsimp only
      rw [v _ nq, ← tensorProdAction_smul, ← tensorProdAction_smul, ← lefschetz_tensor_frobenius_eigen j ((preRow K₀ n g Φ Z c l hS hF).1.dom.2.2 _ hz).2 (hF.per_unit hz) m0 c0 (h i).2, ← tensorPower_mul₃ (Jm _ _ _ _),
        ← e1, tensorPower_mul₃, ← v _ hx, ← tensorPower_mul₃, a1, tensorPower_smul_one, smul_smul, ← pow_add, ← two_mul k]
    rw [← w, div_eq_inv_mul]
    refine norm_tensorPower_sub_le₂ (by positivity) (fun s t => ?_) iT.adj (fun s t => (iE s t).trans le') _
    rw [← sub_add_cancel (M s t) (adj T s t)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((iE s t).trans (inv_le_one_of_one_le₀ (one_le_pow₀ q1.le))) (iT.adj s t))

end MumfordTateTateForms.LG.LevelRing
