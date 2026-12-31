import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Basic
namespace AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem norm_prime_intermediateField_eq_inv (E : IntermediateField ℚ_[p] (PadicAlgCl p)) : ‖(p : E)‖ = (p : ℝ)⁻¹ := by
  have h : ‖(p : E)‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])‖ := by
    have h1 : (((p : ℕ) : E) : PadicAlgCl p) = p := map_natCast E.val p
    rw [map_natCast, ← h1]; rfl
  rw [h, norm_algebraMap', Padic.norm_p]
theorem completeE (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] :
    CompleteSpace E := by
  have h : IsComplete (E.toSubalgebra.toSubmodule : Set (PadicAlgCl p)) :=
    haveI : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[p] E)
    Submodule.complete_of_finiteDimensional _
  exact h.completeSpace_coe
theorem lcE (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] {m : ℕ} (hm : 0 < m) :
    ∃ δ, LC E m δ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let _ : NontriviallyNormedField E :=
    { (inferInstance : NormedField E) with
      non_trivial := ⟨(p : E)⁻¹, by rw [norm_inv, norm_prime_intermediateField_eq_inv, inv_inv]; exact hp1⟩ }
  have := completeE E
  have hd : HasStrictDerivAt (fun x : E => x ^ m) ((m : E) * 1 ^ (m - 1)) 1 := hasStrictDerivAt_pow m 1
  have hm0 : (m : E) * 1 ^ (m - 1) ≠ 0 := by simp [hm.ne']
  have h1 := hd.map_nhds_eq hm0
  have h2 : Set.range (fun x : E => x ^ m) ∈ nhds (1 : E) := by
    have := Filter.range_mem_map (f := nhds (1 : E)) (m := fun x : E => x ^ m)
    rw [h1] at this; simpa using this
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := h3 (show 1 - x ∈ Metric.ball (1 : E) ε by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]; linarith [min_le_left (ε / 2) (1 / 2)])
  rw [← hs]; exact cl_pow_self s
theorem exists_small_rep_powerClass_intermediateField (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {m : ℕ} (hm : 0 < m) (w : UnitsModPowers E m) {ε : ℝ}
    (hε : 0 < ε) : ∃ x : E, x ≠ 0 ∧ ‖x‖ < ε ∧ cl m x = w := by
  obtain ⟨x, hx, rfl⟩ := cl_surj w
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hπ0 : (p : E) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hp : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hp) hlt
  refine ⟨x * ((p : E) ^ n) ^ m, mul_ne_zero hx (pow_ne_zero _ (pow_ne_zero _ hπ0)), ?_, ?_⟩
  · rw [norm_mul, ← pow_mul, norm_pow, norm_prime_intermediateField_eq_inv]
    have : (p : ℝ)⁻¹ ^ (n * m) ≤ (p : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by positivity) hlt.le (Nat.le_mul_of_pos_right _ hm)
    have h2 := (lt_div_iff₀ hp).1 (this.trans_lt hn)
    linarith [mul_comm ‖x‖ ((p : ℝ)⁻¹ ^ (n * m))]
  · rw [cl_mul hx (pow_ne_zero _ (pow_ne_zero _ hπ0)), cl_pow_self, add_zero]
theorem exists_near_powerClass_sub_eq_finiteExtension (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] {m : ℕ} (hm : 0 < m)
    {L : Type} [Field L] {φ : L →+* E} (hφ : DenseRange φ) (z : E) (w : UnitsModPowers E m) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : L, φ β ≠ z ∧ ‖φ β - z‖ < ε ∧ cl m (z - φ β) = w := by
  obtain ⟨δ, h⟩ := lcE E hm
  obtain ⟨x, hx, hxε, rfl⟩ := exists_small_rep_powerClass_intermediateField E hm w hε
  have hp : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨β, hβ⟩ := approx hφ (z - x) (lt_min hε (mul_pos h.1 hp))
  have h1 : ‖(z - φ β) - x‖ ≤ δ * ‖x‖ := by
    rw [show z - φ β - x = -(φ β - (z - x)) by ring, norm_neg]; exact (hβ.trans_le (min_le_right _ _)).le
  obtain ⟨h2, h3⟩ := cl_near h hx h1
  refine ⟨β, fun h0 => h2 (by rw [h0, sub_self]), ?_, h3⟩
  rw [show φ β - z = (φ β - (z - x)) - x by ring]
  exact (norm_sub_le _ _).trans_lt (max_lt (hβ.trans_le (min_le_left _ _)) hxε)
end
end AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
