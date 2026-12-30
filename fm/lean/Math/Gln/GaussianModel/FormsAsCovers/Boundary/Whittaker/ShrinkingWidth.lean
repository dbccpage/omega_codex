import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.AdelicMeasure

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Boundary
open Filter Topology Grand Grand.Limit Grand.Cusp Matrix GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Boundary.Whittaker
variable {P ι : Type} {n j A : ℕ} [HasField n] [Divisors P] {S : Support P n} {early late : ι → Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E] {t : AdelicVector n}
  {e : j + 1 = frank n} {𝓕 : Filter ι} {W F : GA (frank n) (Fld n) → ℝ} {f : GA (frank n) (Fld n) → ℂ} {r ε : ℝ} {C : E}

structure IsLow (r : ℝ) (A : ℕ) (ε : ℝ) (F : GA (frank n) (Fld n) → ℝ) : Prop where
  continuous : Continuous F
  left (γ g) : F (RamanujanBound.Cusp.global γ * g) = F g
  det (g) : F g ≠ 0 → |detPos g| ≤ r
  le (g) : height g ^ A * |F g| ≤ ε

theorem SumsTo.isLow {A' B} (h : SumsTo r A F ε W) (low : IsLow r A' B F) : IsLow r A ε (F - fun g => ∑' γ, W (RamanujanBound.Cusp.global γ * g)) := by
  refine ⟨?_, ?_, fun g ne => by_contra fun l => ne ?_, h.le⟩
  · simpa only [per_top] using low.1.sub (continuous_per h.1 h.2)
  · simp only [Pi.sub_apply, per_top, per_top_global, low.left, implies_true]
  · simp [not_not.1 (mt (low.det g) l), fun γ => not_not.1 (mt h.det (detPos_global_mul γ g ▸ l))]

variable (h : ∀ᶠ i in 𝓕, Horocycle S (early i) (late i) t) (nz : t ≠ 0)
  (good : ∀ K, IsCompact K → ∀ᶠ i in 𝓕, ∀ g ∈ K, g.1 *ᵥ t = Pi.single 0 1 → Good (early i) (late i) S j 0 (Fin.tail (rows e g)))
include h nz good

theorem eventually_vertical {K} (c : IsCompact K) : ∀ᶠ i in 𝓕, ∀ g ∈ K, Near (late i) S.Vertical 0 (rows e g) := by
  choose! δ row using fun (ξ : Fin (frank n) → Fld n) ne => exists_row_eq (ξ := ξ) ne 0
  filter_upwards [h, (finite_rat (c.image (Units.continuous_val.matrix_mulVec (continuous_const (y := t))))).eventually_all.2
    fun ξ _ => good _ (c.image (continuous_const_mul (RamanujanBound.Cusp.global (dual (δ ξ)))))] with i h k g m
  refine by_contra fun far => far ?_
  obtain ⟨ξ, q⟩ := h.rational (mt Near.vertical far)
  have := k ξ ⟨g, m, q.symm⟩ (RamanujanBound.Cusp.global (dual (δ ξ)) * g) ⟨g, m, rfl⟩ <| by
    have := row ξ fun z => nz (mulVec_injective_of_isUnit g.isUnit (by simp [← q, z]))
    generalize δ ξ = δ at this
    rw [Units.val_mul, ← mulVec_mulVec, ← q, global_mulVec, coe_dual, mulVec_transpose, ← this, vecMul_vecMul, Units.mul_inv, vecMul_one, rat_single]
  exact h.near_of_good (e := e) (indep_rows _) this (Λ'' := Fin.tail (rows e (RamanujanBound.Cusp.global (dual (δ ξ)) * g))) (fun _ => ⟨0, by simp⟩)
    fun i => ⟨(dual (δ ξ)).1 (i.succ.cast e), rfl⟩

variable (M : ∀ i, Measures S (late i) E) (cusp : IsCusp f) (decays : Cusp.Decays f) (det : ∀ g, f g ≠ 0 → |detPos g| ≤ r)
include cusp decays det

theorem eventually_group_le (bound : ∀ V, SumsTo (r + 1) A 0 1 V → ∀ᶠ i in 𝓕, |(M i).group e V| ≤ C) (s : SumsTo r A (fun g => (f g).re) ε W) (p : 0 < ε) :
    ∀ᶠ i in 𝓕, |(M i).group e W| ≤ (2 * ε) • C := by
  obtain ⟨w, V, iw, near, v, eq⟩ := s.exists_error p cusp decays det (isPartition n) (fdiff n).ne_zero nz (eventually_cubes _)
  filter_upwards [h, bound V v, eventually_vertical h nz good v.2, good _ iw.2] with i h le a b
  obtain ⟨V', rep⟩ := h.exists_represents v.1 v.2 a
  obtain ⟨W', rep', null⟩ := h.exists_null (M i) iw near b
  have sum := rep'.add rep (2 * ε)
  rw [h.group_eq (M i) ⟨sum.1, fun g far => (sum.eq g far).trans (eq g (h.rational far)).symm⟩, map_add, null, zero_add, map_smul, ← h.group_eq _ rep]
  exact (Values.abs_smul_le ..).trans (by rw [abs_of_pos (by positivity)]; gcongr)

theorem eq_zero_of_group (L : (GA (frank n) (Fld n) → ℝ) →ₗ[ℝ] E) (bound : ∀ F, IsLow (r + 1) A 1 F → |L F| ≤ C)
    (unfold : ∀ W, Continuous W → HasCompactSupport W → (∀ g, W g ≠ 0 → |detPos g| ≤ r + 1) →
      ∀ᶠ i in 𝓕, (M i).group e W = L fun g => ∑' γ, W (RamanujanBound.Cusp.global γ * g)) [𝓕.NeBot] : L (fun g => (f g).re) = 0 := by
  obtain ⟨B, b⟩ := decays (A + 1)
  have low : IsLow r (A + 1) B fun g => (f g).re := ⟨Complex.continuous_re.comp cusp.1, by simp [cusp.left], fun g ne => det g fun z => ne (by simp [z]),
    fun g => (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (pow_pos (height_pos g) _).le).trans (b g)⟩
  refine Values.eq_zero (y := (3 : ℝ) • C) fun ε p => ?_
  obtain ⟨W, s⟩ := exists_sumsTo low.1 low.2 low.3 low.4 p
  obtain ⟨i, near, eq⟩ := ((eventually_group_le h nz good M cusp decays det (C := C) (fun V v => (unfold V v.1 v.2 @v.det).mono fun i e => by
    simpa [e] using bound _ (v.isLow (A' := 0) (B := 0) ⟨continuous_zero, by simp, by simp, by simp⟩)) s p).and
      (unfold W s.1 s.2 fun g ne => by linarith [s.det ne])).exists
  have d := s.isLow low
  have rest := bound (ε⁻¹ • ((fun g => (f g).re) - fun g => ∑' γ, W (RamanujanBound.Cusp.global γ * g))) ⟨d.1.const_smul _, fun γ g => congrArg (ε⁻¹ * ·) (d.left γ g),
    fun g ne => by linarith [d.det g (right_ne_zero_of_mul ne)], fun g => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 p), mul_left_comm]; exact inv_mul_le_one_of_le₀ (d.le g) p.le⟩
  replace rest := (Values.abs_smul_le ε _).trans (smul_le_smul_of_nonneg_left rest (abs_nonneg ε))
  rw [map_smul, smul_inv_smul₀ p.ne', map_sub, ← eq, abs_of_pos p] at rest
  rw [← sub_add_cancel (L _) ((M i).group e W)]
  exact (abs_add_le ..).trans ((add_le_add rest near).trans_eq (by module))

end FormsAsCovers.Boundary
