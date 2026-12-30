import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.KoszulLinearAlgebra

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open Matrix
noncomputable section
variable {L : Type} {h R : ℕ}

theorem exists_norm_le_of_ker_le [NontriviallyNormedField L] [CompleteSpace L] {V W U : Type} [AddCommGroup V] [Module L V]
    [NormedAddCommGroup W] [NormedSpace L W] [FiniteDimensional L W] [NormedAddCommGroup U] [NormedSpace L U]
    (f : V →ₗ[L] W) (g : V →ₗ[L] U) (hfg : ∀ x, f x = 0 → g x = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C * ‖f x‖ := by
  obtain ⟨H, hH⟩ := LinearMap.exists_extend
    (((LinearMap.ker f).liftQ g hfg).comp (f.quotKerEquivRange.symm : LinearMap.range f →ₗ[L] _))
  refine ⟨‖LinearMap.toContinuousLinearMap H‖, norm_nonneg _, fun x => ?_⟩
  have h1 := LinearMap.congr_fun hH ⟨f x, LinearMap.mem_range_self f x⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply] at h1
  rw [show g x = H (f x) from h1.symm]
  exact (LinearMap.toContinuousLinearMap H).le_opNorm (f x)

theorem mulVec_eq_zero_of_proportional [Field L] {T : Matrix (Fin R) (Fin R) L} {Δ : Matrix (Fin h) (Fin R) L}
    {Lm : Matrix (Fin R) (Fin h) L} {TB : Matrix (Fin h) (Fin h) L} (h1 : Lm * Δ * T = T) (h2 : Δ * T = TB * Δ)
    {a1 a2 w : Fin R → L} (e1 : T *ᵥ a1 = 0) (e2 : T *ᵥ a2 = a2) (h12 : Δ *ᵥ a1 = 0 → a2 = 0) {t c : L}
    (hc : Δ *ᵥ w = c • Δ *ᵥ (a1 + t • a2)) (hw : ∀ i j, (T *ᵥ w - w) i * a2 j = (T *ᵥ w - w) j * a2 i) :
    T *ᵥ w = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + c • (a1 + t • a2) := ⟨w - c • (a1 + t • a2), by abel⟩
  have hv : Δ *ᵥ v = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hc
    exact add_eq_right.1 hc
  have hT : T *ᵥ v = 0 := by
    rw [← h1, Matrix.mul_assoc, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have e3 : T *ᵥ (v + c • (a1 + t • a2)) = c • t • a2 := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hT, e1, e2, zero_add]
  rw [e3] at hw ⊢
  by_cases ha : a2 = 0
  · simp [ha]
  obtain ⟨c', hc'⟩ := exists_eq_smul_of_mul_comm_entries ha hw
  have e4 : v + c • a1 = (-c') • a2 := by
    rw [neg_smul, ← hc', smul_add]; abel
  have e5 := congrArg (T *ᵥ ·) e4
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hT, e1, e2, smul_zero, add_zero] at e5
  rw [← e5] at e4
  have e6 := congrArg (Δ *ᵥ ·) e4
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv, zero_add, Matrix.mulVec_zero] at e6
  rcases smul_eq_zero.1 e6 with h0 | h0
  · simp [h0]
  · exact absurd (h12 h0) ha

set_option synthInstance.maxSize 2048 in
theorem weightOnePart_le_defect [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] {om : Fin h → Fin R → L}
    {Δ : Matrix (Fin h) (Fin R) L} (hom : LinearIndependent L om)
    (halt : ∀ i j, ∑ r, (Δ i r * om j r + Δ j r * om i r) = 0) {θ : Fin h → L} {a1 a2 : Fin R → L} {t : L}
    (ha0 : a1 ≠ 0) (ha : ∀ r, a1 r + t * a2 r = ∑ i, θ i * om i r) {T : Matrix (Fin R) (Fin R) L}
    {Lm : Matrix (Fin R) (Fin h) L} {TB : Matrix (Fin h) (Fin h) L} (h1 : Lm * Δ * T = T) (h2 : Δ * T = TB * Δ)
    (e1 : T *ᵥ a1 = 0) (e2 : T *ᵥ a2 = a2) (h12 : Δ *ᵥ a1 = 0 → a2 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Fin h → Fin R → Fin R → L) (w : Fin R → L) (η : ℝ), 0 ≤ η →
      (∀ i j x b c, ‖E i x b * om j c + E i b c * om j x + E i c x * om j b +
        (E j x b * om i c + E j b c * om i x + E j c x * om i b)‖ ≤ η) →
      (∀ i j b, ‖∑ x, (E i x b * Δ j x + E j x b * Δ i x)‖ ≤ η) →
      (∀ i j b, ‖∑ x, (E i b x * Δ j x + E j b x * Δ i x)‖ ≤ η) →
      (∀ x b, ‖w x * (a1 b + t * a2 b) - w b * (a1 x + t * a2 x) - ∑ i, θ i * E i x b‖ ≤ η) →
      (∀ i j, (T *ᵥ w - w) i * a2 j = (T *ᵥ w - w) j * a2 i) → ∀ r, ‖(T *ᵥ w) r‖ ≤ C * η := by
  let f : ((Fin h → Fin R → Fin R → L) × (Fin R → L)) →ₗ[L] (Fin h → Fin h → Fin R → Fin R → Fin R → L) ×
      (Fin h → Fin h → Fin R → L) × (Fin h → Fin h → Fin R → L) × (Fin R → Fin R → L) × (Fin R → Fin R → L) :=
    { toFun := fun z => (fun i j x b c => z.1 i x b * om j c + z.1 i b c * om j x + z.1 i c x * om j b +
          (z.1 j x b * om i c + z.1 j b c * om i x + z.1 j c x * om i b),
        fun i j b => ∑ x, (z.1 i x b * Δ j x + z.1 j x b * Δ i x),
        fun i j b => ∑ x, (z.1 i b x * Δ j x + z.1 j b x * Δ i x),
        fun x b => z.2 x * (a1 b + t * a2 b) - z.2 b * (a1 x + t * a2 x) - ∑ i, θ i * z.1 i x b,
        fun i j => (T *ᵥ z.2 - z.2) i * a2 j - (T *ᵥ z.2 - z.2) j * a2 i)
      map_add' := fun y z => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_add, mul_add, add_mul,
          Finset.sum_add_distrib] <;> ring
      map_smul' := fun c z => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_smul, smul_eq_mul,
          RingHom.id_apply, mul_add, mul_sub, Finset.mul_sum, mul_assoc, mul_left_comm (θ _) c] <;> ring }
  have hav : a1 + t • a2 ≠ 0 := fun h0 => ha0 (by
    have e3 := congrArg (T *ᵥ ·) h0
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, e1, e2, zero_add, Matrix.mulVec_zero] at e3
    rwa [e3, add_zero] at h0)
  obtain ⟨C, hC, hb⟩ := exists_norm_le_of_ker_le f ((Matrix.mulVecLin T).comp (LinearMap.snd L _ _)) fun z hz => by
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply] at hz
    obtain ⟨c, hc⟩ := exists_proportional_of_koszul_relations (Δ := Δ) hom halt hav ha hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1
    exact mulVec_eq_zero_of_proportional h1 h2 e1 e2 h12 (funext hc) fun i j => sub_eq_zero.1 (hz.2.2.2.2 i j)
  refine ⟨C, hC, fun E w η hη b1 b2 b3 b4 b5 r => ?_⟩
  refine (norm_le_pi_norm _ r).trans ((hb (E, w)).trans (mul_le_mul_of_nonneg_left ?_ hC))
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, norm_prod_le_iff, pi_norm_le_iff_of_nonneg hη]
  exact ⟨b1, b2, b3, b4, fun i j => by rw [b5 i j, sub_self, norm_zero]; exact hη⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
