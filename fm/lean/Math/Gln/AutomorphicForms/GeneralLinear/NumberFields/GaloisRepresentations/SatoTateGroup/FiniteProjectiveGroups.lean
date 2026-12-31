import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.KleinPoleCount

open Matrix MeasureTheory MulAction
open ModelCorollaries.Statement (Rep)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
namespace TriB

def LineProjection : Type := {M : ComplexSquareMatrix₆ 2 // M.trace = 1 ∧ M.det = 0}
theorem uu (U : UnitaryMatrixGroup₂ 2) : star U.1 * U.1 = 1 := U.2.1
instance : MulAction (UnitaryMatrixGroup₂ 2) LineProjection where
  smul U M := ⟨U.1 * M.1 * star U.1, by rw [trace_mul_cycle, uu, one_mul, M.2.1], by simp [M.2.2]⟩
  one_smul M := Subtype.ext (show (1 : ComplexSquareMatrix₆ 2) * M.1 * star 1 = M.1 by simp)
  mul_smul U V M := Subtype.ext (show U.1 * V.1 * M.1 * star (U.1 * V.1) = U.1 * (V.1 * M.1 * star V.1) * star U.1 by simp [mul_assoc])

variable {U V : UnitaryMatrixGroup₂ 2} {M : LineProjection}
theorem fix_iff : U • M = M ↔ U.1 * M.1 = M.1 * U.1 :=
  Subtype.ext_iff.trans (show U.1 * M.1 * star U.1 = M.1 ↔ _ from
    ⟨fun h => by simpa only [mul_assoc, uu, mul_one] using congr($h * U.1), fun h => by rw [h, mul_assoc, U.2.2, mul_one]⟩)

theorem two_fixed (n : ¬Scalar U.1) : Nat.card (fixedBy LineProjection U) = 2 := by
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal U.2
  have ne : x 0 - x 1 ≠ 0 := fun h => n ⟨x 1, by
    rw [e, show diagonal x = x 1 • 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_zero.1 h], mul_smul_comm, smul_mul_assoc, mul_one, V.2.2]⟩
  have d : (V⁻¹ * U * V⁻¹⁻¹).1 = diagonal x := show star V.1 * U.1 * star (star V.1) = _ by simp only [e, star_star, ← mul_assoc, uu, one_mul]; rw [mul_assoc, uu, mul_one]
  rw [Nat.card_coe_set_eq, ← Set.ncard_smul_set (V⁻¹ : UnitaryMatrixGroup₂ 2), smul_fixedBy, Set.ncard_eq_two]
  refine ⟨⟨!![1, 0; 0, 0], by simp⟩, ⟨!![0, 0; 0, 1], by simp⟩, fun h => by simpa using congr(($h).1 0 0), Set.ext fun ⟨M, a, b⟩ =>
    (fix_iff.trans (d ▸ (?_ : diagonal x * M = M * diagonal x ↔ M = !![1, 0; 0, 0] ∨ M = !![0, 0; 0, 1]))).trans (or_congr Subtype.ext_iff Subtype.ext_iff).symm⟩
  rw [trace_fin_two] at a
  rw [det_fin_two] at b
  simp [← Matrix.ext_iff, Fin.forall_fin_two]; clear e d n; grind

theorem sandwich (M : LineProjection) (A : ComplexSquareMatrix₆ 2) : M.1 * A * M.1 = (A * M.1).trace • M.1 := by
  have := M.2.2
  rw [det_fin_two] at this
  simp [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.mul_apply, trace_fin_two]; grind
theorem eigen (h : U • M = M) : U.1 * M.1 = (U.1 * M.1).trace • M.1 := by
  have := sandwich M 1
  rw [mul_one, one_mul, M.2.1, one_smul] at this
  rw [← sandwich, ← fix_iff.1 h, mul_assoc, this]

def ratio (U : UnitaryMatrixGroup₂ 2) (M : LineProjection) : ℂ := (U.1 * M.1).trace ^ 2 / U.1.det
theorem norm_det (U : UnitaryMatrixGroup₂ 2) : ‖U.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.2)
theorem ratio_mul (h : V • M = M) : ratio (U * V) M = ratio U M * ratio V M := by
  rw [ratio, ratio, ratio, show (U * V).1 = U.1 * V.1 from rfl, det_mul, mul_assoc, eigen h, mul_smul_comm, trace_smul, ← eigen h, smul_eq_mul]; ring
theorem norm_trace (h : U • M = M) (k : ‖ratio U M‖ = 1) : ‖U.1.trace‖ = ‖1 + ratio U M‖ := by
  have d : U.1.det ≠ 0 := by simp [← norm_ne_zero_iff, norm_det]
  have : U.1.det + (U.1 * M.1).trace ^ 2 = U.1.trace * (U.1 * M.1).trace := by
    have := congr((U.1 * $(eigen h)).trace)
    rw [mul_smul_comm, trace_smul, smul_eq_mul, ← sq] at this
    rw [← this, show U.1.det = U.1.det * M.1.trace by simp [M.2.1]]
    simp [Matrix.mul_apply, trace_fin_two, det_fin_two]; ring
  rw [ratio, norm_div, norm_det, div_one, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at k
  rw [ratio, one_add_div d, this, norm_div, norm_mul, k, norm_det]; simp
theorem scalar (h : Scalar V.1) : ∀ M : LineProjection, V • M = M ∧ ratio (U * V) M = ratio U M ∧ ‖(U * V).1.trace‖ = ‖U.1.trace‖ := fun M => by
  obtain ⟨c, e⟩ := h
  have f : V • M = M := fix_iff.2 (by simp [e])
  have n : ‖c‖ = 1 := by simpa [e, pow_eq_one_iff_of_nonneg] using norm_det V
  have : c ≠ 0 := by simp [← norm_ne_zero_iff, n]
  exact ⟨f, by rw [ratio_mul f]; simp [ratio, e, M.2.1, this], by simp [show (U * V).1 = U.1 * V.1 from rfl, e, n]⟩

theorem mean_fin {Γ Q : Type} [Group Γ] [Group Q] [Fintype Q] (π : Γ →* Q) (o : Function.Surjective π) (F : Q → ℂ) :
    SteinbergRankThree.Full.Input.Mean (fun x => F (π x)) ((∑ s, F s) / Nat.card Q) := by
  refine ⟨Q, Finset.univ, fun _ => (Nat.card Q : ℂ)⁻¹, Function.surjInv o, by simp, fun x y => ?_⟩
  simp only [map_mul, Function.surjInv_eq, ← Finset.mul_sum, div_eq_inv_mul]
  rw [← ((Equiv.mulLeft (π x)).trans (Equiv.mulRight (π y))).sum_comp F]; rfl
end TriB
open TriB

theorem exists_poles_and_tri {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (ρ : Rep Γ 2) (h : Irr ρ) : Flat ρ →
    ∃ (X : Type) (_ : MulAction (ρ.1.range ⧸ Subgroup.center ρ.1.range) X) (p q : ℕ), Poles (ρ.1.range ⧸ Subgroup.center ρ.1.range) X p q ∧ Tri μ ρ p q := fun fl => by
  let P := ρ.1.range
  have z (s : P) : s ∈ Subgroup.center P ↔ Scalar s.1.1 := Subgroup.mem_center_iff.trans
    ⟨fun k => ModelCorollaries.Statement.IsIrreducible.schur (ρ := ρ) h _ fun g => congr(($(k ⟨_, g, rfl⟩)).1.1).symm,
      fun ⟨c, e⟩ g => Subtype.ext (Subtype.ext (show g.1.1 * s.1.1 = s.1.1 * g.1.1 by simp [e]))⟩
  let π : Γ →* P ⧸ Subgroup.center P := (QuotientGroup.mk' _).comp ρ.1.rangeRestrict
  have o : Function.Surjective π := (QuotientGroup.mk'_surjective _).comp ρ.1.rangeRestrict_surjective
  have := GaussianFoundations.Lie.normal_component (G := Γ)
  have := GaussianFoundations.Lie.finite_components (G := Γ)
  have := Finite.of_surjective _ (QuotientGroup.lift_surjective_of_surjective (connectedComponentOfOne Γ) π o fun y k => (QuotientGroup.eq_one_iff _).2 ((z _).2 (fl y k)))
  have := Fintype.ofFinite (P ⧸ Subgroup.center P)
  let _ : MulAction (P ⧸ Subgroup.center P) LineProjection := .compHom _
    (QuotientGroup.lift _ ((toPermHom (UnitaryMatrixGroup₂ 2) LineProjection).comp P.subtype) fun s k => Equiv.ext fun M => (scalar (U := 1) ((z s).1 k) M).1)
  let t (s : P ⧸ Subgroup.center P) := ‖s.out.1.1.trace‖
  have w (s : P) (M) : ratio (s : P ⧸ Subgroup.center P).out.1 M = ratio s.1 M ∧ t s = ‖s.1.1.trace‖ := by
    obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center P) s
    simp only [t, e]; exact (scalar ((z _).1 c.2) M).2
  have ht (s : P) : t s = ‖s.1.1.trace‖ := (w s ⟨!![1, 0; 0, 0], by simp⟩).2
  have m (f : ℝ → ℂ) : SteinbergRankThree.Full.Input.Mean (fun x => f ‖(ρ x).1.trace‖) ((∑ s, f (t s)) / Nat.card (P ⧸ Subgroup.center P)) := by
    convert mean_fin π o fun s => f (t s) using 3; exact (ht ⟨_, _, rfl⟩).symm
  refine have ⟨X, i, p, q, a, b⟩ := poles' (X := LineProjection) t (fun s => ?_) ?_ (fun s n => ?_) fun M => ?_
    ⟨X, i, p, q, a, fun f c => (ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ (by fun_prop) (m f)).trans (b f)⟩
  · induction s using QuotientGroup.induction_on
    rw [ht, QuotientGroup.eq_one_iff, z, ST.scalar_iff_traceNormSq_eq, ST.traceNormSq_eq_norm_trace_sq]
    norm_cast
    exact_mod_cast (sq_eq_sq₀ (norm_nonneg _) zero_le_two).symm
  · have := h.mean
    simp only [ST.traceNormSq_eq_norm_trace_sq] at this
    exact eq_of_div_eq_one ((m fun t => t ^ 2).unique this)
  · induction s using QuotientGroup.induction_on
    exact two_fixed (mt (fun k => (QuotientGroup.eq_one_iff _).2 ((z _).2 k)) n)
  · let ζ : stabilizer (P ⧸ Subgroup.center P) M →* ℂ := ⟨⟨fun s => ratio s.1.out.1 M, (w 1 M).1.trans (by simp [ratio, M.2.1])⟩, fun ⟨a, _⟩ ⟨b, k⟩ => by
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      exact (w (_ * _) M).1.trans (by simp only [w]; exact ratio_mul k)⟩
    refine ⟨ζ, fun s => norm_trace ?_ (ζ.isOfFinOrder (isOfFinOrder_of_finite s)).norm_eq_one⟩
    have := s.2
    rw [← QuotientGroup.out_eq' s.1] at this
    exact this

end GeneralLinearForms.Link.SatoTateGroupIdentification
