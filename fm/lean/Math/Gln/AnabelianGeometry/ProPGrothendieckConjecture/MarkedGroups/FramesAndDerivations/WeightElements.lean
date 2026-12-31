import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.CoordinateVector
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.SymplecticAlgebraAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.WeightFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw freeAlgebraDerivation_mul dw_generator freeAlgebraDerivation_one ndc diagonal_ndc_spec elim_id_ne_iff IsSupportedOffHandle)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {g k : ℕ} {𝔖 : ℕ → Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)}
theorem u2_phi (sa : IsGradedDerivationTupleAlgebra 𝔖) {m : ℕ} (l : 1 ≤ m) {σ} (s : σ ∈ 𝔖 m) (c) (φ : HandleFreeAlgebra p g →ₐ[ℚ_[p]] ℚ_[p]) (i) : φ (σ c i) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨a, b⟩ := (((sa.2 _).2 σ s).2.2.2 c).2 i
  let ψ := (Algebra.ofId ℚ_[p] (Matrix Unit Unit ℂ_[p])).comp φ
  have := cot_tr (Y := (FreeAlgebra.lift ℚ_[p]).symm ψ) a b
  rw [Equiv.apply_symm_apply] at this
  simpa [ψ, Algebra.ofId_apply, trace, Matrix.algebraMap_matrix_apply] using this
theorem u2_even {x : HandleIndex g → ℚ_[p]} {N : ℕ} (e : Even N) (t : ℚ_[p]) (i) (h : ⁅t • coordinateVector x ^ N, ia i⁆ ∈ LieSubalgebra.lieSpan ℚ_[p] (HandleFreeAlgebra p g) (Set.range ia)) : ⁅t • coordinateVector x ^ N, ia (p := p) i⁆ = 0 := by
  let ψ : HandleFreeAlgebra p g →ₐ[ℚ_[p]] (HandleFreeAlgebra p g)ᵐᵒᵖ := FreeAlgebra.lift ℚ_[p] fun j => -.op (ia j)
  have a : ∀ z ∈ LieSubalgebra.lieSpan ℚ_[p] (HandleFreeAlgebra p g) (Set.range ia), ψ z = -.op z := fun z hz => by
    induction hz using LieSubalgebra.lieSpan_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; simp [ψ]
    | zero => simp
    | add _ _ _ _ a b => simp [a, b, add_comm]
    | smul r _ _ a => simp [a]
    | lie _ _ _ _ a b => simp [Ring.lie_def, a, b]
  have b : ψ (coordinateVector x) = -.op (coordinateVector x) := by simp [ψ, coordinateVector_eq_sum, add_comm]
  have c : ψ ⁅t • coordinateVector x ^ N, ia i⁆ = .op ⁅t • coordinateVector x ^ N, ia i⁆ := by
    simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_pow, b, e.neg_pow]
    simp [ψ, sub_eq_add_neg, add_comm]
  have := MulOpposite.op_injective (c.symm.trans (a _ h))
  exact smul_right_injective _ (two_ne_zero' ℚ_[p]) (by simpa [two_smul] using add_eq_zero_iff_eq_neg.2 this)
def weightElementSet (h : HandleIndex g → HandleFreeAlgebra p g) (a : HandleFreeAlgebra p g) (N n : ℕ) : Set (HandleFreeAlgebra p g) := {x | ∃ j ≤ n, dw h x = ((N : ℚ_[p]) - j) • x ∧ (j = 0 → x = a ^ N)}
theorem generatorSpanPower_le_span_weightElementSet {h : HandleIndex g → HandleFreeAlgebra p g} {a : HandleFreeAlgebra p g} (o : ∀ i, ia i ∈ Submodule.span ℚ_[p] (weightElementSet h a 1 2)) (N : ℕ) : GeneratorSpanPower N ≤ Submodule.span ℚ_[p] (weightElementSet h a N (2 * N)) := by
  induction N with
  | zero => exact (pow_zero _).le.trans (Submodule.one_le.2 (Submodule.subset_span ⟨0, le_rfl, by simp [freeAlgebraDerivation_one], fun _ => (pow_zero _).symm⟩))
  | succ N ih =>
    refine (pow_succ _ _).le.trans ((mul_le_mul' ih (Submodule.span_le.2 (Set.range_subset_iff.2 o))).trans ((Submodule.span_mul_span ..).le.trans (Submodule.span_mono ?_)))
    rintro _ ⟨x, ⟨j, j1, j2, j3⟩, y, ⟨i, i1, i2, i3⟩, rfl⟩
    refine ⟨j + i, by omega, ?_, fun e => by rw [j3 (by omega), i3 (by omega), pow_add]⟩
    rw [freeAlgebraDerivation_mul, j2, i2, smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1; push_cast; ring
theorem u2_low {h : HandleIndex g → HandleFreeAlgebra p g} {a : HandleFreeAlgebra p g} {N n : ℕ} {u} (o : u ∈ Submodule.span ℚ_[p] (weightElementSet h a N (n + 1))) :
    dw h u - ((N : ℚ_[p]) - (n + 1 : ℕ)) • u ∈ Submodule.span ℚ_[p] (weightElementSet h a N n) := by
  refine (Submodule.span_le (p := Submodule.comap (dw h - ((N : ℚ_[p]) - (n + 1 : ℕ)) • LinearMap.id) (Submodule.span ℚ_[p] (weightElementSet h a N n)))).2 ?_ o
  rintro x ⟨j, j1, j2, j3⟩
  change dw h x - (_ : ℚ_[p]) • x ∈ Submodule.span ℚ_[p] (weightElementSet h a N n)
  rw [j2, ← sub_smul]
  rcases j1.eq_or_lt with rfl | l
  · simp
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by omega, j2, j3⟩)
theorem derivation_iterate_lie_eq_add_smul {h : HandleIndex g → HandleFreeAlgebra p g} {a z : HandleFreeAlgebra p g} {w : ℚ_[p]} (e : dw h a = a) (f : dw h z = w • z) (N : ℕ) : dw h ((fun t => ⁅a, t⁆)^[N] z) = (w + N) • (fun t => ⁅a, t⁆)^[N] z := by
  induction N with
  | zero => simpa
  | succ N ih => rw [Function.iterate_succ_apply', dw_lie₂, ih, e, lie_smul, Nat.cast_succ, ← add_assoc, add_smul _ 1, one_smul, add_comm]
theorem u2_h (sa : IsGradedDerivationTupleAlgebra 𝔖) (o : Fin g) {S} (hS : S ∈ symplecticGroup (Fin g) ℚ_[p]) : ∃ h : HandleIndex g → HandleFreeAlgebra p g, (∀ i, dw h (coordinateVector (S i)) = ndc (K := ℚ_[p]) (.inl o) (.inr o) i • coordinateVector (S i)) ∧
    (∀ i, ia i ∈ Submodule.span ℚ_[p] (Set.range fun j => coordinateVector (S j))) ∧ ∀ m, ∀ σ ∈ 𝔖 m, ∀ s : ℚ_[p], ∃ τ ∈ 𝔖 m ∩ Br 𝔖 m,
      (∀ i w, dw h (∑ j, S i j • σ 0 j) = w • ∑ j, S i j • σ 0 j → ∑ j, S i j • τ 0 j = (s * (w - ndc (.inl o) (.inr o) i)) • ∑ j, S i j • σ 0 j) ∧
      ∀ c (u : HandleFreeAlgebra p g), (∀ i, σ c i = σ 0 i + ⁅u, ia i⁆) → ∀ i, τ c i = τ 0 i + ⁅s • dw h u, ia i⁆ := by
  obtain ⟨T, a, b, A⟩ := exists_inv_conj_mem_sp hS (diagonal_ndc_spec o)
  set H := T * diagonal (ndc (K := ℚ_[p]) (.inl o) (.inr o)) * S with hH
  have v : ∀ (x : HandleIndex g → ℚ_[p]) (B : Matrix (HandleIndex g) (HandleIndex g) ℚ_[p]), ∑ j, x j • coordinateVector (B j) = coordinateVector (x ᵥ* B) := fun x B => by simp only [← map_smul, ← map_sum, vecMul_eq_sum]
  have e : ∀ i, ∑ j, S i j • coordinateVector (H j) = ndc (K := ℚ_[p]) (.inl o) (.inr o) i • coordinateVector (S i) := fun i => by
    rw [v, ← map_smul, show S i ᵥ* H = (S * H) i from rfl, hH, ← mul_assoc, ← mul_assoc, b, one_mul]
    congr 1; ext; simp
  have m0 : (fun _ i => coordinateVector (H i)) ∈ 𝔖 0 := by simpa only [coordinateVector_eq_sum] using sa.1 H A
  refine ⟨fun i => coordinateVector (H i), fun i => (dw_coordinateVector ..).trans (e i), fun i => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨T i, ?_⟩, fun m σ x s => ?_⟩
  · rw [v, show T i ᵥ* S = (T * S) i from rfl, a]; simp [coordinateVector_eq_sum, one_apply]
  have x' : s • σ ∈ 𝔖 m := by simpa using ((sa.2 m).2 0 (sa.2 m).1).1 σ x s
  refine ⟨br (fun _ i => coordinateVector (H i)) (s • σ), ⟨by simpa using ((sa.2 0).2 _ m0).2.1 m _ x', 0, m, by simp, _, m0, _, x', rfl⟩, fun i w f => ?_, fun c u f i => ?_⟩
  · have : ∑ j, S i j • (s • σ) 0 j = s • ∑ j, S i j • σ 0 j := by simp [Finset.smul_sum, smul_comm s]
    simp only [br, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum]
    rw [← vecMul_eq_sum, ← v, e, map_smul, dw_coordinateVector, this, map_smul, f, mul_smul, sub_smul, smul_sub, smul_comm s (ndc _ _ _)]
  · have : ∑ j, H i j • s • σ c j = ∑ j, H i j • s • σ 0 j + s • ⁅u, coordinateVector (H i)⁆ := by
      rw [coordinateVector_eq_sum (H i), lie_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [f j, smul_add, smul_add, lie_smul, smul_comm s]
    simp only [br, dw_coordinateVector, Pi.smul_apply, map_smul]
    rw [f i, map_add, dw_lie₂, dw_generator, this, smul_add, smul_add, smul_lie]; abel
theorem u2_holds : U2 := by
  intro p _ g k 𝔖 sa
  constructor
  · rintro ⟨m, m1, me, o, η, η0, n⟩
    refine ⟨m, m1, me, o, η, η0, fun S hS l1 y hy l l2 A hA of => ?_⟩
    obtain ⟨_, ⟨σ, x, rfl⟩, r, -⟩ := n S hS l1 y hy l l2 A hA of
    obtain rfl : y = fun i => coordinateVector (S i) := funext fun i => (hy i).trans (coordinateVector_eq_sum _).symm
    obtain ⟨h, h1, h2, h3⟩ := u2_h sa o hS
    have N1 : 1 ≤ m * l := Nat.mul_pos m1 l2
    have Ne := me.mul_right l
    generalize m * l = N at *
    set R := fun i => (fun t => ⁅coordinateVector (S (.inl o)), t⁆)^[N] (∑ j, A i j • coordinateVector (S j))
    have st : ∀ σ ∈ 𝔖 N, (∀ i ≠ .inr o, ∑ j, S i j • σ 0 j = R i) → ∀ s : ℚ_[p], ∃ τ ∈ 𝔖 N ∩ Br 𝔖 N, (∀ i ≠ .inr o, ∑ j, S i j • τ 0 j = (s * N) • R i) ∧
        ∀ c (u : HandleFreeAlgebra p g), (∀ i, σ c i = σ 0 i + ⁅u, ia i⁆) → ∀ i, τ c i = τ 0 i + ⁅s • dw h u, ia i⁆ := fun σ x r s => by
      obtain ⟨τ, t1, t2, t3⟩ := h3 N σ x s
      refine ⟨τ, t1, fun i f => ?_, t3⟩
      have z : dw h (∑ j, A i j • coordinateVector (S j)) = (ndc (.inl o) (.inr o) i : ℚ_[p]) • ∑ j, A i j • coordinateVector (S j) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases e : A i j = 0
        · simp [e]
        · simp [h1, ndc, (elim_id_ne_iff o).1 (of i j e).1, (elim_id_ne_iff o).1 (of i j e).2]
      rw [t2 i _ (by rw [r i f]; exact derivation_iterate_lie_eq_add_smul (by simp [h1, ndc]) z N), r i f, add_sub_cancel_left]
    have ind : ∀ n, ∀ σ ∈ 𝔖 N, (∀ i ≠ .inr o, ∑ j, S i j • σ 0 j = R i) → (∀ c, ∃ u ∈ Submodule.span ℚ_[p] (weightElementSet h (coordinateVector (S (.inl o))) N n), ∀ i, σ c i = σ 0 i + ⁅u, ia i⁆) →
        ∃ σ ∈ 𝔖 N, (∀ i ≠ .inr o, ∑ j, S i j • σ 0 j = R i) ∧ ∀ c i, σ c i = σ 0 i + ⁅(0 : HandleFreeAlgebra p g), ia i⁆ := fun n => by
      induction n with
      | zero =>
        refine fun σ x r u => ⟨σ, x, r, fun c i => ?_⟩
        obtain ⟨u, u1, u2⟩ := u c
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono (t := {coordinateVector (S (.inl o)) ^ N}) (by rintro _ ⟨_, a, _, b⟩; exact b (Nat.le_zero.1 a)) u1)
        rw [u2, u2_even Ne, zero_lie]
        rw [← sub_eq_iff_eq_add'.2 (u2 i)]
        exact sub_mem ((((sa.2 _).2 σ x).2.2.2 c).2 i).2 ((((sa.2 _).2 σ x).2.2.2 0).2 i).2
      | succ n ih =>
        intro σ x r u
        obtain ⟨τ, t1, t2, t3⟩ := st σ x r ((n + 1 : ℕ) : ℚ_[p])⁻¹
        refine ih _ (((sa.2 N).2 τ t1.1).1 σ x (-(((n + 1 : ℕ) : ℚ_[p])⁻¹ * ((N : ℚ_[p]) - (n + 1 : ℕ))))) (fun i f => ?_) fun c => ?_
        · simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, smul_comm (S i _), ← Finset.smul_sum]
          rw [t2 i f, r i f, ← add_smul, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), neg_sub, add_sub_cancel, one_smul]
        · obtain ⟨u, u1, u2⟩ := u c
          refine ⟨_, Submodule.smul_mem _ ((n + 1 : ℕ) : ℚ_[p])⁻¹ (u2_low u1), fun i => ?_⟩
          simp only [Pi.add_apply, Pi.smul_apply]
          rw [t3 c u u2 i, u2 i, smul_sub, sub_lie, smul_smul, smul_lie _ u, smul_add, neg_smul _ ⁅u, _⁆]; abel
    suffices w : (Set.range fun j => coordinateVector (S j)) ⊆ weightElementSet h (coordinateVector (S (.inl o))) 1 2 by
      obtain ⟨σ, x, r, u⟩ := ind (2 * N) σ x r fun c => (((sa.2 _).2 σ x).2.2.2 c).1.imp fun u a => ⟨generatorSpanPower_le_span_weightElementSet (fun i => Submodule.span_mono w (h2 i)) N a.1, a.2⟩
      obtain ⟨τ, t1, t2, t3⟩ := st σ x r (N : ℚ_[p])⁻¹
      refine ⟨τ 0, ?_, fun i f => by rw [t2 i f, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_smul], u2_phi sa N1 t1.1 0⟩
      have : (fun _ => τ 0) = τ := funext fun c => funext fun i => by simp [t3 c 0 (u c) i]
      exact this.symm ▸ t1
    rintro _ ⟨j, rfl⟩
    by_cases e : j = .inl o
    · exact ⟨0, by omega, by simp [h1, ndc, e], fun _ => by simp [e]⟩
    by_cases f : j = .inr o
    · exact ⟨2, le_rfl, by rw [h1]; norm_num [ndc, f]; skip, by simp⟩
    · exact ⟨1, by omega, by simp [h1, ndc, e, f], by simp⟩
  rintro ⟨o, η, η0, n⟩
  refine ⟨o, η, η0, (n.sdiff (Set.finite_le_nat 2)).mono ?_⟩
  rintro m ⟨⟨me, n⟩, l : ¬ m ≤ 2⟩
  refine ⟨me, fun S hS l1 y hy => ?_⟩
  obtain ⟨_, ⟨σ, x, rfl⟩, r, -⟩ := n S hS l1 y hy
  obtain rfl : y = fun i => coordinateVector (S i) := funext fun i => (hy i).trans (coordinateVector_eq_sum _).symm
  obtain ⟨h, h1, -, h3⟩ := u2_h sa o hS
  obtain ⟨τ, t1, t2, -⟩ := h3 m σ x ((m : ℚ_[p]) - 2)⁻¹
  refine ⟨_, ⟨τ, t1, rfl⟩, ?_, u2_phi sa (by omega) t1.1 0⟩
  have : (m : ℚ_[p]) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : m ≠ 2))
  rw [t2 _ _ (by rw [r]; exact derivation_iterate_lie_eq_add_smul (by simp [h1, ndc]) (h1 _) m), r, show ∀ a : ℚ_[p], a = m - 2 → (m - 2 : ℚ_[p])⁻¹ * a = 1 from fun a e => by rw [e, inv_mul_cancel₀ this], one_smul]
  simp [ndc]; ring
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
