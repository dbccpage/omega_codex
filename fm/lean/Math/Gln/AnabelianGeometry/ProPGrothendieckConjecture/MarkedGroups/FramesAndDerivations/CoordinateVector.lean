import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.DualBasis

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw freeAlgebraDerivation_mul dw_generator tv tv_mem_sp)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {g k : ℕ}
def coordinateVector : (HandleIndex g → ℚ_[p]) →ₗ[ℚ_[p]] HandleFreeAlgebra p g := Fintype.linearCombination ℚ_[p] ia
theorem coordinateVector_eq_sum (x : HandleIndex g → ℚ_[p]) : coordinateVector x = ∑ j, x j • ia j := Fintype.linearCombination_apply _ _ _
theorem dw_coordinateVector (δ : HandleIndex g → HandleFreeAlgebra p g) (x : HandleIndex g → ℚ_[p]) : dw δ (coordinateVector x) = ∑ j, x j • δ j := by
  simp [coordinateVector_eq_sum, dw_generator]
theorem dw_lie₂ (δ : HandleIndex g → HandleFreeAlgebra p g) (x y : HandleFreeAlgebra p g) : dw δ ⁅x, y⁆ = ⁅dw δ x, y⁆ + ⁅x, dw δ y⁆ := by
  simp only [Ring.lie_def, map_sub, freeAlgebraDerivation_mul]; abel
variable {𝔖 : ℕ → Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)}
def degreeOneDifferences (h : IsGradedDerivationTupleAlgebra 𝔖) : Submodule ℚ_[p] (Fin (k + 1) → HandleIndex g → ℚ_[p]) where
  carrier := {x | ∃ σ ∈ 𝔖 1, ∀ c i, σ c i = σ 0 i + ⁅coordinateVector (x c), ia i⁆}
  zero_mem' := ⟨0, (h.2 1).1, fun c i => by simp⟩
  add_mem' := by
    rintro x y ⟨σ, hσ, h1⟩ ⟨τ, hτ, h2⟩
    refine ⟨_, ((h.2 1).2 σ hσ).1 τ hτ 1, fun c i => ?_⟩
    simp only [Pi.add_apply, one_smul, map_add, add_lie]
    rw [h1 c, h2 c]; abel
  smul_mem' := by
    rintro a x ⟨σ, hσ, h1⟩
    refine ⟨_, ((h.2 1).2 0 (h.2 1).1).1 σ hσ a, fun c i => ?_⟩
    simp only [Pi.smul_apply, zero_add, map_smul, smul_lie]
    rw [h1 c, smul_add]
theorem vecMul_sp_mem_degreeOneDifferences (h : IsGradedDerivationTupleAlgebra 𝔖) {x} (hx : x ∈ degreeOneDifferences h) {A} (hA : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p]) : (fun c => x c ᵥ* A) ∈ degreeOneDifferences h := by
  obtain ⟨σ, hσ, h1⟩ := hx
  refine ⟨_, ((h.2 0).2 _ (h.1 A hA)).2.1 1 σ hσ, fun c i => ?_⟩
  have e : ∀ i, ∑ j, A i j • (ia j : HandleFreeAlgebra p g) = coordinateVector (A i) := fun i => (coordinateVector_eq_sum _).symm
  have e2 : ∑ j, x c j • coordinateVector (A j) = coordinateVector (x c ᵥ* A) := by
    simp only [← map_smul, ← map_sum, vecMul_eq_sum]
  have e3 : ∑ j, A i j • σ c j = ∑ j, A i j • σ 0 j + ⁅coordinateVector (x c), coordinateVector (A i)⁆ := by
    rw [coordinateVector_eq_sum (A i), lie_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h1 c j, smul_add, lie_smul]
  simp only [br, e, dw_coordinateVector]
  rw [h1 c i, map_add, dw_lie₂, dw_coordinateVector, dw_generator, e2, e3]; abel
theorem vecMul_tv_eq_smul_J_mulVec (x v : HandleIndex g → ℚ_[p]) : x ᵥ* tv v = (x ⬝ᵥ v) • (J (Fin g) ℚ_[p] *ᵥ v) := by
  rw [tv, vecMul_vecMulVec]
theorem mem_of_stable_symplectic_rank_one (U : Submodule ℚ_[p] (HandleIndex g → ℚ_[p])) (hU : ∀ w ∈ U, ∀ v, (w ⬝ᵥ v) • (J (Fin g) ℚ_[p] *ᵥ v) ∈ U) {w} (hw : w ∈ U) (h0 : w ≠ 0) (y) : y ∈ U := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have k1 : ∀ v, w ⬝ᵥ v ≠ 0 → J (Fin g) ℚ_[p] *ᵥ v ∈ U := fun v hv => (U.smul_mem_iff hv).1 (hU w hw v)
  have k2 : ∀ v, J (Fin g) ℚ_[p] *ᵥ v ∈ U := fun v => by
    by_cases hv : w ⬝ᵥ v = 0
    · have := U.sub_mem (k1 (v + Pi.single i 1) (by simpa [hv] using hi)) (k1 (Pi.single i 1) (by simpa using hi))
      rwa [mulVec_add, add_sub_cancel_right] at this
    · exact k1 v hv
  have := U.neg_mem (k2 (J (Fin g) ℚ_[p] *ᵥ y))
  rwa [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, neg_neg] at this
theorem smul_mem_degreeOneDifferences (h : IsGradedDerivationTupleAlgebra 𝔖) {x} (hx : x ∈ degreeOneDifferences h) (i) (y : HandleIndex g → ℚ_[p]) : (fun c => x c i • y) ∈ degreeOneDifferences h := by
  let φ : (HandleIndex g → ℚ_[p]) →ₗ[ℚ_[p]] (Fin (k + 1) → HandleIndex g → ℚ_[p]) := LinearMap.pi fun c => x c i • LinearMap.id
  refine mem_of_stable_symplectic_rank_one ((degreeOneDifferences h).comap φ) (fun w hw v => ?_) (w := J (Fin g) ℚ_[p] *ᵥ Pi.single i 1) ?_ (fun h0 => ?_) y
  · have := vecMul_sp_mem_degreeOneDifferences h hw (tv_mem_sp v)
    simp only [vecMul_tv_eq_smul_J_mulVec] at this
    show φ _ ∈ degreeOneDifferences h
    convert this using 1
    funext c; simp [φ, smul_smul, mul_comm]
  · have := vecMul_sp_mem_degreeOneDifferences h hx (tv_mem_sp (Pi.single i 1))
    simp only [vecMul_tv_eq_smul_J_mulVec, dotProduct_single, mul_one] at this
    exact this
  · have := congrArg (J (Fin g) ℚ_[p] *ᵥ ·) h0
    simp only [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, mulVec_zero, neg_eq_zero] at this
    simpa using congrFun this i
end
theorem coordinateVector_holds : LA := by
  intro p _ g k 𝔖 h h1
  let L : Submodule ℚ_[p] (Fin (k + 1) → ℚ_[p]) :=
    { carrier := {l | l 0 = 0 ∧ ∀ y : HandleIndex g → ℚ_[p], (fun c => l c • y) ∈ degreeOneDifferences h}
      zero_mem' := ⟨rfl, fun y => by simp only [Pi.zero_apply, zero_smul]; exact (degreeOneDifferences h).zero_mem⟩
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], fun y => by simp only [Pi.add_apply, add_smul]; exact (degreeOneDifferences h).add_mem (ha.2 y) (hb.2 y)⟩
      smul_mem' := fun a l ha => ⟨by simp [ha.1], fun y => by simp only [Pi.smul_apply, smul_assoc]; exact (degreeOneDifferences h).smul_mem a (ha.2 y)⟩ }
  obtain ⟨l, hl, hn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists L
    (fun c : {c : Fin (k + 1) × Fin (k + 1) // c.1 ≠ c.2} => (LinearMap.proj (R := ℚ_[p]) (φ := fun _ => ℚ_[p]) c.1.1 - LinearMap.proj (R := ℚ_[p]) (φ := fun _ => ℚ_[p]) c.1.2 : Module.Dual ℚ_[p] (Fin (k + 1) → ℚ_[p]))) (by
      rintro ⟨⟨c, c'⟩, hc⟩
      obtain ⟨σ, hσ, hne⟩ := h1 c c' hc
      have : ∀ d, ∃ x : HandleIndex g → ℚ_[p], (d = 0 → x = 0) ∧ ∀ i, σ d i = σ 0 i + ⁅coordinateVector x, ia i⁆ := fun d => by
        by_cases hd : d = 0
        · exact ⟨0, fun _ => rfl, by simp [hd]⟩
        obtain ⟨u, hu, e⟩ := (((h.2 1).2 σ hσ).2.2.2 d).1
        rw [GeneratorSpanPower, pow_one, Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨x, rfl⟩ := hu
        exact ⟨x, fun h => absurd h hd, by rwa [coordinateVector_eq_sum]⟩
      choose x h0 hx using this
      have hx' : x c ≠ x c' := fun e => hne (funext fun i => by rw [hx c, hx c', e])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx'
      exact ⟨fun d => x d i, ⟨by simp [h0 0 rfl], smul_mem_degreeOneDifferences h ⟨σ, hσ, hx⟩ i⟩, fun e => hi (sub_eq_zero.1 (by exact e))⟩)
  refine ⟨l, fun c c' e => by_contra fun hc => hn ⟨(c, c'), hc⟩ (sub_eq_zero.2 e), hl.1, fun j => ?_⟩
  obtain ⟨σ, hσ, e⟩ := hl.2 (Pi.single j 1)
  refine ⟨σ, hσ, fun c i => ?_⟩
  rw [e c i, map_smul, smul_lie, coordinateVector, Fintype.linearCombination_apply_single, one_smul]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
