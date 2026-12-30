import Gln.GaussianModel.FiniteCovers.Companions.Boxes.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Densities
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]

theorem Ramified.law_conj {p} {U : Set Z} (m : MeasurableSet U) (i : ∀ z ∈ U, ∀ u ∈ T.inertia p, z * u ∈ U) {g : Z} (zero : Z.pos g = 0) :
    placesOver D p {v | g * T.θ (p, v) * g⁻¹ ∈ U} = placesOver D p {v | T.θ (p, v) ∈ U} := by
  refine (T.law p (U := {z | g * z * g⁻¹ ∈ U}) (m.preimage (by fun_prop)) fun z k u j => ?_).trans ?_
  · simpa [mul_assoc] using i _ k _ ((T.normal p).conj_mem u j g)
  · rw [T.law p m i, ← measure_preimage_mul volume g {h ∈ unitBand Z 0 | h * T.cls p * h⁻¹ ∈ U}]
    congr 1; ext; simp [unitBand, zero, mul_assoc]

namespace Box
variable (B : Box T ℓ)

theorem mem_level_iff {k σ} : σ ∈ B.level k ↔ ∀ i j, ‖(B.act σ - 1) i j‖ ≤ (ℓ : ℝ) ^ (-k : ℤ) := by
  simp only [Arithmetic.mem_level, ← Matrix.ext_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, Matrix.sub_apply, RingHom.sub_mem_ker_iff]; rfl

theorem val_conj (g σ) : B.val B.y (g * σ * g⁻¹) = B.val B.y σ := by
  obtain ⟨g, zero, rfl⟩ : ∃ z, Z.pos z = 0 ∧ T.galois z = g := let ⟨z, e⟩ := T.surjective g; ⟨Z.phase z, by simp, by simpa⟩
  let χ (σ) : ℚ_[ℓ] := B.val B.y σ
  have cont : Continuous χ := continuous_subtype_val.comp (B.continuous_val _)
  refine Subtype.ext (eq_of_forall_dist_le fun e pe => ?_)
  obtain ⟨k, small⟩ := PadicInt.exists_pow_neg_lt ℓ pe
  have pε := zpow_pos (Rigid.base_pos (ℓ := ℓ)) (-k)
  have close (σ) {u} (m : u ∈ B.level k) : dist (χ σ) (χ (σ * u)) ≤ (ℓ : ℝ) ^ (-k : ℤ) := by
    have : residue k (B.act u *ᵥ B.y) = residue k ((1 : Matrix _ _ ℤ_[ℓ]) *ᵥ B.y) := by
      simp only [residue_mulVec]; congr 1; exact (Arithmetic.mem_level _).1 m
    change dist (B.val ..) (B.val ..) ≤ _
    rw [← val_act, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, val, val,
      dotProduct_mulVec, dotProduct_mulVec, RingHom.map_dotProduct, RingHom.map_dotProduct]
    rw [one_mulVec] at this; exact congrArg _ this.symm
  have near := B.near _ pε
  simp only [← dist_eq_norm] at near
  have far : HoldsForMostPlaces D fun ω => dist (χ (T.galois (g * T.θ ω * g⁻¹))) (B.φ (B.M.val B.x (T.θ ω))) ≤ (ℓ : ℝ) ^ (-k : ℤ) := fun l => (near l).congr' <| by
    have good := T.eventually_good ⟨Complex.ofRealHom.mapMatrix.toMonoidHom.comp B.M.ρ.1, B.M.ρ.continuous.matrix_map Complex.continuous_ofReal⟩
    have fin := good.and (Packets.inertia_small T (((B.isOpen_level k).preimage T.galois.continuous).mem_nhds (by simp)))
    filter_upwards [(Set.Finite.eventually_all fin).2 fun p _ => eventually_gt_atTop (log p)] with P big
    simp only [Integers.window_apply]
    refine Finset.sum_congr rfl fun p m => congrArg _ ?_
    obtain ⟨good, low⟩ := not_not.1 fun n => (big p n).not_ge (Integers.mem_primesIn.1 m).1
    have same : ∀ᵐ v ∂placesOver D p, B.M.val B.x (T.θ (p, v)) = B.M.val B.x (T.cls p) := (Packets.ae_inClass T p).mono fun v ⟨h, i⟩ => by
      have one : B.M.ρ _ = 1 := Matrix.map_injective Complex.ofReal_injective ((good _ i).trans (by simp))
      rw [← B.weil.conj h (T.cls p), ← mul_inv_cancel_left (h * T.cls p * h⁻¹) (T.θ _), ← B.M.val_mulVec, one, one_mulVec]
    refine (measure_congr ?_).trans ((Ramified.law_conj (T := T) (U := {z | ¬dist (χ (T.galois z)) (B.φ (B.M.val B.x (T.cls p))) ≤ (ℓ : ℝ) ^ (-k : ℤ)})
      (isClosed_le ((cont.comp T.galois.continuous).dist continuous_const) continuous_const).measurableSet.compl (fun z n u i j => n ?_) zero).symm.trans (measure_congr ?_)); rotate_left
    · exact (IsUltrametricDist.dist_triangle_max ..).trans (max_le (close _ (low i)) (by simpa using j))
    all_goals exact eventuallyEqSet_iff.2 (same.mono fun v e => by simp only [mem_ofPred, e, χ, val])
  by_contra! n
  obtain ⟨c, pc, h⟩ := Systems.Proof.le_window T (U := {σ | e < dist (χ (T.galois g * σ * (T.galois g)⁻¹)) (χ σ)}) (isOpen_lt continuous_const (by fun_prop)) ⟨σ, n⟩
    ((Integers.most_iff.1 near).and (Integers.most_iff.1 far))
  obtain ⟨P, h⟩ := h.exists
  obtain ⟨ω, ⟨a, b⟩, m⟩ := nonempty_of_measure_ne_zero (h.trans_lt' (ENNReal.ofReal_pos.2 pc)).ne'
  rw [dist_comm] at a; simp only [map_mul, map_inv] at b
  exact (small.trans m).not_ge ((IsUltrametricDist.dist_triangle_max ..).trans (max_le b a))

end Box
end FiniteCoverTheory.FrobeniusIntegralMatrices
